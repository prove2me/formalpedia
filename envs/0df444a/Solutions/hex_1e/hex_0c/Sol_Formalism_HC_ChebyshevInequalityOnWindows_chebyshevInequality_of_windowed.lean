-- Prove2me | solution 1 for Formalism.HC.ChebyshevInequalityOnWindows.chebyshevInequality_of_windowed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:28:56.92565+00:00
-- url     : https://prove2.me/submissions/96419aaf-d4c2-44ff-8efe-d47a9598d4cf

import Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Window
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.HC
variable {Fam : ℝ → Type 1} (core : ∀ {eps : ℝ}, Fam eps → FamCore eps)
  (Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop)
variable {TransportedAlt : Type} (P : ∀ {eps : ℝ}, Fam eps → TransportedAlt → Prop) (HypV : ∀ {eps : ℝ}, FamCore eps → Prop)
variable {core Tied P HypV}
namespace Formalism.HC
namespace ChebyshevInequalityOnWindows
theorem _root_.solution {Λ : Level} (h : ChebyshevInequalityOnWindows @core @Tied Λ)
    (hT : ∀ {eps : ℝ} (Fm : Fam eps), ∃ y : ℝ, ∀ x ≥ y, ∀ eD eL K cHH eK CL : ℝ, Tied Fm eD eL K cHH eK CL x → x ∈ (core Fm).Win) :
    ChebyshevInequalityForFamily @core @Tied Λ := by
  rintro eD eL eps he Fm hE ⟨K, cHH, eK, CL, x0, hx⟩
  obtain ⟨y, hy⟩ := hT Fm
  obtain ⟨x1, h1⟩ := h eD eL eps he Fm hE ⟨K, cHH, eK, CL, x0, fun x a _ => hx x a⟩
  refine ⟨max x1 (max x0 y), fun x a => h1 x (le_of_max_le_left a) ?_⟩
  have b := le_of_max_le_right a
  exact hy x (le_of_max_le_right b) _ _ _ _ _ _ (hx x (le_of_max_le_left b))
end ChebyshevInequalityOnWindows
end Formalism.HC
