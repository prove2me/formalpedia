-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBneP_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:28:22.899063+00:00
-- url     : https://prove2.me/submissions/14eef9ba-8e51-4ab0-b602-72580f4c4a0b

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_1d.hex_78.Thm_Formalism_L2_SG_Pf_Mplus_eq_Mint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (g : ℕ) (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T')
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hL : IsLift Λ F) (hF : IsFixedConv Λ g F) (hL' : IsLift Λ F') (hF' : IsFixedConv Λ g F')
    (hadm : IsAdmissible Λ g F F') (P : HeightOneSpectrum (𝓞 E)) :
    BBneP Λ g F F' P ↔
      (((g : 𝓞 E) ∈ P.asIdeal) → (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (BLat Λ F F') ≠
        Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mint Λ g F F'))) ∧
      (((g : 𝓞 E) ∉ P.asIdeal) → (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (BLat Λ F F') ≠
        Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (UU Λ F F'))) := by
  obtain ⟨ξ₀, hξ₀⟩ := hadm
  refine and_congr_left fun _ => ?_
  constructor
  · intro h hg
    rw [← Mplus_eq_Mint g Λ F F' hL hF hL' hF' P hg ξ₀ hξ₀]
    exact h hg ξ₀ hξ₀
  · intro h hg ξ hξ
    rw [Mplus_eq_Mint g Λ F F' hL hF hL' hF' P hg ξ hξ]
    exact h hg
end Formalism.L2.SG.Pf
