-- Prove2me | solution 1 for Formalism.HC.level_of_tiedAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:01:03.122983+00:00
-- url     : https://prove2.me/submissions/3e1202ac-ee63-46a9-8491-6f509d1e2ec1

import Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Window
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
import Theorems.hex_0f.hex_4c.Thm_Formalism_HC_exists_small_eps
import Theorems.hex_e1.hex_3b.Thm_Formalism_HC_Landau_zero_free_of_Chebyshev_growth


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
theorem _root_.solution {Λ : Level} (h112 : ChebyshevInequalityOnWindows @core @Tied Λ) (h : TiedAll @core @Tied Λ) : Λ.ZeroFreeLevel := by
  obtain ⟨eD, eL, ε₁, h1, h⟩ := h
  intro ψ hψ s hs
  have hm1 : min (s.re - 1 / 2) (1 / 2) ≤ s.re - 1 / 2 := min_le_left _ _
  have hm2 : min (s.re - 1 / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hm0 : 0 < min (s.re - 1 / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  obtain ⟨ε, hε0, hεlt, hCe⟩ := exists_small_eps (eD + eL + 7) (half_pos hm0) h1
  obtain ⟨Fm, hE, ⟨y0, hW⟩, hT⟩ := h ε hε0 hεlt
  obtain ⟨x1, hx⟩ := h112 eD eL ε hε0 Fm hE hT
  refine Landau.zero_free_of_Chebyshev_growth Λ (1 / 2 + min (s.re - 1 / 2) (1 / 2) / 2) (by linarith) (by linarith) (max (max x1 y0) 1)
    (fun y hy => ?_) ψ hψ s (by linarith)
  have a := le_of_max_le_left hy
  exact (hx y (le_of_max_le_left a) (hW y (le_of_max_le_right a))).trans
    (Real.rpow_le_rpow_of_exponent_le (le_of_max_le_right hy) (by linarith))
end Formalism.HC
