-- Prove2me | solution 1 for GlobalTheory.HeckeTwo.GoodAdd.wirtWord_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T17:57:26.864255+00:00
-- url     : https://prove2.me/submissions/16f2e156-9825-4391-a2f0-5c29af2f2cb5

import Mathlib
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_6d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFacDifferentiable
import Definitions.hex_01.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothHolomorphicInSigmaFamilyAdd
import Theorems.hex_c7.hex_17.Thm_GlobalTheory_HeckeTwo_GoodAdd_wirtWord_contDiffOn
import Theorems.hex_43.hex_8f.Thm_GlobalTheory_HeckeTwo_GoodAdd_wirt_congr
import Theorems.hex_7e.hex_6d.Thm_GlobalTheory_HeckeTwo_GoodAdd_wirt_add
import Theorems.hex_39.hex_29.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_wirtWord_cons


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex
open scoped nonZeroDivisors ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.HeckeTwo
open GlobalTheory GlobalTheory.HeckeTwo GlobalTheory.HeckeTwo.GoodAdd
variable {Φ : Type} [Fintype Φ]
namespace GlobalTheory.HeckeTwo.GoodAdd
theorem _root_.solution {U : Set (Φ → ℂ)} (hU : IsOpen U) (w : List (Φ × Bool)) {f g : (Φ → ℂ) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    Set.EqOn (wirtWord w (f + g)) (wirtWord w f + wirtWord w g) U := by
  induction w with
  | nil => intro z _; rfl
  | cons a w ih =>
    intro z hz
    rw [wirtWord_cons, wirtWord_cons, wirtWord_cons, wirt_congr hU ih _ _ hz]
    have hf' := wirtWord_contDiffOn hU w hf
    have hg' := wirtWord_contDiffOn hU w hg
    exact wirt_add ((hf'.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      ((hg'.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) _ _
end GlobalTheory.HeckeTwo.GoodAdd
