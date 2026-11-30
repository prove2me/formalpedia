-- Prove2me | solution 1 for GlobalTheory.MomCrit.evalFn_Bm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:08:05.714256+00:00
-- url     : https://prove2.me/submissions/f1e5d0f4-c3fe-4c93-bbee-b134b4e4d105

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
import Theorems.hex_c5.hex_a6.Thm_GlobalTheory_MomCrit_evalFn_apply
import Theorems.hex_7e.hex_13.Thm_GlobalTheory_MomCrit_eval_descPochhammer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomCrit
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) {κ : Type} [Fintype κ] (n : κ → ℕ) (a : κ → ℤ_[q]) :
    evalFn ι (Bm n) a = ∏ i, GlobalTheory.MultiMahler.binomC (n i) (a i) := by
  rw [evalFn_apply, ← MvPolynomial.coe_eval₂Hom, Bm, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, eval_descPochhammer, MvPolynomial.eval₂Hom_C]
  have : ((n i).factorial : ℂ_[q]) ≠ 0 := by exact_mod_cast (n i).factorial_ne_zero
  have e : (ι : ℂ →+* ℂ_[q]) (((n i).factorial : ℂ)⁻¹) = ((n i).factorial : ℂ_[q])⁻¹ := by simp
  rw [e, ← mul_assoc, inv_mul_cancel₀ this, one_mul]
  rfl
end GlobalTheory.MomCrit
