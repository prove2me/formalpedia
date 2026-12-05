-- Prove2me | solution 1 for GlobalTheory.KFixIrr.EvenStepTens.pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:56:27.026221+00:00
-- url     : https://prove2.me/submissions/3700e50b-a55e-4718-ab90-e61141888605

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
import Theorems.hex_9f.hex_70.Thm_GlobalTheory_KFixIrr_EvenStepTens_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1b.hex_3e.Thm_GlobalTheory_KFixIrr_TensProj_homogeneousComponent_mem_chiOne
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}
namespace GlobalTheory.KFixIrr.EvenStepTens
theorem _root_.solution (c : ι → ℚ) (m : ℕ) (d : ι → ℕ) (hd : ∑ w, d w ≤ m) (g₀ : ι → Formalism.BasicNotions.TH.Pol P Q R S)
    (hg₀ : ∀ w, g₀ w ≠ 0 ∧ g₀ w ∈ homog (Ln P Q R S) (d w) ∧ g₀ w ∈ chiOne P Q R S (c w))
    (g : ι → Formalism.BasicNotions.TH.Pol P Q R S) (hg : ∀ w, g w ∈ chiOne P Q R S (c w))
    (hgd : ∑ w, (g w).totalDegree ≤ m + 2) :
    PiTensorProduct.tprod ℂ g ∈ tgt ι P Q R S c m := by
  have e : PiTensorProduct.tprod ℂ g = PiTensorProduct.tprod ℂ
      (fun w => ∑ n ∈ Finset.range ((g w).totalDegree + 1), homogeneousComponent n (g w)) := by
    congr 1; funext w; exact (sum_homogeneousComponent (g w)).symm
  rw [e, MultilinearMap.map_sum_finset]
  refine Submodule.sum_mem _ fun r hr => ?_
  rw [Fintype.mem_piFinset] at hr
  refine key c m d hd g₀ hg₀ r ((Finset.sum_le_sum fun w _ => ?_).trans hgd) _ fun w =>
    ⟨homogeneousComponent_mem _ _, TensProj.homogeneousComponent_mem_chiOne _ _ (hg w) _⟩
  have := hr w
  rw [Finset.mem_range] at this
  omega
end GlobalTheory.KFixIrr.EvenStepTens
