-- Prove2me | solution 1 for PI.FJMA.line_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:58:18.061327+00:00
-- url     : https://prove2.me/submissions/e088520b-46be-4fa1-a08e-53fba1abcf86

import Definitions.hex_93.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_GlobalTheory
import Definitions.hex_9b.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ShapeProdVarMatNeZero
import Definitions.hex_f7.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ExistGen
import Definitions.hex_90.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_VarsZeroOfSupported
import Theorems.hex_a4.hex_de.Thm_PI_FJMA_exists_support_mul
import Theorems.hex_1a.hex_96.Thm_PI_FJMA_freeOf_of_mul
import Theorems.hex_d1.hex_f7.Thm_PI_FJMA_shapeProd_supported
import Theorems.hex_c8.hex_1f.Thm_PI_FJMA_peel
import Theorems.hex_85.hex_40.Thm_PI_FJMA_freeOf_union
import Theorems.hex_44.hex_92.Thm_PI_FJMA_eq_C_of_support
import Theorems.hex_bc.hex_a0.Thm_PI_FJMA_injA
import Theorems.hex_02.hex_e0.Thm_PI_FJMA_injB
import Theorems.hex_78.hex_df.Thm_PI_FJMA_injC
import Theorems.hex_28.hex_9e.Thm_PI_FJMA_injD
import Theorems.hex_e4.hex_26.Thm_PI_FJMA_dBA
import Theorems.hex_a5.hex_c9.Thm_PI_FJMA_dCAB
import Theorems.hex_c9.hex_cb.Thm_PI_FJMA_dDABC
import Theorems.hex_ea.hex_0c.Thm_PI_FJMA_disj_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FJMA
open PI.FJM
namespace PI.FJMA
theorem _root_.solution (hC : CauchyHW) (hA : HypA) (hB : HypB) (hCc : HypC) (hD : HypD) (hCov : CoverJ)
    (p q r s : ℕ) (μ : Ix p q → ℚ) (μ' : Ix r s → ℚ) (P : Pol p q r s) (hP : MinHyp p q r s μ μ' P) :
    BlockFacts p q r s μ μ' ∧ ∃ c : ℂ, P = C c * vLine p q r s μ μ' := by
  have hP0 : P ≠ 0 := hP.2.1

  obtain ⟨sqA, QA, fA, eA⟩ := peel hC (ιA p q r s μ μ') (injA p q r s μ μ') _ _ ∅ 1 P
    (supported ℂ (∅ : Set (Ln p q r s))).one_mem one_ne_zero (fun _ _ _ h => h.elim) (fun _ h => h) hP0
    (by rw [one_mul]; exact hA p q r s μ μ' P hP)
  have hQA0 : QA ≠ 0 := by rintro rfl; rw [mul_zero] at eA; exact hP0 eA
  have shA0 : blkP (ιA p q r s μ μ') (αA p q r s μ) ≠ 0 :=
    left_ne_zero_of_mul (show blkP (ιA p q r s μ μ') (αA p q r s μ) * QA ≠ 0 from eA ▸ hP0)
  have suA := shapeProd_supported (ιA p q r s μ μ') (List.ofFn (αA p q r s μ))

  obtain ⟨sqB, QB, fB, eB⟩ := peel hC (ιB p q r s μ μ') (injB p q r s μ μ') _ _ (Set.range (ιA p q r s μ μ'))
    _ QA suA shA0 fA (dBA p q r s μ μ') hQA0 (by rw [← eA]; exact hB p q r s μ μ' P hP)
  have hQB0 : QB ≠ 0 := by rintro rfl; rw [mul_zero] at eB; exact hQA0 eB
  have shB0 : blkP (ιB p q r s μ μ') (αB p q r s μ) ≠ 0 :=
    left_ne_zero_of_mul (show blkP (ιB p q r s μ μ') (αB p q r s μ) * QB ≠ 0 from eB ▸ hQA0)
  have suB := shapeProd_supported (ιB p q r s μ μ') (List.ofFn (αB p q r s μ))
  have fBA : FreeOf (Set.range (ιA p q r s μ μ')) QB :=
    freeOf_of_mul suB shB0 fB (eB ▸ fA) (disj_of p q r s (ιB p q r s μ μ') (dBA p q r s μ μ'))

  obtain ⟨sqC, QC, fC, eC⟩ := peel hC (ιC p q r s μ μ') (injC p q r s μ μ') _ _
    (Set.range (ιA p q r s μ μ') ∪ Set.range (ιB p q r s μ μ')) _ QB
    (Subalgebra.mul_mem _ (supported_mono Set.subset_union_left suA) (supported_mono Set.subset_union_right suB))
    (mul_ne_zero shA0 shB0) (freeOf_union fBA fB) (dCAB p q r s μ μ') hQB0
    (by rw [mul_assoc, ← eB, ← eA]; exact hCc p q r s μ μ' P hP)
  have hQC0 : QC ≠ 0 := by rintro rfl; rw [mul_zero] at eC; exact hQB0 eC
  have shC0 : blkP (ιC p q r s μ μ') (αC p q r s μ) ≠ 0 :=
    left_ne_zero_of_mul (show blkP (ιC p q r s μ μ') (αC p q r s μ) * QC ≠ 0 from eC ▸ hQB0)
  have suC := shapeProd_supported (ιC p q r s μ μ') (List.ofFn (αC p q r s μ))
  have fCAB : FreeOf (Set.range (ιA p q r s μ μ') ∪ Set.range (ιB p q r s μ μ')) QC :=
    freeOf_of_mul suC shC0 fC (eC ▸ freeOf_union fBA fB) (disj_of p q r s (ιC p q r s μ μ') (dCAB p q r s μ μ'))

  obtain ⟨sqD, QD, fD, eD⟩ := peel hC (ιD p q r s μ μ') (injD p q r s μ μ') _ _
    (Set.range (ιA p q r s μ μ') ∪ Set.range (ιB p q r s μ μ') ∪ Set.range (ιC p q r s μ μ')) _ QC
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (supported_mono (Set.subset_union_left.trans Set.subset_union_left) suA)
      (supported_mono (Set.subset_union_right.trans Set.subset_union_left) suB))
      (supported_mono Set.subset_union_right suC))
    (mul_ne_zero (mul_ne_zero shA0 shB0) shC0) (freeOf_union fCAB fC) (dDABC p q r s μ μ') hQC0
    (by rw [mul_assoc, ← eC, mul_assoc, ← eB, ← eA]; exact hD p q r s μ μ' P hP)
  have shD0 : blkP (ιD p q r s μ μ') (αD p q r s μ) ≠ 0 :=
    left_ne_zero_of_mul (show blkP (ιD p q r s μ μ') (αD p q r s μ) * QD ≠ 0 from eD ▸ hQC0)
  have suD := shapeProd_supported (ιD p q r s μ μ') (List.ofFn (αD p q r s μ))
  have fDABC : FreeOf (Set.range (ιA p q r s μ μ') ∪ Set.range (ιB p q r s μ μ') ∪ Set.range (ιC p q r s μ μ')) QD :=
    freeOf_of_mul suD shD0 fD (eD ▸ freeOf_union fCAB fC) (disj_of p q r s (ιD p q r s μ μ') (dDABC p q r s μ μ'))
  have hF4 : blkP (ιA p q r s μ μ') (αA p q r s μ) * blkP (ιB p q r s μ μ') (αB p q r s μ) *
      blkP (ιC p q r s μ μ') (αC p q r s μ) * blkP (ιD p q r s μ μ') (αD p q r s μ) ∈
      supported ℂ (Set.range (ιA p q r s μ μ') ∪ Set.range (ιB p q r s μ μ') ∪ Set.range (ιC p q r s μ μ') ∪
        Set.range (ιD p q r s μ μ')) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (supported_mono ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left) suA)
      (supported_mono ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left) suB))
      (supported_mono (Set.subset_union_right.trans Set.subset_union_left) suC))
      (supported_mono Set.subset_union_right suD)
  have hF40 := mul_ne_zero (mul_ne_zero (mul_ne_zero shA0 shB0) shC0) shD0
  have hPeq : P = blkP (ιA p q r s μ μ') (αA p q r s μ) * blkP (ιB p q r s μ μ') (αB p q r s μ) *
      blkP (ιC p q r s μ μ') (αC p q r s μ) * blkP (ιD p q r s μ μ') (αD p q r s μ) * QD := by
    rw [eA, eB, eC, eD]; ring
  have fD4 := freeOf_union fDABC fD
  have hsupp : ∀ e' ∈ QD.support, e' = 0 := by
    intro e' he'
    obtain ⟨e, he, hee⟩ := exists_support_mul hF4 hF40 fD4 he'
    rw [← hPeq] at he
    ext v
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hv
    have hvS : v ∉ Set.range (ιA p q r s μ μ') ∪ Set.range (ιB p q r s μ μ') ∪ Set.range (ιC p q r s μ μ') ∪
        Set.range (ιD p q r s μ μ') := fun h => hv (fD4 e' he' v h)
    exact hvS (hCov p q r s μ μ' P hP e he v (by rw [hee v hvS]; exact hv))
  refine ⟨⟨sqA, sqB, sqC, sqD⟩, coeff 0 QD, ?_⟩
  conv_lhs => rw [hPeq, eq_C_of_support hsupp]
  unfold vLine
  ring
end PI.FJMA
