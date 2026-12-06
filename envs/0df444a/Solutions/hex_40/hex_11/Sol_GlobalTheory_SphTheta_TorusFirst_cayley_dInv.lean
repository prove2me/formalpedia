-- Prove2me | solution 1 for GlobalTheory.SphTheta.TorusFirst.cayley_dInv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:54:34.204915+00:00
-- url     : https://prove2.me/submissions/937d3bdd-b636-4ec7-acc9-63e474c25326

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
import Theorems.hex_09.hex_14.Thm_GlobalTheory_SphTheta_TorusFirst_ordL_of_val
import Theorems.hex_e3.hex_8a.Thm_GlobalTheory_SphTheta_TorusFirst_val_one_add_dInv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.SphTheta
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil
section
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {M : Type} [AddCommGroup M] [Module ℂ M]
end
end GlobalTheory.SphTheta
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusFirst
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q) (h2 : Valued.v (2 : L) = 1) {n : ℕ}
    (k : Fin (n / 2)) :
    (1 + diagonal (dInv ϖ n k)).det ≠ 0 ∧ (1 + diagonal (dInv ϖ n k))⁻¹ ∈ intMat L (Fin n) (Fin n) ∧
      ordL (1 + diagonal (dInv ϖ n k)).det = -1 := by
  have hd : 1 + diagonal (dInv ϖ n k) = diagonal (fun j => 1 + dInv ϖ n k j) := by
    rw [← diagonal_one, diagonal_add]
  have hv := val_one_add_dInv hU h2 k
  have hc0 : ∀ j, 1 + dInv ϖ n k j ≠ 0 := fun j h => by
    have := hv j
    rw [h, map_zero] at this
    split_ifs at this with h'
    · exact WithZero.exp_ne_zero this.symm
    · exact zero_ne_one this
  have hvdet : Valued.v (1 + diagonal (dInv ϖ n k)).det = WithZero.exp (1 : ℤ) := by
    rw [hd, det_diagonal, map_prod]
    simp_rw [hv]
    simp [Finset.prod_ite_eq']
  refine ⟨fun h => by rw [h, map_zero] at hvdet; exact WithZero.exp_ne_zero hvdet.symm, ?_, ordL_of_val hvdet⟩
  rw [hd, Matrix.inv_eq_right_inv (B := diagonal (fun j => (1 + dInv ϖ n k j)⁻¹))]
  · intro i j
    rw [diagonal_apply]
    split_ifs with hij
    · rw [mem_intL, map_inv₀, hv]
      split_ifs
      · rw [← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
      · rw [inv_one]
    · exact zero_mem _
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (hc0 j)
