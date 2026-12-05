-- Prove2me | solution 1 for GlobalTheory.GramChange.gram_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:22.012485+00:00
-- url     : https://prove2.me/submissions/720ee192-11ab-45da-8c46-d8aff004720a

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAevalEqOfSeparable
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_6a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntidiagTwistedNorm
import Definitions.hex_95.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixTraceFormBasisChange
import Theorems.hex_e9.hex_7d.Thm_GlobalTheory_GramChange_herm_sum_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GramChange
open GlobalTheory.UnitLemma
theorem solution (K : UQ) (B : InvAlg K) (L : Type) [Field L] (e : K.E ≃+* L) (c : L →+* L)
    (he : ∀ x, e (K.c x) = c (e x)) {a : ℕ} (β : B.A) (b v : Fin a → B.A)
    (M : Matrix (Fin a) (Fin a) K.E) (hv : ∀ j, v j = ∑ i, M i j • b i) :
    (Matrix.of fun i j => e (B.herm β (v i) (v j))) =
      (M.map e)ᵀ * (Matrix.of fun i j => e (B.herm β (b i) (b j))) * (M.map e).map c := by
  ext i j
  simp only [Matrix.of_apply, hv, herm_sum_sum, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, map_sum, map_mul, he, Finset.sum_mul]
  rw [Finset.sum_comm]
