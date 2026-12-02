-- Prove2me | Definitions.hex_5c.hex_43.Def_Quantum_TraceInequality_JensenOperatorInequalityIImpIV
-- name    : Quantum_TraceInequality_JensenOperatorInequalityIImpIV
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:52:06.702828+00:00
-- url     : https://prove2.me/theorems/5c4363ca-7ffe-5022-9a12-bd44b36dae87
-- title:
--   Jensen Operator Inequality IImp IV
-- statement:
--   Definitions and structural lemmas for Jensen Operator Inequality IImp IV, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityIImpIV.lean

import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_22.hex_d0.Thm_JensenOperatorInequality_blockDiagonal_le_blockDiagonal
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


set_option autoImplicit true
set_option linter.style.longLine false
namespace JensenOperatorInequality
universe u
open LownerHeinzTheorem
section Theorem252
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
noncomputable local instance _p2m_local_instance_94cfbbc3db_29 : Algebra ℝ (HSum ℋ →L[ℂ] HSum ℋ) := by infer_instance
noncomputable local instance _p2m_local_instance_94cfbbc3db_30 : NormedSpace ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_94cfbbc3db_31 : Module ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_94cfbbc3db_34 : NonnegSpectrumClass ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
def JensenContractionCondition (f : ℝ → ℝ) : Prop :=
  ∀ ⦃A X : QuantumState.B ℋ⦄, IsSelfAdjoint A → spectrum ℝ A ⊆ Set.Ici (0 : ℝ) → ‖X‖ ≤ 1 →
    cfcR f (star X * A * X) ≤ star X * cfcR f A * X
def OperatorConvexNonposAtZero (f : ℝ → ℝ) : Prop :=
  OperatorConvex (ℋ := ℋ) f ∧ f 0 ≤ 0
omit ℋ [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [Nontrivial ℋ] in
/--
Uniform version of Condition (i), packaged as `OperatorConvexAll` together with `f 0 ≤ 0`.

Source: Fumio Hiai, "Matrix Analysis: Matrix Monotone Functions, Matrix Means, and
Majorization", Interdisciplinary Information Sciences 16 (2010), 139–248, Theorem 2.5.2.

This is a helper predicate imposed on all elements, including non-self-adjoint inputs, under totalized CFC; it is not standard operator convexity. Under the conventions of the pinned Mathlib version, only the zero function satisfies it on a nontrivial algebra. See the degeneracy lemma
`LownerHeinzCore.OperatorConvex.eq_zero_of_nontrivial` (`LownerHeinz/GlobalDegeneracy.lean`).
-/
def OperatorConvexAllNonposAtZero (f : ℝ → ℝ) : Prop :=
  OperatorConvexAll.{u} f ∧
    f 0 ≤ 0
omit ℋ [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [Nontrivial ℋ] in
/--
Uniform localized version of Condition (i), packaged as
`OperatorConvexOnAll (Set.Ici 0)` together with continuity and `f 0 ≤ 0`.

Source: Fumio Hiai, "Matrix Analysis: Matrix Monotone Functions, Matrix Means, and
Majorization", Interdisciplinary Information Sciences 16 (2010), 139–248, Theorem 2.5.2.

This localized version requires standard operator convexity on the nonnegative half-line (self-adjoint inputs with spectrum ⊆ [0,∞)) on all Hilbert spaces, together with continuity on the same domain and f(0) ≤ 0. -/
def OperatorConvexIciAllContNonposAtZero (f : ℝ → ℝ) : Prop :=
  OperatorConvexOnAll.{u} (Set.Ici (0 : ℝ)) f ∧
    ContinuousOn f (Set.Ici (0 : ℝ)) ∧
    f 0 ≤ 0
def JensenContractiveColumnCondition (f : ℝ → ℝ) : Prop :=
  ∀ ⦃A B X Y : QuantumState.B ℋ⦄,
    IsSelfAdjoint A → IsSelfAdjoint B →
    spectrum ℝ A ⊆ Set.Ici (0 : ℝ) → spectrum ℝ B ⊆ Set.Ici (0 : ℝ) →
    star X * X + star Y * Y ≤ (1 : QuantumState.B ℋ) →
    cfcR f (star X * A * X + star Y * B * Y) ≤
      star X * cfcR f A * X + star Y * cfcR f B * Y
noncomputable def blockSwap (X : (ℋ →L[ℂ] ℋ)) : (HSum ℋ →L[ℂ] HSum ℋ) :=
  blockOp (ℋ := ℋ) 0 (star X) X 0
omit [Nontrivial ℋ] in
lemma blockSwap_star (X : (ℋ →L[ℂ] ℋ)) :
    star (blockSwap (ℋ := ℋ) X) = blockSwap (ℋ := ℋ) X := by
  simp [blockSwap, blockOp_star]
omit [Nontrivial ℋ] in
lemma blockSwap_sq (X : (ℋ →L[ℂ] ℋ)) :
    blockSwap (ℋ := ℋ) X * blockSwap (ℋ := ℋ) X =
      blockDiagonal (ℋ := ℋ) (star X * X) (X * star X) := by
  ext z i
  fin_cases i <;>
    simp [blockSwap, blockOp, blockDiagonal, ContinuousLinearMap.mul_def] <;> abel
lemma star_mul_le_one (X : (ℋ →L[ℂ] ℋ)) (hX : ‖X‖ ≤ 1) :
    (star X * X : (ℋ →L[ℂ] ℋ)) ≤ 1 := by
  have h1 : star X * X ≤ algebraMap ℝ (ℋ →L[ℂ] ℋ) (‖X‖ ^ 2) := by
    simpa [pow_two] using (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := X))
  have hsq : ‖X‖ ^ 2 ≤ 1 := by
    nlinarith [hX, norm_nonneg X]
  exact h1.trans (by simpa [Algebra.algebraMap_eq_smul_one] using hsq)
lemma mul_star_le_one (X : (ℋ →L[ℂ] ℋ)) (hX : ‖X‖ ≤ 1) :
    (X * star X : (ℋ →L[ℂ] ℋ)) ≤ 1 := by
  have h1 : X * star X ≤ algebraMap ℝ (ℋ →L[ℂ] ℋ) (‖X‖ ^ 2) := by
    simpa [pow_two] using (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := star X))
  have hsq : ‖X‖ ^ 2 ≤ 1 := by
    nlinarith [hX, norm_nonneg X]
  exact h1.trans (by simpa [Algebra.algebraMap_eq_smul_one] using hsq)
lemma blockSwap_norm_le_one (X : (ℋ →L[ℂ] ℋ)) (hX : ‖X‖ ≤ 1) :
    ‖blockSwap (ℋ := ℋ) X‖ ≤ 1 := by
  have hSstar : star (blockSwap (ℋ := ℋ) X) = blockSwap (ℋ := ℋ) X :=
    blockSwap_star (ℋ := ℋ) X
  have hSstarS :
      star (blockSwap (ℋ := ℋ) X) * blockSwap (ℋ := ℋ) X =
        blockDiagonal (ℋ := ℋ) (star X * X) (X * star X) := by
    simpa only [hSstar] using blockSwap_sq (ℋ := ℋ) X
  have hDiagLe :
      blockDiagonal (ℋ := ℋ) (star X * X) (X * star X) ≤ (1 : (HSum ℋ →L[ℂ] HSum ℋ)) := by
    have hle := blockDiagonal_le_blockDiagonal (ℋ := ℋ)
      (star_mul_le_one (ℋ := ℋ) X hX) (mul_star_le_one (ℋ := ℋ) X hX)
    simpa only [blockDiagonal_one] using hle
  have hSstarSle :
      star (blockSwap (ℋ := ℋ) X) * blockSwap (ℋ := ℋ) X ≤ (1 : (HSum ℋ →L[ℂ] HSum ℋ)) := by
    simpa only [hSstarS] using hDiagLe
  have hSstarSnonneg : 0 ≤ star (blockSwap (ℋ := ℋ) X) * blockSwap (ℋ := ℋ) X :=
    star_mul_self_nonneg _
  have hnormSq : ‖star (blockSwap (ℋ := ℋ) X) * blockSwap (ℋ := ℋ) X‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hSstarSnonneg).2 hSstarSle
  have hnormSq' : ‖blockSwap (ℋ := ℋ) X‖ * ‖blockSwap (ℋ := ℋ) X‖ ≤ 1 :=
    (CStarRing.norm_star_mul_self (x := blockSwap (ℋ := ℋ) X)).symm.trans_le hnormSq
  have hsq : ‖blockSwap (ℋ := ℋ) X‖ ^ 2 ≤ 1 := by simpa [pow_two] using hnormSq'
  nlinarith [norm_nonneg (blockSwap (ℋ := ℋ) X)]
noncomputable def defectL (X : (ℋ →L[ℂ] ℋ)) : (ℋ →L[ℂ] ℋ) :=
  CFC.sqrt (1 - star X * X)
noncomputable def defectR (X : (ℋ →L[ℂ] ℋ)) : (ℋ →L[ℂ] ℋ) :=
  CFC.sqrt (1 - X * star X)
lemma blockSwap_dilation_mem_unitary (X : (ℋ →L[ℂ] ℋ)) (hX : ‖X‖ ≤ 1) :
    blockSwap (ℋ := ℋ) X + Complex.I • CFC.sqrt (1 - blockSwap (ℋ := ℋ) X ^ 2) ∈
      unitary (HSum ℋ →L[ℂ] HSum ℋ) := by
  have hSsa : IsSelfAdjoint (blockSwap (ℋ := ℋ) X) := by
    change star (blockSwap (ℋ := ℋ) X) = blockSwap (ℋ := ℋ) X
    exact blockSwap_star (ℋ := ℋ) X
  exact IsSelfAdjoint.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary _ hSsa
    (blockSwap_norm_le_one (ℋ := ℋ) X hX)
noncomputable def dilationUnitary (X : (ℋ →L[ℂ] ℋ)) (hX : ‖X‖ ≤ 1) : unitary
    (HSum ℋ →L[ℂ] HSum ℋ) :=
  ⟨blockSwap (ℋ := ℋ) X + Complex.I • CFC.sqrt (1 - blockSwap (ℋ := ℋ) X ^ 2),
    blockSwap_dilation_mem_unitary (ℋ := ℋ) X hX⟩
end Theorem252
end JensenOperatorInequality


