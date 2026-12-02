-- Prove2me | Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
-- name    : Quantum_TraceInequality_JensenOperatorInequality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:52:32.653186+00:00
-- url     : https://prove2.me/theorems/96174b5e-1e12-5bef-a2fc-bd5d0659ed6d
-- title:
--   Jensen Operator Inequality
-- statement:
--   Definitions and structural lemmas for Jensen Operator Inequality, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequality.lean

import Definitions.hex_5c.hex_43.Def_Quantum_TraceInequality_JensenOperatorInequalityIImpIV
set_option autoImplicit true
set_option linter.style.longLine false
namespace JensenOperatorInequality
universe u
open LownerHeinzTheorem
section Theorem252
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
noncomputable local instance _p2m_local_instance_731ddc9252_32 : Algebra ℝ (HSum ℋ →L[ℂ] HSum ℋ) := by infer_instance
noncomputable local instance _p2m_local_instance_731ddc9252_33 : NormedSpace ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_731ddc9252_34 : Module ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_731ddc9252_37 : NonnegSpectrumClass ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
omit ℋ [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [Nontrivial ℋ] in
/--
Uniform version of Condition (iv), with the Hilbert space arbitrary in the same universe.
This is the theorem-level uniform counterpart to the operator-level `...All` predicates.

Source: Fumio Hiai, "Matrix Analysis: Matrix Monotone Functions, Matrix Means, and
Majorization", Interdisciplinary Information Sciences 16 (2010), 139–248, Theorem 2.5.2.
-/
def JensenContractionConditionAll (f : ℝ → ℝ) : Prop :=
  ∀ {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K],
    JensenContractionCondition (ℋ := K) f
end Theorem252
end JensenOperatorInequality


