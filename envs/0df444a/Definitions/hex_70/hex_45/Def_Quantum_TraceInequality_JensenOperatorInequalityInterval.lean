-- Prove2me | Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
-- name    : Quantum_TraceInequality_JensenOperatorInequalityInterval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:01:18.658335+00:00
-- url     : https://prove2.me/theorems/70457f3b-32f7-57f6-b954-e185df2c1125
-- title:
--   Jensen Operator Inequality Interval
-- statement:
--   Definitions and structural lemmas for Jensen Operator Inequality Interval, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityInterval.lean

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_19.hex_83.Def_Quantum_TraceInequality_CompressionInequality_ContractionInstances
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
set_option autoImplicit true
namespace JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
namespace IntervalCompression
open HansenPedersen hiding cfcR
open HansenPedersen.ConvexityCharacterization
open scoped HansenPedersen.ConvexityCharacterization.ContractionInstances
end IntervalCompression
noncomputable local instance _p2m_local_instance_e7a0c7bc55_501 : Algebra ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_e7a0c7bc55_502 : NormedSpace ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_e7a0c7bc55_503 : Module ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_e7a0c7bc55_504 : NonnegSpectrumClass ℝ (HSum ℋ →L[ℂ] HSum ℋ) :=
  inferInstance
def IntervalBinaryConditionAll (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] (A B X Y : K →L[ℂ] K),
    IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
    star X * X + star Y * Y ≤ 1 →
    cfcR f (star X * A * X + star Y * B * Y) ≤
      star X * cfcR f A * X + star Y * cfcR f B * Y
end JensenOperatorInequality


