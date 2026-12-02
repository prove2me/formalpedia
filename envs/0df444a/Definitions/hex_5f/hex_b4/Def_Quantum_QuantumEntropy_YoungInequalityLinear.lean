-- Prove2me | Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
-- name    : Quantum_QuantumEntropy_YoungInequalityLinear
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:40:45.469337+00:00
-- url     : https://prove2.me/theorems/5fb4b1c0-8e1b-5275-94d5-c5ce46c8639d
-- title:
--   Young Inequality Linear
-- statement:
--   Definitions and structural lemmas for Young Inequality Linear, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
noncomputable instance matrixCStarAlgebra {ℋ : Type u} [Qudit ℋ] :
    CStarAlgebra (Matrix (Fin (Module.finrank ℂ ℋ)) (Fin (Module.finrank ℂ ℋ)) ℂ) where
noncomputable local instance matrixStarRingOfRing
    {n : Type*} [Fintype n] [DecidableEq n] :
    @StarRing (Matrix n n ℂ)
      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring _
        (@NonAssocRing.toNonUnitalNonAssocRing _
          (@Ring.toNonAssocRing _ Matrix.instRing))) :=
  Matrix.instStarRing
local instance matrixNonnegSpectrumClassOfRing
    {n : Type*} [Fintype n] [DecidableEq n] :
    @NonnegSpectrumClass ℝ (Matrix n n ℂ) Real.instCommSemiring Real.partialOrder
      (@Ring.toNonUnitalRing _ Matrix.instRing)
      inferInstance
      (@Algebra.toModule ℝ _ Real.instCommSemiring (@Ring.toSemiring _ Matrix.instRing)
        inferInstance) :=
  Matrix.instNonnegSpectrumClass
section ReverseYoung
end ReverseYoung


