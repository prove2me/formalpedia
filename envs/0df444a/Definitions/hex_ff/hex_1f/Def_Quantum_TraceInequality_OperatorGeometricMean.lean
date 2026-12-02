-- Prove2me | Definitions.hex_ff.hex_1f.Def_Quantum_TraceInequality_OperatorGeometricMean
-- name    : Quantum_TraceInequality_OperatorGeometricMean
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:34:22.633019+00:00
-- url     : https://prove2.me/theorems/ff1fc5f4-0e77-5b1b-b081-70fae68feceb
-- title:
--   Operator Geometric Mean
-- statement:
--   Definitions and structural lemmas for Operator Geometric Mean, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/OperatorGeometricMean.lean

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
set_option autoImplicit true
namespace OperatorGeometricMean
universe u
open LownerHeinzTheorem
open GeneralizedPerspectiveFunction
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
noncomputable def operatorPowerMean (α β : ℝ) (A B : QuantumState.B ℋ) : QuantumState.B ℋ :=
  generalizedPerspective (fun x : ℝ ↦ x ^ α) (fun x : ℝ ↦ x ^ β) A B
end OperatorGeometricMean


