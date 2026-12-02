-- Prove2me | Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
-- name    : Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:35:30.778149+00:00
-- url     : https://prove2.me/theorems/235d5cff-8497-5291-9c70-008a98943913
-- title:
--   Positive Definite Geometry
-- statement:
--   Definitions and structural lemmas for Positive Definite Geometry, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/PositiveDefiniteGeometry.lean

import Definitions.hex_b2.hex_1b.Def_Quantum_TraceInequality_LiebAndo_HSBridgeCore
set_option autoImplicit true
namespace LiebAndoTrace
universe u
open LownerHeinzTheorem
open GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace
open OperatorGeometricMean
open Module.End Polynomial
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ] [Nontrivial ℋ]
local instance geometryNonnegSpectrumClass : NonnegSpectrumClass ℝ (ℋ →L[ℂ] ℋ) :=
  CStarAlgebra.instNonnegSpectrumClass
end LiebAndoTrace


