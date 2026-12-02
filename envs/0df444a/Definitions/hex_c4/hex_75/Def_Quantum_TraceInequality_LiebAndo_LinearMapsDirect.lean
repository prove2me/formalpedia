-- Prove2me | Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
-- name    : Quantum_TraceInequality_LiebAndo_LinearMapsDirect
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:41:46.821387+00:00
-- url     : https://prove2.me/theorems/c47554c8-004a-5b8c-8e19-c4a7f5d01d4a
-- title:
--   Linear Maps Direct
-- statement:
--   Definitions and structural lemmas for Linear Maps Direct, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsDirect.lean

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_1b.hex_64.Def_Quantum_TraceInequality_LiebAndo_TraceMapLM
set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean Module.End Polynomial
namespace LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
local instance linearTraceNonnegSpectrumClass :
    NonnegSpectrumClass ℝ (ℋ →L[ℂ] ℋ) :=
  CStarAlgebra.instNonnegSpectrumClass
variable [Nontrivial ℋ]
end LiebAndoTrace


