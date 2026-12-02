-- Prove2me | Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
-- name    : Quantum_TraceInequality_LiebAndo_LinearMapsCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:42:11.353367+00:00
-- url     : https://prove2.me/theorems/87fbfe29-b7e4-5b61-b60c-12307380eaae
-- title:
--   Linear Maps Core
-- statement:
--   Definitions and structural lemmas for Linear Maps Core, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsCore.lean

import Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean SandwichedRenyiRelativeEntropy
namespace LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
variable [Nontrivial ℋ]
end LiebAndoTrace


