-- Prove2me | Definitions.hex_7e.hex_7a.Def_Quantum_QuantumEntropy_SandwichedRenyi_PositiveDefiniteLinear
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_PositiveDefiniteLinear
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:30:30.131628+00:00
-- url     : https://prove2.me/theorems/7e7aba69-4a56-56bf-833e-9dfa9294d8a6
-- title:
--   Positive Definite Linear
-- statement:
--   Definitions and structural lemmas for Positive Definite Linear, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/PositiveDefiniteLinear.lean

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
section RepresentationSupport
universe uRep
variable {ℋ : Type uRep} [Qudit ℋ]
end RepresentationSupport
section Monotonicity
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]
end Monotonicity
end SandwichedRenyiRelativeEntropy


