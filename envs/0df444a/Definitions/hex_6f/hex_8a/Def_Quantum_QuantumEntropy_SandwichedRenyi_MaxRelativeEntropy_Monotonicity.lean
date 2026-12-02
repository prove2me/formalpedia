-- Prove2me | Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:41:52.133714+00:00
-- url     : https://prove2.me/theorems/6f8ae0f6-1cd2-59c2-96a4-9c71a4ff0049
-- title:
--   Monotonicity
-- statement:
--   Definitions and structural lemmas for Monotonicity, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
set_option autoImplicit true
section EigenvectorTransport
open QuantumState
end EigenvectorTransport
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
section MaxRelEntropy
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
section
end
end MaxRelEntropy
end SandwichedRenyiRelativeEntropy


