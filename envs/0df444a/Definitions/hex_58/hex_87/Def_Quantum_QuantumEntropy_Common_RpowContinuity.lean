-- Prove2me | Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
-- name    : Quantum_QuantumEntropy_Common_RpowContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:44:50.924341+00:00
-- url     : https://prove2.me/theorems/588769e7-8bd7-50d1-ace7-e984c5b4fdd6
-- title:
--   Rpow Continuity
-- statement:
--   Definitions and structural lemmas for Rpow Continuity, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/RpowContinuity.lean

import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
universe u
end SandwichedRenyiRelativeEntropy


