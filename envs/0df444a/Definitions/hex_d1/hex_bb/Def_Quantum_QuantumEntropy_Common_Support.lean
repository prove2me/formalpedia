-- Prove2me | Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
-- name    : Quantum_QuantumEntropy_Common_Support
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:42:42.257714+00:00
-- url     : https://prove2.me/theorems/d1bb77d7-cc5a-581c-bcdd-1d77ec1a8c60
-- title:
--   Support
-- statement:
--   Definitions and structural lemmas for Support, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/Support.lean

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open QuantumState
universe u
def SupportLE {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] (ρ σ : L ℋ) : Prop :=
  LinearMap.ker σ ≤ LinearMap.ker ρ
end SandwichedRenyiRelativeEntropy


