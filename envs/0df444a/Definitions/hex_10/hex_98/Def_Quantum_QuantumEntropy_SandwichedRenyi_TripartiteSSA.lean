-- Prove2me | Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T03:52:21.455006+00:00
-- url     : https://prove2.me/theorems/1098229a-9d69-5883-9784-1e93c72e9bad
-- title:
--   Tripartite SSA
-- statement:
--   Definitions and structural lemmas for Tripartite SSA, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/TripartiteSSA.lean

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
set_option autoImplicit true
open QuantumState QuantumChannel VonNeumann TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder
namespace SandwichedRenyiRelativeEntropy
universe u
variable {A B C : Type u} [Qudit A] [Qudit B] [Qudit C]
noncomputable def tripartiteReference (X : L (A ⊗[ℂ] B)) (Y : L C) :
    L (A ⊗[ℂ] (B ⊗[ℂ] C)) :=
  conjugateEnd (TensorProduct.assoc ℂ A B C) (TensorProduct.map X Y)
variable [Nontrivial A] [Nontrivial B] [Nontrivial C]
end SandwichedRenyiRelativeEntropy


