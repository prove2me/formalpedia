-- Prove2me | Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:35:55.659508+00:00
-- url     : https://prove2.me/theorems/edb01b04-888c-5860-819b-8fd2b05a4a26
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Defs.lean

import Definitions.hex_00.hex_b7.Def_Quantum_QuantumEntropy_Common_SupportOrder
import Definitions.hex_bd.hex_9a.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Support
import Definitions.hex_09.hex_ca.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavityLinear
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
noncomputable def sandwichedRenyiDivNN
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] (α : ℝ)
    (ρ σ : L ℋ) : EReal :=
  letI : Decidable ((1 < α ∧ ¬ SupportLE ρ σ) ∨
      (α < 1 ∧ ρ ≠ 0 ∧ (sandwichedQuasi α ρ σ).re = 0)) := Classical.propDecidable _
  if (1 < α ∧ ¬ SupportLE ρ σ) ∨
      (α < 1 ∧ ρ ≠ 0 ∧ (sandwichedQuasi α ρ σ).re = 0)
    then (⊤ : EReal)
  else ((sandwichedRenyiDiv α ρ σ : ℝ) : EReal)
end SandwichedRenyiRelativeEntropy


