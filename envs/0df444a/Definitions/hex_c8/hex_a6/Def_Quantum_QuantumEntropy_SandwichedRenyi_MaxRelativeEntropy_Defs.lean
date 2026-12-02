-- Prove2me | Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:36:46.538772+00:00
-- url     : https://prove2.me/theorems/c8a6ec5e-29af-536e-9d58-8e9608e1aad0
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean

import Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Theorems.hex_93.hex_89.Thm_QuantumChannel_exists_re_inner_pos_of_ne_zero
import Theorems.hex_a3.hex_65.Thm_QuantumChannel_re_inner_le_of_le_smul

set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
section MaxRelEntropy
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
def maxRelSet (ρ σ : L ℋ) : Set ℝ :=
  {lam : ℝ | 0 ≤ lam ∧ ρ ≤ (lam : ℂ) • σ}
@[deprecated (since := "2026-09-05")]
alias re_inner_le_of_le_smul := QuantumChannel.re_inner_le_of_le_smul
@[deprecated (since := "2026-09-05")]
alias exists_re_inner_pos_of_ne_zero := QuantumChannel.exists_re_inner_pos_of_ne_zero
noncomputable def maxRelEntropyNN (ρ σ : L ℋ) : EReal :=
  letI : Decidable (SupportLE ρ σ) := Classical.propDecidable _
  if SupportLE ρ σ then
    ((Real.log ‖CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2))‖ : ℝ) : EReal)
  else (⊤ : EReal)
end MaxRelEntropy
end SandwichedRenyiRelativeEntropy


