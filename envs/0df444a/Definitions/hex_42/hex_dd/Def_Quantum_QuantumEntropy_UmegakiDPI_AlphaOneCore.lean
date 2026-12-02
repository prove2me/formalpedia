-- Prove2me | Definitions.hex_42.hex_dd.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneCore
-- name    : Quantum_QuantumEntropy_UmegakiDPI_AlphaOneCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:43:09.398671+00:00
-- url     : https://prove2.me/theorems/42dd63fc-2408-5a35-b3f8-a3423910569f
-- title:
--   Alpha One Core
-- statement:
--   Definitions and structural lemmas for Alpha One Core, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneCore.lean

import Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
section Umegaki
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
noncomputable def umegakiNorm (ρ σ : L ℋ) : ℝ :=
  (Tr (ρ * (CFC.log ρ - CFC.log σ))).re / (Tr ρ).re
noncomputable def umegakiRelEntropyNN (ρ σ : L ℋ) : EReal :=
  letI : Decidable (SupportLE ρ σ) := Classical.propDecidable _
  if SupportLE ρ σ
    then ((umegakiNorm ρ σ : ℝ) : EReal) else (⊤ : EReal)
end Umegaki
end SandwichedRenyiRelativeEntropy


