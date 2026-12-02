-- Prove2me | Definitions.hex_1f.hex_87.Def_Quantum_QuantumEntropy_UmegakiDPI_Interface
-- name    : Quantum_QuantumEntropy_UmegakiDPI_Interface
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T01:00:02.741463+00:00
-- url     : https://prove2.me/theorems/1f875e34-9736-59e3-8fcc-d8eac514f53b
-- title:
--   Interface
-- statement:
--   Definitions and structural lemmas for Interface, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Interface.lean

import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
set_option autoImplicit true
namespace UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel
open SandwichedRenyiRelativeEntropy
universe u
def MonotoneOnPosDef : Prop :=
  ∀ {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦) {ρ σ : L ℋ},
    ρ ∈ pdSetLM (ℋ := ℋ) → σ ∈ pdSetLM (ℋ := ℋ) →
    Φ.toFun ρ ∈ pdSetLM (ℋ := 𝒦) → Φ.toFun σ ∈ pdSetLM (ℋ := 𝒦) →
    umegakiNorm (Φ.toFun ρ) (Φ.toFun σ) ≤ umegakiNorm ρ σ
inductive ProviderRoute
  | sandwichedRenyi
  | hiaiPetz
structure Provider where
  route : ProviderRoute
  monotoneOnPosDef : MonotoneOnPosDef.{u}
@[deprecated MonotoneOnPosDef (since := "2026-09-02")]
abbrev MonotonePdStmt : Prop := MonotoneOnPosDef.{u}
end UmegakiDPI


