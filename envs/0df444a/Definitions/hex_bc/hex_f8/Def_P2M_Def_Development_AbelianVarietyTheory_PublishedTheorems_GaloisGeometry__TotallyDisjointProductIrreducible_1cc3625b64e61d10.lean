-- Prove2me | Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:22:01.176693+00:00
-- url     : https://prove2.me/theorems/bcf88ce2-5ba5-5b6c-b8a4-2e994859650d
-- title:
--   Totally Disjoint Product Irreducible
-- statement:
--   Definitions and structural lemmas for Totally Disjoint Product Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/TotallyDisjointProductIrreducible.lean

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Published
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead
def TotallyDisjointProductIrreducible : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t s s' : ℕ)
    (π₁ : Irr k r) (π₂ : Irr k t) (d : Fin s → ℕ) (d' : Fin s' → ℕ) (σ : ∀ a, Irr k (d a)) (σ' : ∀ b, Irr k (d' b)),
    IsCuspSupport π₁.π d (fun a => (σ a).π) → IsCuspSupport π₂.π d' (fun b => (σ' b).π) →
    (∀ a b (h : d a = d' b) (j : ℤ), |j| ≤ 1 →
      ¬ Nonempty ((h ▸ σ a : Irr k (d' b)).π.Equiv (twist (σ' b).π (detChar (Fin (d' b)) (absPow k (j : ℂ)))))) →
    (prod₂ π₁.π π₂.π).IsIrreducible
end GlobalTheory.Published
end


