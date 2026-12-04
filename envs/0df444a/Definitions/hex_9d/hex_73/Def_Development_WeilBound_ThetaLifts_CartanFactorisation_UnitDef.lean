-- Prove2me | Definitions.hex_9d.hex_73.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UnitDef
-- name    : Development_WeilBound_ThetaLifts_CartanFactorisation_UnitDef
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:19:53.475738+00:00
-- url     : https://prove2.me/theorems/9d73db20-2b6f-5e99-9b17-7c63ea36ef6b
-- title:
--   Unit Def
-- statement:
--   Definitions and structural lemmas for Unit Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/UnitDef.lean

import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
def RadMaxAt (B : Base F E) (M : Model σ X W) (om : Rep σ X W) : Prop :=
  ∀ β : M.Pol B.ψ B.emb →ₗ⋆[ℂ] M.Pol B.ψ B.emb →ₗ[ℂ] ℂ, (∀ x y, β x y = starRingEnd ℂ (β y x)) →
    (∀ γ ∈ Lines σ X, ∀ x y : M.Pol B.ψ B.emb,
      ActsD (evI F) (fun t => om (γ (Multiplicative.ofAdd t), 1)) x.1 y.1 → β y = 0) →
    (∀ δ ∈ Lines σ W, ∀ x x₁ y y₁ : M.Pol B.ψ B.emb, ActsD (evI F) (fun t => om (1, δ (Multiplicative.ofAdd t))) x.1 x₁.1 →
      ActsD (evI F) (fun t => om (1, δ (Multiplicative.ofAdd t))) y.1 y₁.1 → β x₁ y + β x y₁ = 0) →
    ∀ P : Submodule ℂ (M.Pol B.ψ B.emb), LinearMap.ker β ≤ P →
      (∀ δ ∈ Lines σ W, ∀ x ∈ P, ∀ y : M.Pol B.ψ B.emb,
        ActsD (evI F) (fun t => om (1, δ (Multiplicative.ofAdd t))) x.1 y.1 → y ∈ P) → P ≤ LinearMap.ker β ∨ P = ⊤
def RadMax : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    RadMaxAt B G.M om ∧ RadMaxAt B G.M' om'
end PositivityTheory.ThKF
end


