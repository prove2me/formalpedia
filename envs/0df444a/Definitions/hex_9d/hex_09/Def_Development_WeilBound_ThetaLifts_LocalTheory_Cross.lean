-- Prove2me | Definitions.hex_9d.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_Cross
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_Cross
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:29:23.819948+00:00
-- url     : https://prove2.me/theorems/9d0971bf-3a4a-521a-b8cf-18f1807f9aed
-- title:
--   Cross
-- statement:
--   Definitions and structural lemmas for Cross, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/Cross.lean

import Definitions.hex_f2.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ n₂ n₃ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {X₂ : Spc F E n₂} {X₃ : Spc F E n₃}
structure Cross (B : Base F E) (M₂ : Model σ X₂ W) (om₂ : Rep σ X₂ W) (M : Model σ X W) (om : Rep σ X W) {P : Type} [AddCommGroup P]
    [Module ℂ P] {Q : Pl F → Type} [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] (pi₂ : SInf F (Fin n₂ × Fin d) →ₗ[ℂ] P)
    (p₂ : ∀ v, Fl F v n₂ d →ₗ[ℂ] Q v) (pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P) (p : ∀ v, Fl F v n d →ₗ[ℂ] Q v) : Prop where
  fin : ∀ v, ∀ h ∈ UAt σ W (evFin F v), ∀ φ ∈ SB _, ∀ φ' ∈ SB _, ∀ φ₁ ∈ SB _, ∀ φ₁' ∈ SB _,
    Acts (evFin F v) (om₂ (1, h)) φ φ₁ → Acts (evFin F v) (om (1, h)) φ' φ₁' → p₂ v φ = p v φ' → p₂ v φ₁ = p v φ₁'
  lie : ∀ γ ∈ Lines σ W, ∀ f ∈ M₂.Pol B.ψ B.emb, ∀ f' ∈ M.Pol B.ψ B.emb, ∀ (f₁ : SInf F _) (f₁' : SInf F _),
    ActsD (evI F) (fun t => om₂ (1, γ (Multiplicative.ofAdd t))) f f₁ →
    ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f' f₁' → pi₂ f = pi f' → pi₂ f₁ = pi f₁'
  cpt : ∀ k ∈ KInf σ W B.emb, ∀ f ∈ M₂.Pol B.ψ B.emb, ∀ f' ∈ M.Pol B.ψ B.emb, ∀ (f₁ : SInf F _) (f₁' : SInf F _),
    Acts (evI F) (om₂ (1, k)) f f₁ → Acts (evI F) (om (1, k)) f' f₁' → pi₂ f = pi f' → pi₂ f₁ = pi f₁'
variable {B : Base F E} {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type} [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)]
  {P₁ : Type} [AddCommGroup P₁] [Module ℂ P₁] {Q₁ : Pl F → Type} [∀ v, AddCommGroup (Q₁ v)] [∀ v, Module ℂ (Q₁ v)]
  {M : Model σ X W} {om : Rep σ X W} {pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P} {p : ∀ v, Fl F v n d →ₗ[ℂ] Q v}
  {M₂ : Model σ X₂ W} {om₂ : Rep σ X₂ W} {pi₂ : SInf F (Fin n₂ × Fin d) →ₗ[ℂ] P} {p₂ : ∀ v, Fl F v n₂ d →ₗ[ℂ] Q v}
  {M₁ : Model σ X₁ W₁} {om₁ : Rep σ X₁ W₁} {pi₁ : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] P₁} {p₁ : ∀ v, Fl F v n₁ d₁ →ₗ[ℂ] Q₁ v}
  {M₃ : Model σ X₃ W₁} {om₃ : Rep σ X₃ W₁} {pi₃ : SInf F (Fin n₃ × Fin d₁) →ₗ[ℂ] P₁} {p₃ : ∀ v, Fl F v n₃ d₁ →ₗ[ℂ] Q₁ v}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)} {S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁)} {H' : Plane E d d₁} {χ : Chr F E} {r : ℝ}
  {Ev : Fn F n d → Fn F n₁ d₁} {L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} {Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁}
end PositivityTheory.ThKG.Loc
end


