-- Prove2me | Definitions.hex_f2.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:51.59849+00:00
-- url     : https://prove2.me/theorems/f223a0eb-f87c-5bf6-b76c-27574dd48750
-- title:
--   ISmul Eq Zero
-- statement:
--   Definitions and structural lemmas for ISmul Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ISmulEqZero.lean

import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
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
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
def admitted (M : Model σ X W) (S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)) (φ : ∀ v : Pl F, Fl F v n d) : Prop :=
  (∀ v, φ v ∈ S v) ∧ ∀ᶠ v in cofinite, φ v = M.vac v
structure Side (B : Base F E) (M : Model σ X W) (om : Rep σ X W) {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type}
    [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] (pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P) (p : ∀ v, Fl F v n d →ₗ[ℂ] Q v)
    (S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)) : Prop where
  good : M.IsGood B.ψ
  le : ∀ v, S v ≤ SB _
  onto : ∀ v ξ, ∃ x ∈ S v, p v x = ξ
  ontoI : ∀ ξ, ∃ f ∈ M.Pol B.ψ B.emb, pi f = ξ
  stab : ∀ v, ∀ h ∈ UAt σ W (evFin F v), ∀ x ∈ S v, ∃ x' ∈ S v, Acts (evFin F v) (om (1, h)) x x'
  cls : ∃ 𝓒 : Submodule ℂ (Fn F n d), (∀ (f : SInf F _) φ, admitted M S φ → pure f φ ∈ 𝓒) ∧
    ∀ Φ ∈ 𝓒, ∀ Ψ ∈ 𝓒, ∀ h, M.I om (Φ + Ψ) h = M.I om Φ h + M.I om Ψ h
  cont : ∀ φ, admitted M S φ → ∀ h, Continuous fun f : SInf F (Fin n × Fin d) => M.I om (pure f φ) h
  kill : ∀ f ∈ M.Pol B.ψ B.emb, ∀ φ, admitted M S φ → (pi f = 0 ∨ ∃ v, p v (φ v) = 0) → M.I om (pure f φ) = 0
  wdF : ∀ v, ∀ h ∈ UAt σ W (evFin F v), ∀ a ∈ SB _, ∀ b ∈ SB _, ∀ a' ∈ SB _, ∀ b' ∈ SB _, Acts (evFin F v) (om (1, h)) a a' →
    Acts (evFin F v) (om (1, h)) b b' → p v a = p v b → p v a' = p v b'
  wdL : ∀ γ ∈ Lines σ W, ∀ a ∈ M.Pol B.ψ B.emb, ∀ b ∈ M.Pol B.ψ B.emb, ∀ a' b' : SInf F _,
    ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) a a' →
    ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) b b' → pi a = pi b → pi a' = pi b'
  wdK : ∀ k ∈ KInf σ W B.emb, ∀ a ∈ M.Pol B.ψ B.emb, ∀ b ∈ M.Pol B.ψ B.emb, ∀ a' b' : SInf F _,
    Acts (evI F) (om (1, k)) a a' → Acts (evI F) (om (1, k)) b b' → pi a = pi b → pi a' = pi b'
  op : ∀ h ∈ UAt σ W (evI F), ∃ T, IsArchOp om (1, h) T ∧ (h ∈ KInf σ W B.emb → ∀ f ∈ M.Pol B.ψ B.emb, T f ∈ M.Pol B.ψ B.emb)
  lie : ∀ δ ∈ Lines σ W, ∀ T : ℝ → SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n × Fin d),
    (∀ t, IsArchOp om (1, δ (Multiplicative.ofAdd t)) (T t)) → ∀ f ∈ M.Pol B.ψ B.emb, ∃ f₁ ∈ M.Pol B.ψ B.emb,
      ActsD (evI F) (fun t => om (1, δ (Multiplicative.ofAdd t))) f f₁ ∧
      ∀ L : SInf F (Fin n × Fin d) →L[ℂ] ℂ, HasDerivAt (fun t => L (T t f)) (L f₁) 0
  uniq : ∀ f f₁ f₂ : SInf F (Fin n × Fin d), (∀ S, Acts (evI F) S f f₁ → Acts (evI F) S f f₂ → f₁ = f₂) ∧
    ∀ S, ActsD (evI F) S f f₁ → ActsD (evI F) S f f₂ → f₁ = f₂
abbrev sc (χ : Chr F E) (r : ℝ) (t : (AE F E)ˣ) : ℂ := (χ t : ℂ) * (((absE F E t : ℝ) ^ r : ℝ) : ℂ)
structure Br (B : Base F E) (M : Model σ X W) (om : Rep σ X W) (M₁ : Model σ X₁ W₁) (om₁ : Rep σ X₁ W₁) (H' : Plane E d d₁)
    (χ : Chr F E) (r : ℝ) (S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)) (S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁))
    (Ev : Fn F n d → Fn F n₁ d₁) (L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁))
    (Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁) : Prop where
  pol : ∀ f ∈ M.Pol B.ψ B.emb, L f ∈ M₁.Pol B.ψ B.emb
  mapS : ∀ v, ∀ x ∈ S v, Λ v x ∈ S₁ v
  fac : ∀ φ, admitted M S φ → ∀ v₀, ∃ (c : ℂ) (ψ : ∀ v, Fl F v n₁ d₁), c ≠ 0 ∧ admitted M₁ S₁ ψ ∧ (∀ v, ∃ a : ℂ, Λ v (φ v) = a • ψ v) ∧
    ∀ (f : SInf F _), ∀ x ∈ S v₀, Ev (pure f (Function.update φ v₀ x)) = c • pure (L f) (Function.update ψ v₀ (Λ v₀ x))
  kil : ∀ f ∈ M.Pol B.ψ B.emb, ∀ φ, admitted M S φ → M.I om (pure f φ) = 0 → M₁.I om₁ (Ev (pure f φ)) = 0
  rule : ∀ f ∈ M.Pol B.ψ B.emb, ∀ φ, admitted M S φ → ∀ t h₁ m, IsLevi H' t h₁ m → ∀ u ∈ unip σ W H', ∀ h',
    M₁.I om₁ (Ev (om (1, u * m) (pure f φ))) h' = sc χ r t * M₁.I om₁ (Ev (pure f φ)) (h' * h₁)
section
variable {B : Base F E} {M : Model σ X W} {om : Rep σ X W} {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type}
  [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] {pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P} {p : ∀ v, Fl F v n d →ₗ[ℂ] Q v}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)}
variable {M₁ : Model σ X₁ W₁} {om₁ : Rep σ X₁ W₁} {P₁ : Type} [AddCommGroup P₁] [Module ℂ P₁] {Q₁ : Pl F → Type}
  [∀ v, AddCommGroup (Q₁ v)] [∀ v, Module ℂ (Q₁ v)] {pi₁ : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] P₁} {p₁ : ∀ v, Fl F v n₁ d₁ →ₗ[ℂ] Q₁ v}
  {S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁)} {H' : Plane E d d₁} {χ : Chr F E} {r : ℝ} {Ev : Fn F n d → Fn F n₁ d₁}
  {L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} {Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁}
variable (B M₁ om₁ pi₁ p₁ S₁) in

def Inj : Prop := ∀ f ∈ M₁.Pol B.ψ B.emb, ∀ φ, admitted M₁ S₁ φ → pi₁ f ≠ 0 → (∀ v, p₁ v (φ v) ≠ 0) → M₁.I om₁ (pure f φ) ≠ 0
variable (B M S L Λ pi₁ p₁) in

def Pt : Prop := ∃ f ∈ M.Pol B.ψ B.emb, ∃ φ, admitted M S φ ∧ pi₁ (L f) ≠ 0 ∧ ∀ v, p₁ v (Λ v (φ v)) ≠ 0
end
end PositivityTheory.ThKG.Loc
end


