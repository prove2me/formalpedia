-- Prove2me | Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
-- name    : Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:47.432148+00:00
-- url     : https://prove2.me/theorems/3d27c1b3-5e51-5657-af82-18a90e4449a5
-- title:
--   Key AOf
-- statement:
--   Definitions and structural lemmas for Key AOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/KeyAOf.lean

import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
def KeyB (e₁ e₂ s : ℤˣ) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (R : RealMaps F a (b + 2)) (R₁ : RealMaps F a b),
      ∃ C : ℂ, C ≠ 0 ∧ ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      Below (G.p + G.q) →
      (∀ c₁, PolConst B G₁ X om₁ om₁' R₁ Rf₁ c₁ → ∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' → ∀ fa fb fa' fb',
        Split2 G₁.W H' X (G.M.I om Φ) fa fb → Split2 G₁.W H' X (G.M'.I om' Φ') fa' fb' →
        ∀ h₁ m, IsLevi (W₁ := G₁.W) H' 1 h₁ m →
          (C * stepFac B X e₁ e₂ s H.𝔟 H'.𝔟 (-(((a - (b + 2)) / 2 : ℕ) : ℤ)) *
            charL X.ν (X.S₀ : Set (Pl F)) ((((a - (b + 2)) / 2 : ℕ) : ℂ) + 1)) * fb m = c₁ * fb' m) ∧
      ∃ Φ ∈ PolData B G.M, ∀ fa fb, Split2 G₁.W H' X (G.M.I om Φ) fa fb →
        ∃ h₁ m, IsLevi (W₁ := G₁.W) H' 1 h₁ m ∧ fb m ≠ 0
def RelA {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' d₁ : ℕ} (G : Geo σ a a') (W₁ : Spc F E d₁)
    (H' : Plane E (a + a') d₁) (X : Chars F E) (f f' fa' : UA σ G.W.J → ℂ) (k : ℂ) : Prop :=
  Split2 W₁ H' X f' fa' 0 ∧ ∀ fa fb, Split2 W₁ H' X f fa fb → ∀ h₁ m, IsLevi (W₁ := W₁) H' 1 h₁ m → fa m = k * fa' m
def KeyA (e₁ e₂ s : ℤˣ) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (R : RealMaps F (b + 2) a') (R₁ : RealMaps F b a'),
      ∃ C : ℂ, C ≠ 0 ∧ ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      Below (G.p + G.q) → ∀ c₁, PolConst B G₁ X om₁ om₁' R₁ Rf₁ c₁ → ∀ k,
        k = C * stepFac B X e₁ e₂ s H.𝔟 H'.𝔟 (1 - (((b + 2 - a') / 2 : ℕ) : ℤ)) *
          charL X.ν (X.S₀ : Set (Pl F)) (((b + 2 - a') / 2 : ℕ) : ℂ) * c₁ →
        (∀ Φ Φ', PolMatch B G X R Rf Φ Φ' → ∃ fa', RelA G G₁.W H' X (G.M.I om Φ) (G.M'.I om' Φ') fa' k) ∧
        ∃ Φ Φ' fa', PolMatch B G X R Rf Φ Φ' ∧ RelA G G₁.W H' X (G.M.I om Φ) (G.M'.I om' Φ') fa' k ∧
          ∃ h₁ m, IsLevi (W₁ := G₁.W) H' 1 h₁ m ∧ fa' m ≠ 0
end PositivityTheory.ThKG
end


