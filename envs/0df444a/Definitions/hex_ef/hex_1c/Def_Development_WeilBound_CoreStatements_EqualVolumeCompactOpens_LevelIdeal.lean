-- Prove2me | Definitions.hex_ef.hex_1c.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIdeal
-- name    : Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIdeal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:10:58.4479+00:00
-- url     : https://prove2.me/theorems/ef1cbe54-f39c-545a-93dc-791ed198da86
-- title:
--   Level Ideal
-- statement:
--   Definitions and structural lemmas for Level Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/LevelIdeal.lean

import Definitions.hex_1b.hex_4e.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_EqVolSDOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
  ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
def Rescale : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (t : E), cc t = t →
    (∀ τ ∈ X.Ψ, 0 < (τ t).re) →
    ∃ Y : Data E r, Y.Ψ = X.Ψ ∧ Y.p0 = X.p0 ∧ Y.Gm = t • X.Gm ∧ Y.Γ = X.Γ ∧
      (∀ Γ Γ', SameOrbits X Γ Γ' → SameOrbits Y Γ Γ') ∧
      ∀ x FF, IsOrth X x → IsFundSet X x FF →
        ∃ y FF', IsOrth Y y ∧ IsFundSet Y y FF' ∧ muF Y y FF' = muF X x FF
def LevelIdeal : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (Λ : Submodule (𝓞 E) (Fin N → E)) (𝔪 𝔪' : Ideal (𝓞 E)) (M A : ℕ)
    (γ : Matrix (Fin N) (Fin N) E), IsLat Λ → 0 < M → 𝔪' * 𝔪 = Ideal.span {(M : 𝓞 E)} → (∀ x ∈ Λ, γ *ᵥ x ∈ Λ) →
    (((∀ x ∈ 𝔪 • Λ, ∃ e ∈ Λ, γ *ᵥ x = x + M • e) ∧ ∀ x ∈ Λ, ∃ e ∈ Λ, γ *ᵥ x = x + A • e) ↔
      ∀ x ∈ Λ, γ *ᵥ x - x ∈ (𝔪' ⊓ Ideal.span {(A : 𝓞 E)}) • Λ)
def EqVolTr : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)]
    (r : ℕ) (X X' : Data E r) (L L' : Submodule (𝓞 E) (Fin r → E)) (𝔞 : Ideal (𝓞 E)) (ξ ξ' : E),
    X.Ψ = X'.Ψ → X.p0 = X'.p0 → 3 ≤ r → 0 < X.p0 → X.p0 < r → IsLat L → IsLat L' →
    cc ξ = -ξ → cc ξ' = -ξ' → (∀ τ ∈ X.Ψ, 0 < (τ ξ).im * (τ ξ').im) → SDTrace ξ X.Gm L → SDTrace ξ' X'.Gm L' →
    𝔞 ≠ ⊥ → Neat (IsCMField.complexConj E) 𝔞 →
    SameOrbits X X.Γ (levelGrp (ccH E) X.Gm L 𝔞) → SameOrbits X' X'.Γ (levelGrp (ccH E) X'.Gm L' 𝔞) →
    ∀ (x : Frame X.Ψ r) (x' : Frame X'.Ψ r) (FF : Set (V (nd X))) (FF' : Set (V (nd X'))),
      IsOrth X x → IsOrth X' x' → IsFundSet X x FF → IsFundSet X' x' FF' → muF X x FF = muF X' x' FF'
end PositivityTheory.EqVol


