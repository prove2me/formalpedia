-- Prove2me | Definitions.hex_4d.hex_bc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
-- name    : Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:24:14.739822+00:00
-- url     : https://prove2.me/theorems/4dbcea9e-b620-42a4-98bf-2d01c6f5f077
-- title:
--   Inf Span Ne Bot
-- statement:
--   Definitions and structural lemmas for Inf Span Ne Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/InfSpanNeBot.lean

import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_ef.hex_1c.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIdeal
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
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.PjFree
def levIdeal {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (l : Level H) : Ideal (𝓞 E) :=
  l.Mb ⊓ Ideal.span {(l.A : 𝓞 E)}
def levOf {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (l : Level H) {r : ℕ} (X : Data E r) :
    Subgroup (GL (Fin r) E) :=
  levelGrp (ccH E) X.Gm X.Λ (levIdeal l)
def UnfLat : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l)
    (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → ∀ k, SDTrace (U.X k).ξ0 (U.X k).Gm (U.X k).Λ
def UnfSign : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l)
    (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → 0 < r → ∀ k, ∀ τ ∈ (U.X k).Ψ, (τ (U.X k).ξ0).im < 0
def UnfLevelIn : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l)
    (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → ∀ k, ∀ γ ∈ levOf l (U.X k), ∀ x ∈ (U.X k).dom,
      ∃ γ' ∈ (U.X k).Γ, ∃ b ∈ Bor (U.X k).Ψ r, lact γ x = rmul (lact γ' x) b
def UnfBlock : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l)
    (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → ∀ k, ∀ γ ∈ (U.X k).Γ, ∀ x ∈ (U.X k).dom,
      ∃ δ ∈ levOf l (U.X k), ∃ b : Frame (U.X k).Ψ r, lact γ x = rmul (lact δ x) b ∧
        ∀ τ (a a' : Fin r), (a' : ℕ) < (U.X k).p0 → (U.X k).p0 ≤ (a : ℕ) → b τ a a' = 0
def ScalarOfBlock : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Γ₀ : Subgroup (GL (Fin r) E))
    (γ : GL (Fin r) E), 0 < X.p0 → X.p0 < r →
    (∀ x ∈ X.dom, ∃ δ ∈ Γ₀, ∃ b : Frame X.Ψ r, lact γ x = rmul (lact δ x) b ∧
      ∀ τ (a a' : Fin r), (a' : ℕ) < X.p0 → X.p0 ≤ (a : ℕ) → b τ a a' = 0) →
    ∃ s : Eˣ, ∃ δ ∈ Γ₀, (δ : Matrix (Fin r) (Fin r) E) = (s : E) • (γ : Matrix (Fin r) (Fin r) E)
def OrbitsOfIncl : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Γ₀ : Subgroup (GL (Fin r) E)),
    (∀ γ ∈ X.Γ, ∃ s : Eˣ, ∃ δ ∈ Γ₀, (δ : Matrix (Fin r) (Fin r) E) = (s : E) • (γ : Matrix (Fin r) (Fin r) E)) →
    (∀ γ ∈ Γ₀, ∀ x ∈ X.dom, ∃ γ' ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact γ x = rmul (lact γ' x) b) →
    SameOrbits X X.Γ Γ₀
def EqVolUnf : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l)
    (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → 3 ≤ r → 0 < Dw.p → 0 < Dw.q →
    ∀ (k k' : U.Comp) (x : Frame (U.X k).Ψ r) (x' : Frame (U.X k').Ψ r) (FF : Set (V (nd (U.X k))))
      (FF' : Set (V (nd (U.X k')))), IsOrth (U.X k) x → IsOrth (U.X k') x' → IsFundSet (U.X k) x FF →
      IsFundSet (U.X k') x' FF' → muF (U.X k) x FF = muF (U.X k') x' FF'
end PositivityTheory.EqVol


