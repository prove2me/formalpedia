-- Prove2me | Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BarTorsionGenerators
-- name    : Development_AbelianVarietyTheory_BlockTheory_JetGauges_BarTorsionGenerators
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T21:38:45.811462+00:00
-- url     : https://prove2.me/theorems/92eb3354-bae3-501b-b614-d52021cb94b1
-- title:
--   Bar Torsion Generators
-- statement:
--   Definitions and structural lemmas for Bar Torsion Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BarTorsionGenerators.lean

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
section Objects
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
def IsJetLevel (l : Level H) (α : 𝓞 E) (q : ℕ) : Prop :=
  α ∈ Algebra.adjoin ℤ {H.w0} ∧ α * H.bar α = (q : 𝓞 E) ∧ Odd q ∧ q ∣ l.M ∧
    (∃ u ∈ Algebra.adjoin ℤ {H.w0}, ∃ v ∈ Algebra.adjoin ℤ {H.w0}, u * α + v * H.bar α = 1) ∧
    l.Mb ≤ Ideal.span {H.bar α}
def IsBarTorsion (Dw : Datum H) (l : Level H) (α : 𝓞 E) {n : ℕ} (x : Fin n → Dw.La) : Prop :=
  ∀ b, H.bar α • x b ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)
variable {Dw : Datum H} {l : Level H}
def gens (Xo : Moduli Dw l) (c : Coeff l) (nab : NabV Xo c) (α : 𝓞 E) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    Set (Rul Xo c) :=
  {f | ∃ (x : Fin n → Dw.La) (P : MvPolynomial (LtN Dw n) c.F),
    IsBarTorsion Dw l α x ∧ P ∈ harmA c a n ∧ IsThRule Xo c nab x P f}
def NoCommonZero (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (s : Set (Rul Xo c)) : Prop :=
  ∀ y : FrPt Xo c (CAt σ), ∃ f ∈ s, evR Xo c f y ≠ 0
end Objects
def LongNoCommonZero : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) (w : WeightFamilies.Wt D j) (α : 𝓞 D.host.E) (q : ℕ),
    D.R.r ≤ w.n → IsJetLevel T.Q.l α q → 4 * WeightAlgebra.DF w + 4 ≤ q →
    ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ →
      NoCommonZero (T.Q.Xo j) T.Q.c σ (gens (T.Q.Xo j) T.Q.c (T.nab j) α (wtA w) w.n)
def LongNoCommonZeroFree : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (nab : NabV Xo c),
    (∃ _ : StarRing (𝓞 E), IsNab Xo c nab) →
    ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (α : 𝓞 E) (q : ℕ),
      (∀ τ, Antitone fun i => a (τ, i)) → Dw.p + Dw.q ≤ n → IsJetLevel l α q → 4 * Formalism.L2.Pj.DF Dw a + 4 ≤ q →
      ∀ σ : c.F →+* ℂ, GoodEmb c σ → NoCommonZero Xo c σ (gens Xo c nab α a n)
end GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators


