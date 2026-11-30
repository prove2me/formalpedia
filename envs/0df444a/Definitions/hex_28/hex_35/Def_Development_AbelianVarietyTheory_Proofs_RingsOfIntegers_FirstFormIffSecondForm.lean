-- Prove2me | Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:14:09.774995+00:00
-- url     : https://prove2.me/theorems/28350a94-d8d7-4bfb-9d02-07ffbc46c796
-- title:
--   First Form Iff Second Form
-- statement:
--   Definitions and structural lemmas for First Form Iff Second Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FirstFormIffSecondForm.lean

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaValueIdentityCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
attribute [local instance] Over.cartesianMonoidalCategory
section Valuations
open IsLocalRing Polynomial
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K]
variable {W L : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field L] [Algebra W L]
  [IsFractionRing W L]
end Valuations
section Clauses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable [StarRing (𝓞 E)]
end Clauses
abbrev Comparison₂ : Type 1 :=
  ∀ (D : D7) (T : Top D) (j : ℕ) (V : CDVR) (io : T.Q.c.F →+* V.Fr) (V' : CDVR) (i : V.Fr →+* V'.Fr),
    IntFr (T.Q.Xo j) T.Q.c V io → IntFr (T.Q.Xo j) T.Q.c V' (i.comp io) → Prop
def trivialTieCondition : Comparison₂ := fun _ _ _ _ _ _ _ _ _ => True
def baseChangeTie : Comparison₂ := fun _ _ _ _ _ _ i y y' => IsBaseChange i y y'
def fullTie : Comparison₂ := fun _ _ _ _ _ _ i y y' => IsBaseChange i y y' ∧ ModelsSplit y'
def FirstForm (R : Comparison₂) : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) [StarRing (𝓞 D.host.E)]
    (nab : NabV (T.Q.Xo j) T.Q.c), IsNab (T.Q.Xo j) T.Q.c nab →
    ∀ (w : WeightFamilies.Wt D j) (x : Fin w.n → (T.Q.Dw j).La) (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F),
    P ∈ harmA T.Q.c (wtA w) w.n → ∀ f : T.R j, IsThRule (T.Q.Xo j) T.Q.c nab x P f →
    ∀ (Tc : CDVR) (io : T.Q.c.F →+* Tc.Fr) (yI : IntFr (T.Q.Xo j) T.Q.c Tc io) (e : ℕ)
      (la : HeightOneSpectrum (𝓞 T.Q.c.F)), OverLa la Tc.V io e → yI.IsAlg →
      ((T.Q.l.M : 𝓞 T.Q.c.F) ∉ la.asIdeal) →
      ∃ (T' : CDVR) (iT : Tc.Fr →+* T'.Fr) (e' : ℕ) (yI' : IntFr (T.Q.Xo j) T.Q.c T' (iT.comp io)),
        OverLa la T'.V (iT.comp io) e' ∧ yI'.IsAlg ∧ R D T j Tc io T' iT yI yI' ∧
        letI := (iT.comp io).toAlgebra
        ∃ (C : IntegralChartA3 (T.Q.Xo j) T.Q.c T' (iT.comp io) yI')
          (F : Fin w.n → LB.Sec (LPow (T.Q.Xo j).univ.t.G (T.Q.Xo j).univ.t.PP.L ((T.Q.l.M : ℤ) ^ 2)
            (ptO (T.Q.Xo j) yI'.1.x)))
          (g : Fin w.n → Germ.PS T'.Fr 1 (chD C.ch)),
          (∀ b, IsVtOver (T.Q.Xo j).univ.t.G (T.Q.Xo j).univ.t.PP T.Q.l.M (KilledBy (T.Q.Xo j) (T.Q.l.Mb ^ 2))
            yI'.1.s (levPt (T.Q.Xo j) yI'.1.x (x b)) (F b)) ∧
          (∀ b, IsGerm yI'.1 C.ch.d C.ch.x C.ch.B.A.act C.ch.e C.ch.wP (T.Q.l.M ^ 2)
            (zCast (T.Q.Xo j).univ.t.G (natCast_sq T.Q.l.M) (F b)) (g b)) ∧
          (∀ b, IsIntPS T' (g b)) ∧
          iT (evI yI f) = (iT.comp io) (((T.Q.l.M : T.Q.c.F) ^ P.totalDegree)⁻¹) *
            ∑ mo ∈ (P.map (iT.comp io)).support, (P.map (iT.comp io)).coeff mo *
              ∏ b, C.ch.B.nabVal T'.Fr C.ch.h T.Q.H.w0 (T.Q.l.M ^ 2) (g b) C.ch.uvec
                (MvPolynomial.monomial (colOf mo b) 1)
def SecondForm (R : Comparison₂) : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) [StarRing (𝓞 D.host.E)]
    (nab : NabV (T.Q.Xo j) T.Q.c), IsNab (T.Q.Xo j) T.Q.c nab →
    ∀ (w : WeightFamilies.Wt D j) (x : Fin w.n → (T.Q.Dw j).La) (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F),
    P ∈ harmA T.Q.c (wtA w) w.n →
    ∀ f : T.R j, IsThRule (T.Q.Xo j) T.Q.c nab x P f →
    ∀ (V : CDVR) (io : T.Q.c.F →+* V.Fr) (y : IntFr (T.Q.Xo j) T.Q.c V io) (e : ℕ)
      (la : HeightOneSpectrum (𝓞 T.Q.c.F)), OverLa la V.V io e → y.IsAlg →
      ((T.Q.l.M : 𝓞 T.Q.c.F) ∉ la.asIdeal) →
      ∃ (V' : CDVR) (i : V.Fr →+* V'.Fr) (r : ℕ) (y' : IntFr (T.Q.Xo j) T.Q.c V' (i.comp io))
        (F : Fin w.n → LevelSec y') (C : IntegralChartA3 (T.Q.Xo j) T.Q.c V' (i.comp io) y')
        (g : Fin w.n → Germ.PS V'.Fr 1 (chD C.ch)),
        IsRamExt V V' i r ∧ y'.IsAlg ∧ R D T j V io V' i y y' ∧
        (∀ b, IsLevelTranslate y' (x b) (F b)) ∧
        (∀ b, IsLevelGerm C (F b) (g b)) ∧ (∀ b, IsIntPS V' (g b)) ∧
        i (evI y f) = ((T.Q.l.M : V'.Fr) ^ P.totalDegree)⁻¹ * harmComb C P g
end GlobalTheory.ThetaValueIdentityCompare


