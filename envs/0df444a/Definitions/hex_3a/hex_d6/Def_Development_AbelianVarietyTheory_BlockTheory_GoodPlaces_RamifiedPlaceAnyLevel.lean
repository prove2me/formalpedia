-- Prove2me | Definitions.hex_3a.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_RamifiedPlaceAnyLevel
-- name    : Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_RamifiedPlaceAnyLevel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:28:05.784178+00:00
-- url     : https://prove2.me/theorems/3ad652ad-33e4-5f72-9e8d-ef5c8a3bb915
-- title:
--   Ramified Place Any Level
-- statement:
--   Definitions and structural lemmas for Ramified Place Any Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GoodPlaces/RamifiedPlaceAnyLevel.lean

import Mathlib
import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.RamifiedPlaceAnyLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
def harmVal {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
    {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {Tc : CDVR} {io : c.F →+* Tc.Fr} {yI : IntFr Xo c Tc io}
    (C : IntegralChartA3 Xo c Tc io yI) (k : ℕ) {n : ℕ} (P : MvPolynomial (LtN Dw n) Tc.Fr)
    (f : Fin n → Germ.PS Tc.Fr 1 (chD C.ch)) : Tc.Fr :=
  letI := io.toAlgebra
  ∑ mo ∈ P.support, P.coeff mo *
    ∏ b, C.ch.B.nabVal Tc.Fr C.ch.h H.w0 k (f b) C.ch.uvec (MvPolynomial.monomial (colOf mo b) 1)
def GoodPlaceAnyLevel : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) [StarRing (𝓞 D.host.E)],
    (∀ a : 𝓞 D.host.E, star a = T.Q.H.bar a) →
    ∀ (l₂ : Level T.Q.H) (Xo₂ : Moduli (T.Q.Dw j) l₂) (c₂ : Coeff l₂)
      (Tc : CDVR) (io : c₂.F →+* Tc.Fr) (yI : IntFr Xo₂ c₂ Tc io) (e : ℕ)
      (la : HeightOneSpectrum (𝓞 c₂.F)), OverLa la Tc.V io e → yI.IsAlg →
      (∀ p ∈ D.host.condN.primeFactors, ((p : 𝓞 c₂.F) ∉ la.asIdeal)) →
      ∀ (C : IntegralChartA3 Xo₂ c₂ Tc io yI) (k : ℕ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ)
        (P : MvPolynomial (LtN (T.Q.Dw j) n) Tc.Fr), P ∈ FFV (Dw := T.Q.Dw j) Tc a n →
        ∀ f : Fin n → Germ.PS Tc.Fr 1 (chD C.ch), (∀ b, IsIntPS Tc (f b)) →
          0 ≤ nval Tc.V e (harmVal C k P f)
def RamPlaceAnyLevel : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) [StarRing (𝓞 D.host.E)],
    (∀ a : 𝓞 D.host.E, star a = T.Q.H.bar a) →
    ∀ (l₂ : Level T.Q.H) (Xo₂ : Moduli (T.Q.Dw j) l₂) (c₂ : Coeff l₂)
      (Tc : CDVR) (io : c₂.F →+* Tc.Fr) (yI : IntFr Xo₂ c₂ Tc io) (e : ℕ)
      (la : HeightOneSpectrum (𝓞 c₂.F)), OverLa la Tc.V io e → yI.IsAlg →
      ∀ p ∈ D.host.condN.primeFactors, ((p : 𝓞 c₂.F) ∈ la.asIdeal) →
      ∀ (C : IntegralChartA3 Xo₂ c₂ Tc io yI) (k : ℕ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ)
        (P : MvPolynomial (LtN (T.Q.Dw j) n) Tc.Fr), P ∈ FFV (Dw := T.Q.Dw j) Tc a n →
        ∀ f : Fin n → Germ.PS Tc.Fr 1 (chD C.ch), (∀ b, IsIntPS Tc (f b)) →
          (((-(((vLa la (p : c₂.F) : ℤ) : ℝ) * D.host.vdH p * (Formalism.L2.Pj.DF (T.Q.Dw j) a : ℝ) / 2)) : ℝ) : EReal) ≤
            nval Tc.V e (harmVal C k P f)
def ChartValAnyLevel : Prop := GoodPlaceAnyLevel ∧ RamPlaceAnyLevel
end GlobalTheory.IndefiniteRowSideFullHecke.RamifiedPlaceAnyLevel


