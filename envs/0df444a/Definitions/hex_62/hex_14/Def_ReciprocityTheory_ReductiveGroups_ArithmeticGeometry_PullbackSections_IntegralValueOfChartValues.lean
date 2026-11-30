-- Prove2me | Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:20:03.19165+00:00
-- url     : https://prove2.me/theorems/6214e51c-7777-50d6-9852-f7b87c30ce99
-- title:
--   Integral Value Of Chart Values
-- statement:
--   Definitions and structural lemmas for Integral Value Of Chart Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/IntegralValueOfChartValues.lean

import Definitions.hex_38.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueBoundRamified
import Definitions.hex_83.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PlaceBoundOwnPrimeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
def HarmonicValueAtIntegralPoint : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) [StarRing (𝓞 D.host.E)]
    (nab : NabV (T.Q.Xo j) T.Q.c), IsNab (T.Q.Xo j) T.Q.c nab →
    ∀ (w : WeightFamilies.Wt D j) (x : Fin w.n → (T.Q.Dw j).La) (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F),
    P ∈ harmA T.Q.c (wtA w) w.n → ∀ f : T.R j, IsThRule (T.Q.Xo j) T.Q.c nab x P f →
    ∀ (Tc : CDVR) (io : T.Q.c.F →+* Tc.Fr) (yI : IntFr (T.Q.Xo j) T.Q.c Tc io) (e : ℕ)
      (la : HeightOneSpectrum (𝓞 T.Q.c.F)), OverLa la Tc.V io e → yI.IsAlg →
      ((T.Q.l.M : 𝓞 T.Q.c.F) ∉ la.asIdeal) →
      ∃ (T' : CDVR) (io' : T.Q.c.F →+* T'.Fr) (e' : ℕ) (yI' : IntFr (T.Q.Xo j) T.Q.c T' io'),
        OverLa la T'.V io' e' ∧ yI'.IsAlg ∧
        ∃ (C : IntegralChartA3 (T.Q.Xo j) T.Q.c T' io' yI') (P' : MvPolynomial (LtN (T.Q.Dw j) w.n) T'.Fr)
          (g : Fin w.n → Germ.PS T'.Fr 1 (chD C.ch)),
          P' ∈ FFV (Dw := T.Q.Dw j) T' (wtA w) w.n ∧ (∀ b, IsIntPS T' (g b)) ∧
          letI := io'.toAlgebra
          nval Tc.V e (evI yI f) = nval T'.V e' (∑ mo ∈ P'.support, P'.coeff mo *
            ∏ b, C.ch.B.nabVal T'.Fr C.ch.h T.Q.H.w0 (T.Q.l.M ^ 2) (g b) C.ch.uvec
              (MvPolynomial.monomial (colOf mo b) 1))
end ReciprocityTheory.ChartRestriction.G.PullbackSections


