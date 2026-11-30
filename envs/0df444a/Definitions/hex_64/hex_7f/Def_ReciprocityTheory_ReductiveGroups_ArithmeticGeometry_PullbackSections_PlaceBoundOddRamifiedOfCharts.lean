-- Prove2me | Definitions.hex_64.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceBoundOddRamifiedOfCharts
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceBoundOddRamifiedOfCharts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T20:54:14.051163+00:00
-- url     : https://prove2.me/theorems/647f727b-3745-4d26-b429-8aa0367db7bf
-- title:
--   Place Bound Odd Ramified Of Charts
-- statement:
--   Definitions and structural lemmas for Place Bound Odd Ramified Of Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/PlaceBoundOddRamifiedOfCharts.lean

import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
def vdP (D : D7) (p : ℕ) : ℝ := if p = 2 then (D.R.e : ℝ) + 1 - (2 : ℝ)⁻¹ ^ D.R.e else 1 / 2
def ChartValueRamified : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) [StarRing (𝓞 D.host.E)]
    (nab : NabV (T.Q.Xo j) T.Q.c), IsNab (T.Q.Xo j) T.Q.c nab →
    ∀ (w : WeightFamilies.Wt D j) (x : Fin w.n → (T.Q.Dw j).La) (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F),
    P ∈ harmA T.Q.c (wtA w) w.n → ∀ f : T.R j, IsThRule (T.Q.Xo j) T.Q.c nab x P f →
    ∀ (Tc : CDVR) (io : T.Q.c.F →+* Tc.Fr) (yI : IntFr (T.Q.Xo j) T.Q.c Tc io) (e : ℕ)
      (la : HeightOneSpectrum (𝓞 T.Q.c.F)), OverLa la Tc.V io e → yI.IsAlg →
      ∀ p ∈ ({2, D.host.q, D.host.d} : Finset ℕ), ((p : 𝓞 T.Q.c.F) ∈ la.asIdeal) →
      IntegralChartA3 (T.Q.Xo j) T.Q.c Tc io yI →
      (((-(((vLa la (p : T.Q.c.F) : ℤ) : ℝ) * vdP D p * (DF w : ℝ) / 2)) : ℝ) : EReal) ≤ nval Tc.V e (evI yI f)
end ReciprocityTheory.ChartRestriction.G.PullbackSections


