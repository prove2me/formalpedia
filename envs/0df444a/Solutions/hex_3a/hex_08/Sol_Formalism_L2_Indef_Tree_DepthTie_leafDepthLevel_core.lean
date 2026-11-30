-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.leafDepthLevel_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:14.750611+00:00
-- url     : https://prove2.me/submissions/c91addb3-9fbd-4d26-aba2-4853fce0be2e

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_fd.hex_8a.Thm_Formalism_L2_Indef_Tree_DepthTie_leafDepthLevel_depth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (T : Core D) [StarRing (𝓞 D.host.E)] (Dd : DepData D.host.E)
variable {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
  (O : OnObj S P oc) (ι : Bs.J → ℕ)
namespace Formalism.L2.Indef.Tree.DepthTie
theorem _root_.solution (N : IndefNum Bs) (Nd : NumDatum) (hL : LawsPi T Dd)
    (hE : ∀ v j, O.E v j = EAt (Xo := T.Q.Xo (ι j)) (c := T.Q.c) (LL := K) Dd v (ι j))
    (hσ : ∀ v j, O.σ v j = sigAt (Dw := T.Q.Dw (ι j)) (H := T.Q.H) (LL := K) Dd (ι j))
    (hnn : ∀ j, O.nnK j = nnKAt (H := T.Q.H) (LL := K) Dd (ι j)) (hT : O.T = ((Dd.Q.T : ℕ) : ℝ))
    (hpr : O.g1 = Dd.Q.g1 ∧ O.g2 = Dd.Q.g2 ∧ O.q1 = Dd.Q.q1 ∧ O.dd = Dd.Q.dd ∧ O.sm = Dd.Q.sm)
    (hconj : ∀ a : 𝓞 D.host.E, star (algebraMap (𝓞 D.host.E) K a) = algebraMap (𝓞 D.host.E) K (T.Q.H.bar a))
    (hD : ∀ j, Nd.Dplus (ι j) = (Dd.Dp (ι j) : ℚ) ∧ Nd.Dminus (ι j) = (Dd.Dm (ι j) : ℚ))
    (hPg : LeafPage O) (tF : ContentEqualsDatumContent N Nd ι) (tP : TiePrimes O Nd) (Dk : Bs.J → ℝ)
    (iD : DegScale O (fun j => (DF (T.Q.Dw (ι j)) (Dd.aL (ι j)) : ℝ)) Dk) (iP : DegLevelPage O Dk)
    (iR : RamLevel O (e2 T.Q.c)) : LeafDepthLevel N O := leafDepthLevel_depth T.Q.Xo T.Q.c Dd O ι N Nd hE hσ hnn hT hpr hL.piSplit hconj hD hPg
    hL.tPos tF tP Dk iD iP iR
end Formalism.L2.Indef.Tree.DepthTie
