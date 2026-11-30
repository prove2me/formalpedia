-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_mem_RG_of__fed39f96a454
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:08:51.890506+00:00
-- url     : https://prove2.me/submissions/b2c4771f-ddfb-4d03-8eb4-b36ec4680173

import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
import Theorems.hex_5b.hex_9a.Thm_Formalism_L2_Pj_iterHd_eq_hdList
import Theorems.hex_c4.hex_69.Thm_Formalism_L2_Pj_app_of_mem
import Theorems.hex_19.hex_ee.Thm_Formalism_L2_Pj_inv_app
import Theorems.hex_30.hex_e3.Thm_Formalism_L2_Pj_isUnit_of_lift_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} (hw : ∀ ζ, FromW ζ (y ζ))
namespace Formalism.L2.Pj
theorem _root_.solution {g0 : B.Cusp j wF} (C : CurveModel G la g0) (f d : ↥(Frac0 (xplus X E hM) la G.w))
    (hd : ∀ ζ, (hsW hw ζ).lift (d : Lw (xplus X E hM) la G.w) ≠ 0)
    (hint : ∀ (l : List (Idx D j G.N →₀ ℕ)) (ζ : PtsG G la), 0 ≤ nval (hsW hw ζ).T.V 1 (evL (hsW hw) ζ
      (hdList (hsW hw) l (ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) * ↑(isUnit_of_lift_ne (hsW hw) hd).unit⁻¹)))) :
    ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) * ↑(isUnit_of_lift_ne (hsW hw) hd).unit⁻¹ ∈ RGW hw :=
  ⟨fun l ζ => by
    show 0 ≤ nval (hsW hw ζ).T.V 1 (evL (hsW hw) ζ (iterHd (hdL (hsW hw)) l _))
    rw [iterHd_eq_hdList]
    exact hint l ζ, (appSub _ _ _).mul_mem (app_of_mem hw f) (inv_app hw C d hd)⟩
end Formalism.L2.Pj
