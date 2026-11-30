-- Prove2me | solution 1 for Formalism.L2.Pj.inv_RG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:21.94962+00:00
-- url     : https://prove2.me/submissions/c1d3de77-d5f8-4641-93f0-0eb77049eea5

import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftUnit
import Definitions.hex_39.hex_3a.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftInSt
import Definitions.hex_29.hex_d1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelSt
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Theorems.hex_25.hex_5b.Thm_Formalism_L2_Pj_nval_inv_nonneg
import Theorems.hex_b1.hex_bd.Thm_Formalism_L2_Pj_stab_of_hdInt
import Theorems.hex_05.hex_27.Thm_Formalism_L2_Pj_evL_inv
import Theorems.hex_19.hex_ee.Thm_Formalism_L2_Pj_inv_app
import Theorems.hex_30.hex_e3.Thm_Formalism_L2_Pj_isUnit_of_lift_ne
import Theorems.hex_99.hex_b9.Thm_Formalism_L2_Pj_stabSub_inv
import Theorems.hex_98.hex_60.Thm_P2M_Formalism_L2_Pj_evW___a22b3c58d1a9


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
theorem _root_.solution {g0 : B.Cusp j wF} (C : CurveModel G la g0) (d : ↥(Frac0 (xplus X E hM) la G.w))
    (hd : ∀ ζ, (hsW hw ζ).lift (d : Lw (xplus X E hM) la G.w) ≠ 0 ∧
      vV (hsW hw ζ).T.V ((hsW hw ζ).lift (d : Lw (xplus X E hM) la G.w)) = 0)
    (hdi : HdIntAt (hsW hw) (d : Lw (xplus X E hM) la G.w)) :
    (↑(isUnit_of_lift_ne (hsW hw) (fun ζ => (hd ζ).1)).unit⁻¹ : LamL (hsW hw)) ∈ RGW hw := by
  refine ⟨stabSub_inv _ _ _ _ (stab_of_hdInt hw hdi) (fun ζ => ?_), inv_app hw C d (fun ζ => (hd ζ).1)⟩
  show 0 ≤ nval (hsW hw ζ).T.V 1 (evL (hsW hw) ζ _)
  rw [evL_inv, evW_ι]
  exact nval_inv_nonneg (hd ζ).1 (hd ζ).2
end Formalism.L2.Pj
