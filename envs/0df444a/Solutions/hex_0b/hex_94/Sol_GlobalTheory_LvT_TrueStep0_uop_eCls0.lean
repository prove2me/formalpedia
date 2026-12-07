-- Prove2me | solution 1 for GlobalTheory.LvT.TrueStep0.uop_eCls0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:15.23492+00:00
-- url     : https://prove2.me/submissions/181d6369-af94-40a2-baa4-407bbe587aa6

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_24.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainInitialLatticeCompatibleTrueColumns
import Theorems.hex_44.hex_5c.Thm_GlobalTheory_LvT_TrueStep0_valAt_eCls0
import Theorems.hex_50.hex_8d.Thm_GlobalTheory_LvT_TrueStep0_rep_eCls0_symm
import Theorems.hex_4c.hex_62.Thm_GlobalTheory_LvT_TrueStep0_up_deco0
import Theorems.hex_5b.hex_ed.Thm_GlobalTheory_LvT_TrueStep0_mem_onesAt
import Theorems.hex_8b.hex_f8.Thm_GlobalTheory_LvT_TrueStep0_uop_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_d1.hex_23.Thm_GlobalTheory_LvT_StartTie_ForgetsFrames_up
import Theorems.hex_b9.hex_61.Thm_GlobalTheory_LvT_StartTie_up_match
import Theorems.hex_70.hex_88.Thm_GlobalTheory_LvT_StartTie_valAt_rep
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
noncomputable section
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.TrueStep0
open GlobalTheory.LvT.StartTie GlobalTheory.Mem.Col2.ClsZero
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.LvT.TrueStep0
theorem _root_.solution (hI : I.Ok) (l : I.Laws) (l0 : I.Law0 l) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι)
    (v : (tw (I.tw l l0 Z) u a).A.vT) (φ : Fn (tw (I.tw l l0 Z) u I.mu0) 0) :
    (I.cols l).e0Tw u a (Uop (tw (I.tw l l0 Z) u I.mu0) 0 v φ) = Uop (tw (I.tw l l0 Z) u a) 0 v ((I.cols l).e0Tw u a φ) := by
  funext c'
  have hd := rep_eCls0_symm hI l u a c'
  have hN := congrArg (fun d : Formalism.L2.Col.DecoSet B.fields.E (B.R.N 0) _ _ => d.1.N) hd
  have hF := congrArg (fun d : Formalism.L2.Col.DecoSet B.fields.E (B.R.N 0) _ _ => d.1.f v) hd
  refine (show (I.cols l).e0Tw u a (Uop (tw (I.tw l l0 Z) u I.mu0) 0 v φ) c' =
    Uop (tw (I.tw l l0 Z) u I.mu0) 0 v φ ((I.eCls0 l u a).symm c') from rfl).trans ?_
  refine (congrFun (uop_apply (tw (I.tw l l0 Z) u I.mu0) v φ) _).trans
    (Eq.trans ?_ (congrFun (uop_apply (tw (I.tw l l0 Z) u a) v ((I.cols l).e0Tw u a φ)) c').symm)
  revert hd hN hF
  generalize (I.eCls0 l u a).symm c' = c
  intro hd hN hF
  refine Eq.trans ?e1 (up_match B.fields.emb B.embLL (l.lev u I.mu0).free0 ((l.lev u I.mu0).lev 0) ((l.lev u I.mu0).tied 0)
    ((l.lev u a).lev 0) ((l.lev u a).tied 0) v (onesAt (tw (I.tw l l0 Z) u I.mu0) v) ?hs c' _ ?hs' φ ((I.cols l).e0Tw u a φ) c.1 ((I.stp u I.mu0 0).rep c)
    hN hF ?hup)
  case e1 =>
    exact (valAt_rep B.fields.emb B.embLL (l.lev u I.mu0).free0 (fun c => ∑ x ∈ onesAt (tw (I.tw l l0 Z) u I.mu0) v c,
      valAt (I.stp u I.mu0 0) B.fields.emb B.embLL φ c.1 (((I.atIn u I.mu0).A 0).upPt v c x)) c).symm
  case hs => exact fun c x => mem_onesAt (tw (I.tw l l0 Z) u I.mu0) v c x
  case hs' => exact fun x => mem_onesAt (tw (I.tw l l0 Z) u a) v c' x
  case hup =>
    intro x hx h1
    refine valAt_eCls0 hI l u a φ _ _ _ _ ?_
    refine (up_deco0 l u I.mu0 _ _ v x hx h1).trans ((congrArg (fun d : Formalism.L2.Col.DecoSet B.fields.E (B.R.N 0) _ _ =>
      d.up v ((I.atIn u a).T : 𝓞 B.fields.E) x) hd).trans
        (up_deco0 l u a _ _ v x (hN ▸ hx) (by rw [← congrFun hF x]; exact h1)).symm)
end GlobalTheory.LvT.TrueStep0
