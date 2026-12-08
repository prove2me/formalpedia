-- Prove2me | solution 1 for GlobalTheory.LinkKapInv.kappa_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:40:43.588872+00:00
-- url     : https://prove2.me/submissions/d3b730cd-5413-4a07-aa76-0774c5edf3f9

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_e1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawCombinationsOperatorDatum
import Definitions.hex_45.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLinkKappaSurjectiveSupportedConjugateHalf
import Theorems.hex_b6.hex_4d.Thm_GlobalTheory_LinkKapInv_isHalf_mul_l
import Theorems.hex_df.hex_08.Thm_GlobalTheory_LinkKapInv_isHalf_mul_r
import Theorems.hex_d1.hex_33.Thm_GlobalTheory_LinkKapInv_isHalf_smul
import Theorems.hex_cb.hex_51.Thm_GlobalTheory_LinkKapInv_isHalf_adj
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_LinkKapInv_mul_tauPlus
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_ca.Thm_GlobalTheory_LastOpPf_mxAt_adj
import Theorems.hex_13.hex_6b.Thm_GlobalTheory_LastOpPf_mxAt_mul_l
import Theorems.hex_97.hex_e7.Thm_GlobalTheory_LastOpPf_mxAt_mul_r
import Theorems.hex_8a.hex_66.Thm_GlobalTheory_LastOpPf_mxAt_smul
import Theorems.hex_d0.hex_31.Thm_GlobalTheory_LastOpPf_ofAdj_starAdj
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_3e.hex_66.Thm_P2M_Formalism_BasicNotions_Examples__Tame_rat_mul_ec01f0845d23


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LinkKapInv
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj starAdj)
variable {D : D7}
namespace GlobalTheory.LinkKapInv
theorem _root_.solution : ∀ (D : D7) (ρ : ℕ) (B : BesLev D ρ) (L' : HSp D) (ζ' : Fin L'.rank → D.host.E) (l : Link B L' ζ')
    (S : HSp D) (P : Pl D → Prop) (h : WO B.L S), ∃ x : WO S L', l.κ S x = h ∧ (MxAt P h → MxAt P x) ∧
      ∀ e : AE D, IsHalf e h → IsHalf (cA D e) x := by
  intro D ρ B L' ζ' l S P h
  refine ⟨(rat (tauPlus l) : Mx D L'.rank B.L.rank) * starAdj B.L S h, ?_, fun hh => ?_, fun e he => ?_⟩
  · show ofAdj B.L S ((rat l.τ : Mx D B.L.rank L'.rank) * ((rat (tauPlus l) : Mx D L'.rank B.L.rank) * starAdj B.L S h)) = h
    rw [← Matrix.mul_assoc, ← rat_mul, mul_tauPlus l, rat_one, Matrix.one_mul, GlobalTheory.LastOpPf.ofAdj_starAdj]
  · exact GlobalTheory.LastOpPf.mxAt_mul_l _ (GlobalTheory.LastOpPf.mxAt_smul _ (GlobalTheory.LastOpPf.mxAt_mul_l _
      (GlobalTheory.LastOpPf.mxAt_mul_r (GlobalTheory.LastOpPf.mxAt_adj hh) _)))
  · exact isHalf_mul_l _ (isHalf_smul _ (isHalf_mul_l _ (isHalf_mul_r (isHalf_adj he) _)))
end GlobalTheory.LinkKapInv
