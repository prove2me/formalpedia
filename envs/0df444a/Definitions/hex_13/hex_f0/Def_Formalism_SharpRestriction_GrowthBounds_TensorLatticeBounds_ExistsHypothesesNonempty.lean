-- Prove2me | Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
-- name    : Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:51:55.095556+00:00
-- url     : https://prove2.me/theorems/13f044c1-1b5d-4274-9a2a-370e1460ddf6
-- title:
--   Exists Hypotheses Nonempty
-- statement:
--   Definitions and structural lemmas for Exists Hypotheses Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExistsHypothesesNonempty.lean

import Definitions.hex_6c.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLoc
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.FrobeniusOrbits
def consts1 : Consts := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
section InstSec
variable (D : D7) (L : SizeData₂ D)
def bsOf (h t : HH D) : HH D :=
  Quotient.out (QuotientAddGroup.mk t : HH D ⧸ AddSubgroup.zmultiples h)
theorem bsOf_step (h t : HH D) : bsOf D h (t + h) = bsOf D h t := by
  have hq : (QuotientAddGroup.mk (t + h) : HH D ⧸ AddSubgroup.zmultiples h) = QuotientAddGroup.mk t := by
    rw [QuotientAddGroup.eq]
    have e : -(t + h) + t = -h := by abel
    rw [e]
    exact neg_mem (AddSubgroup.mem_zmultiples h)
  unfold bsOf
  rw [hq]
theorem bsOf_orb (h t : HH D) : ∃ i : ℕ, bsOf D h t + i • h = t := by
  have hq : (QuotientAddGroup.mk (bsOf D h t) : HH D ⧸ AddSubgroup.zmultiples h) = QuotientAddGroup.mk t :=
    Quotient.out_eq _
  rw [QuotientAddGroup.eq] at hq
  rw [← mem_multiples_iff_mem_zmultiples] at hq
  obtain ⟨i, hi⟩ := hq
  refine ⟨i, ?_⟩
  simp only at hi
  rw [hi]
  abel
open Classical in

def offOf (_j : ℕ) (z : Bool × HH D) : ℝ :=
  if IsTopPl D z then L.sc.b' / L.sc.x else if IsThickPl D z then L.sc.b else L.sc.w'' D.R.n
def instOf : Inst D L where
  bs := bsOf D
  bs_orb := bsOf_orb D
  bs_step := bsOf_step D
  off := offOf D L
  off_top := fun j z hz => by
    have := L.etaSz_pos
    unfold offOf
    rw [if_pos hz]
    exact ⟨le_rfl, by linarith⟩
  off_thin := fun j z hz => by
    have := L.etaSz_pos
    unfold offOf
    rw [if_neg hz.1, if_neg hz.2]
    exact ⟨le_rfl, by linarith⟩
  off_thick := fun j z hz => by
    have := L.etaSz_pos
    have hnt : ¬ IsTopPl D z := fun ht => by
      have h1 := ht.1
      have h2 := hz.1
      rw [h1] at h2
      exact Bool.false_ne_true h2
    unfold offOf
    rw [if_neg hnt, if_pos hz]
    exact ⟨le_rfl, by linarith⟩
  kapI := fun _ _ _ _ _ => 1
  ep := fun _ => 0
end InstSec
def GatHasPlaces (D : D7) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), 0 < (D.gat u w hg).P.nV
def latOf (D : D7) (h : GatHasPlaces D) : LatInst D where
  vOf := fun u w hg _ => ⟨0, h u w hg⟩
  Fl := fun u w hg => fillsOf (D.gat u w hg) (fun _ => ∅) D.R.t D.R.m
  Lv := fun _ _ _ => levelsOf _
  Ch := fun _ _ _ => chainOf _
  Vram := fun _ _ _ => ⊤
def twLocOf {D : D7} (Y : LatInst D) : Formalism.MainNotions.WeilJacquetShalikaLaw.TwLoc D Y where
  LC := fun _ u w hg => ⟨Y.Lv u w hg, Y.Ch u w hg⟩
  LC_muAt := fun _ _ _ => rfl
end Formalism.MainNotions.G.Inhab
end


