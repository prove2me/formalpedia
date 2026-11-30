-- Prove2me | solution 1 for GlobalTheory.EtC.KumPic.PostVal.post_eq_picClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:18:34.722523+00:00
-- url     : https://prove2.me/submissions/a7984160-3f3f-4ae9-987f-287146798102

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwZ
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_38.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneralLinearGroupDetMapFinOne
import Definitions.hex_1f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerLiftedCocycleImageEqPicardClass
import Theorems.hex_12.hex_d5.Thm_GlobalTheory_EtC_KumPic_PostVal_ev_comp_ofHom
import Theorems.hex_08.hex_2b.Thm_P2M_GlobalTheory_EtC_KumPic_PostVal_sgl__resAug_9a92efcbebdd
import Theorems.hex_dc.hex_b1.Thm_P2M_GlobalTheory_EtC_KumPic_PostVal_res__resMap_9afbc8fabee0
import Theorems.hex_fd.hex_61.Thm_GlobalTheory_EtC_PicSpec_cocycle_ext
import Theorems.hex_9f.hex_31.Thm_GlobalTheory_EtC_PicSpec_sec_eq_zero
import Theorems.hex_68.hex_fc.Thm_GlobalTheory_EtC_PicSpec_sec_map_comp
import Theorems.hex_cf.hex_d4.Thm_GlobalTheory_EtC_PicSpec_sec_map_zero
import Theorems.hex_24.hex_0d.Thm_GlobalTheory_EtC_PicSpec_spec
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KumPic
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumPic GlobalTheory.EtC.KumPic.PostVal
namespace GlobalTheory.EtC.KumPic.PostVal
theorem _root_.solution (C : Shv ℤ) (qb : C ⟶ Gm) (E : Spc) (L : E ⟶ ofCat (glCat 1))
    (a : Cocycle ((chains ℤ).obj E) (sgl C) 1)
    (ha : ∀ (U : Scheme.{0}) (x : Sx E 1 U), ∃ c : Sec C U, Sec.map qb c = unitSec (lineUnit L x) ∧
      ev a.1 1 0 (by simp) U x = Sec.map (sglι C) c) :
    HK.post ℤ _ qb 1 (CohomologyClass.mk (zcomp a (Cocycle.ofHom (resAug C)) (add_zero 1))) = picClass L := by
  obtain ⟨γ, hγ, h0, h1⟩ := GlobalTheory.EtC.PicSpec.spec L
  rw [← hγ]
  change CohomologyClass.mk (zcomp (zcomp a (Cocycle.ofHom (resAug C)) (add_zero 1))
    (Cocycle.ofHom (resMap ℤ qb)) (add_zero 1)) = _
  congr 1
  refine GlobalTheory.EtC.PicSpec.cocycle_ext _ _ (fun U x => ?_) (fun U x => ?_)
  · rw [h0]
    change ev ((a.1.comp (Cochain.ofHom (resAug C)) (add_zero 1)).comp (Cochain.ofHom (resMap ℤ qb)) (add_zero 1))
      0 1 _ U x = 0
    rw [ev_comp_ofHom, ev_comp_ofHom,
      GlobalTheory.EtC.PicSpec.sec_eq_zero (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)) (ev a.1 0 1 _ U x),
      GlobalTheory.EtC.PicSpec.sec_map_zero, GlobalTheory.EtC.PicSpec.sec_map_zero]
  · obtain ⟨c, hc, hv⟩ := ha U x
    rw [h1]
    change ev ((a.1.comp (Cochain.ofHom (resAug C)) (add_zero 1)).comp (Cochain.ofHom (resMap ℤ qb)) (add_zero 1))
      1 0 _ U x = _
    rw [ev_comp_ofHom, ev_comp_ofHom, hv, GlobalTheory.EtC.PicSpec.sec_map_comp, GlobalTheory.EtC.PicSpec.sec_map_comp, ← hc,
      GlobalTheory.EtC.PicSpec.sec_map_comp, ← Category.assoc, sglι_resAug, resι_resMap]
end GlobalTheory.EtC.KumPic.PostVal
