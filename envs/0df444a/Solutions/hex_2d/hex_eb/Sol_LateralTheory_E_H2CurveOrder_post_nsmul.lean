-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.post_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:05:50.798795+00:00
-- url     : https://prove2.me/submissions/6ddbe7fb-297e-44ef-8925-ff20398a3060

import Definitions.hex_0d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumDeltaPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Definitions.hex_da.hex_a7.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPfGlue
import Definitions.hex_2e.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
import Theorems.hex_87.hex_0a.Thm_LateralTheory_E_H2CurveOrder_resMap_nsmul_homotopy
import Theorems.hex_c7.hex_76.Thm_LateralTheory_E_H2CurveOrder_ofHom_nsmul
import Theorems.hex_2c.hex_cd.Thm_P2M_LateralTheory_E_H2CurveOrder_comp_nsmul__8c34a1b771c4
import Theorems.hex_e6.hex_39.Thm_LateralTheory_E_H2CurveOrder_mk_nsmul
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder
open LateralTheory.E.E4 LeafKumSeqPf KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder
theorem _root_.solution (K : Cx ℤ) (F : Shv ℤ) (q : ℕ) (n : ℤ) (x : HK ℤ K F n) :
    HK.post ℤ K (q • 𝟙 F) n x = q • x := by
  obtain ⟨H⟩ := resMap_nsmul_homotopy F q
  obtain ⟨a, rfl⟩ := CohomologyClass.mk_surjective x
  rw [← mk_nsmul]
  show CohomologyClass.mk _ = CohomologyClass.mk _
  rw [← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff,
    mem_coboundaries_iff _ (n - 1) (by omega)]
  refine ⟨a.1.comp (Cochain.ofHomotopy H) (by omega), ?_⟩
  rw [δ_comp _ _ _ (n + 1) 0 n (by omega) rfl (by omega), δ_ofHomotopy, Cocycle.δ_eq_zero, ofHom_nsmul,
    Cochain.comp_sub, comp_nsmul']
  simp [zcomp]
  rfl
end LateralTheory.E.H2CurveOrder
