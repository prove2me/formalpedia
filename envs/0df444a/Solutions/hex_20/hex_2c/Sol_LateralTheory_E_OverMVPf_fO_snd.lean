-- Prove2me | solution 1 for LateralTheory.E.OverMVPf.fO_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:50.026534+00:00
-- url     : https://prove2.me/submissions/4831c497-f0d8-450f-be6f-672d53086701

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
import Theorems.hex_de.hex_55.Thm_LateralTheory_E_OverMVPf_resO_snd
import Theorems.hex_ee.hex_e4.Thm_P2M_LateralTheory_E_OverMVPf_kk_fst__814f5818d7f9
import Theorems.hex_0e.hex_dc.Thm_LateralTheory_E_OverMVPf_fO_fst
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


attribute [reassoc] LateralTheory.E.OverMVPf.resO_snd
attribute [reassoc] LateralTheory.E.OverMVPf.kk_fst'
attribute [reassoc] LateralTheory.E.OverMVPf.fO_fst

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}
namespace LateralTheory.E.OverMVPf
theorem _root_.solution {Y : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) (U : S.Opens) :
    fO f p U ≫ pullback.snd p U.ι = pullback.snd (f ≫ p) U.ι := by
  simp only [fO, pullback.map, pullback.lift_snd, Category.comp_id]
end LateralTheory.E.OverMVPf
