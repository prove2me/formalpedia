-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tate_twist_generator_map_locally_surjective_of_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:41:45.883222+00:00
-- url     : https://prove2.me/submissions/53054ab0-4791-4f55-b821-94d1c9f854e0

import Definitions.hex_1c.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapIsIsoOfInjSurj
import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
import Theorems.hex_81.hex_28.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_mono__b7652ab8968d
import Theorems.hex_36.hex_fd.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_bind__9bc26d0bc092
import Theorems.hex_6e.hex_70.Thm_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_fin
import Theorems.hex_0a.hex_0f.Thm_LateralTheory_EtaleFoundations_GenIsoSurjPf_res_res
import Theorems.hex_87.hex_18.Thm_LateralTheory_EtaleFoundations_GenIsoSurjPf_res_map
import Theorems.hex_3d.hex_0e.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_sgl__inj_88dd2167d1b3
import Theorems.hex_3c.hex_21.Thm_LateralTheory_EtaleFoundations_GenIsoSurjPf_etale_tensor_pairing_sections_locally_finite_sums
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory.EtaleFoundations.GenIsoSurjPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hp : LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorMapHitsProductsLocally) : LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorMapLocallySurjective := by
  intro q _ i j k T μ hμ hk φ hφ U b
  refine loc_bind' (loc_mono' (etale_tensor_pairing_sections_locally_finite_sums (ZMod q) _ _ _ μ hμ U (Sec.map (sglι T) b)) fun V g ⟨n, a, c, hy⟩ => ?_)
  refine loc_mono' (loc_fin n _ fun m => hp q i j k T μ hk φ hφ V (a m) (c m)) fun W h hW => ?_
  choose e he using hW
  refine ⟨∑ m, e m, sglι_inj T ?_⟩
  rw [← res_map, ← res_res, hy]
  simp only [map_sum, he, μ.nat, res_map]
end LateralTheory.EtaleFoundations
