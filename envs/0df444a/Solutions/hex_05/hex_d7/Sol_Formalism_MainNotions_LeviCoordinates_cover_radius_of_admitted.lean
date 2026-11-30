-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cover_radius_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:42:11.015084+00:00
-- url     : https://prove2.me/submissions/097f4a60-e5c9-446a-8a89-3a4358f4d40c

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Theorems.hex_20.hex_de.Thm_Formalism_MainNotions_LeviCoordinates_qt_cover
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : adm5 D) : Formalism.HermitianLatticeCounting.S7.CoveringRadius2 := by
  intro V _ _ _ M hM hspan κ hκ hd x
  set N := Module.finrank ℝ V with hN
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := (stdOrthonormalBasis ℝ V).repr
  let eZ : V →ₗ[ℤ] EuclideanSpace ℝ (Fin N) := (e.toLinearEquiv.toLinearMap).restrictScalars ℤ
  have heZ : ∀ v, eZ v = e v := fun v => rfl
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin N)) := M.map eZ
  have hback : ∀ y : L, e.symm (y : EuclideanSpace ℝ (Fin N)) ∈ M := by
    rintro ⟨y, v, hv, rfl⟩
    simpa [heZ] using hv
  have hdisc : DiscreteTopology L := by
    have := hM
    refine DiscreteTopology.of_continuous_injective (f := fun y : L => (⟨e.symm y, hback y⟩ : M)) ?_ ?_
    · exact Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _
    · intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (e.symm.injective this)
  have hlat : IsZLattice ℝ L := by
    refine ⟨?_⟩
    have h1 : ((L : Submodule ℤ _) : Set (EuclideanSpace ℝ (Fin N))) = e.toLinearEquiv.toLinearMap '' (M : Set V) := rfl
    rw [h1, Submodule.span_image, hspan, Submodule.map_top, LinearEquiv.range]
  have h5 := h N L hlat
  have hd' : ∀ y ∈ dualLat L, y ≠ 0 → κ ≤ ‖y‖ := by
    intro y hy hy0
    have h1 : e.symm y ∈ Formalism.HadamardInequality.zdual M := by
      intro v hv
      obtain ⟨z, hz⟩ := hy (e v) ⟨v, hv, rfl⟩
      refine ⟨z, ?_⟩
      rw [← hz, ← e.inner_map_map, e.apply_symm_apply]
    have h2 : e.symm y ≠ 0 := fun h0 => hy0 (by simpa using congrArg e h0)
    have := hd _ h1 h2
    rwa [e.symm.norm_map] at this
  obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := qt_cover L h5 κ hκ hd' (e x)
  refine ⟨v, hv, ?_⟩
  rw [heZ, ← map_sub, e.norm_map] at hy
  exact hy
end Formalism.MainNotions.LeviCoordinates
