-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.frame_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:44:45.495901+00:00
-- url     : https://prove2.me/submissions/f67d7673-a269-4c76-a2a2-47abc94e9b0d

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_88.hex_14.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_osmul_9c52eff98009
import Theorems.hex_19.hex_a5.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_sum_947ea933fea1
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Submodule
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (T : LocLat G Qp LL O) (i : ZMod n) {d d' : ℕ} (b : Fin d → W.DD T)
    (hb : Formalism.MainNotions.LiftingTheory.IsFrameΔ W T i b) (g : Basis (Fin d') O (Fin d → O)) :
    Formalism.MainNotions.LiftingTheory.IsFrameΔ W T i (fun k => ∑ j, g k j • b j) := by
  obtain ⟨hbm, hbu⟩ := hb
  set B : Fin d' → W.DD T := fun k => ∑ j, g k j • b j with hB
  refine ⟨fun k => Relay2.InNΔi_sum W T i _ _ fun j _ => Relay2.InNΔi_osmul W T i _ (hbm j),
    fun x hx => ?_⟩
  obtain ⟨a, ⟨hacond, hxeq⟩, hau⟩ := hbu x hx
  have ha : ∀ j, a j ∈ W.AΔ := fun j => (hacond j).1
  have hax : ∀ j, letE i * a j = a j := fun j => (hacond j).2
  let Q : Fin d → Fin d' → O := fun j k => g.repr (Pi.single j 1) k
  have hQ : ∀ j, ∑ k, Q j k • g k = Pi.single j 1 := fun j => g.sum_repr (Pi.single j 1)
  have hQm : ∀ j m, ∑ k, Q j k * g k m = (Pi.single j 1 : Fin d → O) m := by
    intro j m
    rw [← hQ j, Finset.sum_apply]
    rfl
  have hGQ : ∀ k' k, ∑ m, g k' m * Q m k = if k' = k then 1 else 0 := by
    intro k' k
    have h1 : g k' = ∑ m, g k' m • (Pi.single m 1 : Fin d → O) := by
      funext t
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    have h2 := congrArg (fun w => g.repr w k) h1
    simp only [Basis.repr_self, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul] at h2
    rw [Finsupp.single_apply] at h2
    rw [← h2]
  have hsm : ∀ (o : O) (y : W.DD T), o • y = algebraMap O (LetA O n) o • y :=
    fun o y => (algebraMap_smul (LetA O n) o y).symm
  have hbj : ∀ j, b j = ∑ k, algebraMap O (LetA O n) (Q j k) • B k := by
    intro j
    simp only [hB, hsm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ m, ∑ k, algebraMap O (LetA O n) (Q j k) * algebraMap O (LetA O n) (g k m) =
        algebraMap O (LetA O n) ((Pi.single j 1 : Fin d → O) m) := by
      intro m
      rw [← hQm j m, map_sum]
      simp only [map_mul]
    simp only [← Finset.sum_smul, this]
    rw [Finset.sum_eq_single j (fun m _ hm => by simp [hm]) (by simp)]
    simp
  let a' : Fin d' → LetA O n := fun k => ∑ j, algebraMap O (LetA O n) (Q j k) * a j
  have ha'Δ : ∀ k, a' k ∈ W.AΔ ∧ letE i * a' k = a' k := by
    intro k
    refine ⟨Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (ha j), ?_⟩
    simp only [a', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, hax j]
  have hxa' : x = ∑ k, a' k • B k := by
    calc x = ∑ j, a j • b j := hxeq
      _ = ∑ j, a j • ∑ k, algebraMap O (LetA O n) (Q j k) • B k :=
          Finset.sum_congr rfl fun j _ => by rw [← hbj j]
      _ = _ := by
          simp only [a', Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm]
  refine ⟨a', ⟨ha'Δ, hxa'⟩, fun a'' ⟨ha'', hxa''⟩ => ?_⟩
  let c : Fin d → LetA O n := fun m => ∑ k, a'' k * algebraMap O (LetA O n) (g k m)
  have hc : ∀ m, c m ∈ W.AΔ ∧ letE i * c m = c m := by
    intro m
    refine ⟨Subalgebra.sum_mem _ fun k _ =>
      Subalgebra.mul_mem _ (ha'' k).1 (Subalgebra.algebraMap_mem _ _), ?_⟩
    simp only [c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, (ha'' k).2]
  have hxc : x = ∑ m, c m • b m := by
    rw [hxa'']
    simp only [hB, c, hsm, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hca : c = a := hau c ⟨hc, hxc⟩
  funext k
  show a'' k = ∑ j, algebraMap O (LetA O n) (Q j k) * a j
  rw [← hca]
  simp only [c, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ k', ∑ j, algebraMap O (LetA O n) (Q j k) * (a'' k' * algebraMap O (LetA O n) (g k' j)) =
      a'' k' * algebraMap O (LetA O n) (if k' = k then 1 else 0) := by
    intro k'
    rw [← hGQ k' k, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  simp only [hk]
  rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
  simp
end Formalism.MainNotions.UnusedSlot80.UnivF
