-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.wach_frobenius_lattice_unramified_functor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:51:30.877334+00:00
-- url     : https://prove2.me/submissions/661dfe25-8609-43ae-b415-16a6da06f9f0

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_1c.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_sub
import Theorems.hex_bf.hex_ec.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_zero
import Theorems.hex_42.hex_10.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM___b61be1fe8fdf
import Theorems.hex_4e.hex_55.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM__K_f98d7a627b28
import Theorems.hex_e0.hex_ca.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_inj
import Theorems.hex_d8.hex_0c.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_map
import Theorems.hex_6c.hex_40.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_wach_frobenius_divisibility_ringA
import Theorems.hex_c5.hex_b1.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_coc_of
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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


attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.latD_φ
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.latD_γ

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
open Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
theorem _root_.solution [IsDomain O] (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (h2a : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexFirstProperty W) (hnat : Formalism.MainNotions.DeltaInvariantLattices.ClKNatG W)
    (hcomp : IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O) : Formalism.MainNotions.WachCoordinates.F1 W := by
  replace hnat : W.ClKNat := hnat (fun hp => absurd hp hA.2.2)
  have hg : W.gamK = W.gam := W.gamK_eq_one hA.2.1 hA.2.2
  intro h M hM
  refine ⟨fun T hT hJ => ?_, fun T T' F hT hT' hJ hJ' c x x' hx hx' hmap => ?_⟩
  · obtain ⟨hR, c1, c2⟩ := wach_frobenius_divisibility_ringA hA h5 h9 hcomp T hT h M hM (fun τ _ _ => hJ τ)
    refine ⟨c1, fun w hw => c2 w hw, ?_, ?_⟩
    · intro c x ⟨_, _, hz⟩ hy
      obtain ⟨m, ⟨hm, hφm⟩, -⟩ := c2 _ hy
      have hc := coc_of x
      have hzeq : (x : W.DD T × W.DD T).2 = W.γD T W.gamK m - m := by
        refine inPM_inj hR c1 c2 hz (inPM_sub (inPM_γK hR hg hm) hm) ?_
        rw [← hc, map_sub, W.φγ_comm, ← hφm, map_sub]
        abel
      exact (((h2a T hT).2 hA.2.1 hA.2.2).2 x).2 ⟨m, inPM_Δ hR hm, Prod.ext hφm.symm hzeq⟩
    · intro c x₁ x₂ x₃ h₁ h₂ h₃ he
      have e : x₃ = x₁ + x₂ := by
        have hd : InPM T M ((x₃ : W.DD T × W.DD T).2 - (x₁ : W.DD T × W.DD T).2 - (x₂ : W.DD T × W.DD T).2) :=
          inPM_sub (inPM_sub h₃.2.2 h₁.2.2) h₂.2.2
        have h0 := inPM_inj hR c1 c2 hd (inPM_zero T M) (by
          rw [map_sub, map_sub, map_zero, sub_zero]
          have e3 := coc_of x₃
          have e1 := coc_of x₁
          have e2 := coc_of x₂
          rw [he, map_add] at e3
          have e4 : W.φD T (x₃ : W.DD T × W.DD T).2 - (x₃ : W.DD T × W.DD T).2 =
              (W.φD T (x₁ : W.DD T × W.DD T).2 - (x₁ : W.DD T × W.DD T).2) +
                (W.φD T (x₂ : W.DD T × W.DD T).2 - (x₂ : W.DD T × W.DD T).2) := by
            rw [← e3, ← e1, ← e2]; abel
          calc _ = (W.φD T (x₃ : W.DD T × W.DD T).2 - (x₃ : W.DD T × W.DD T).2) -
                ((W.φD T (x₁ : W.DD T × W.DD T).2 - (x₁ : W.DD T × W.DD T).2) +
                  (W.φD T (x₂ : W.DD T × W.DD T).2 - (x₂ : W.DD T × W.DD T).2)) := by abel
            _ = 0 := by rw [e4, sub_self])
        apply Subtype.ext
        refine Prod.ext he ?_
        change (x₃ : W.DD T × W.DD T).2 = (x₁ : W.DD T × W.DD T).2 + (x₂ : W.DD T × W.DD T).2
        rw [sub_sub, sub_eq_zero] at h0
        exact h0
      rw [e]
      exact (W.clK T).map_add x₁ x₂
  · obtain ⟨hR, c1, c2⟩ := wach_frobenius_divisibility_ringA hA h5 h9 hcomp T' hT' h M hM (fun τ _ _ => hJ' τ)
    have hz' : (x' : W.DD T' × W.DD T').2 = W.map F (x : W.DD T × W.DD T).2 := by
      refine inPM_inj hR c1 c2 hx'.2.2 (inPM_map F hT hT' hx.2.2) ?_
      rw [← coc_of x', hmap, ← W.map_φ, ← map_sub, ← coc_of x, map_sub, W.map_γ]
    exact (hnat F x x' (Prod.ext hmap hz')).symm
end Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
