-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.rowAt_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:58:24.341054+00:00
-- url     : https://prove2.me/submissions/cf1e5c32-b24b-4f29-8b29-63b80bad592a

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_cb.hex_bc.Thm_Formalism_MainNotions_EmbeddingTypes_col_le_of_lift
import Theorems.hex_f7.hex_46.Thm_Formalism_MainNotions_EmbeddingTypes_lenModPow_le_of_retract
import Theorems.hex_20.hex_e4.Thm_Formalism_MainNotions_EmbeddingTypes_subquot_of_sub
import Theorems.hex_45.hex_42.Thm_Formalism_MainNotions_EmbeddingTypes_subquot_of_quot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [Algebra O LL]
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution {ι : Type} {k k2 : ℕ} (Ms : ι → G → Matrix (Fin k) (Fin k) LL)
    (M2 : G →* Matrix (Fin k2) (Fin k2) LL) (L2 : Lattice (O := O) (matRep M2))
    (hL2 : ∀ v, v ∈ L2.T ↔ ∀ j, v j ∈ Set.range (algebraMap O LL))
    (e' : ℕ) (hLift : LiftAt PD (O := O) Ms e') (rk n m r c0 : ℕ) (lenH0 : ℕ∞)
    (hH1f : lenModPow PD L2 e' ≤ (e' : ℕ∞) * (rk : ℕ∞) * lenOl PD (O := O) + lenH0)
    (hrk : rk ≤ n * m) (hH0 : lenH0 ≤ (r : ℕ∞) * (c0 : ℕ∞) * lenOl PD (O := O))
    (hfin : lenOl PD (O := O) ≠ ⊤) :
    RowAt PD (O := O) Ms (⇑M2) ((n : ℚ) * (m : ℚ) * (e' : ℚ) + (r : ℚ) * (c0 : ℚ)) := by
  intro V2 _ _ _ _ _ _ _ _ _ _ _ ρ2 T2 hc2 hmat V1 _ _ _ _ _ _ _ _ _ _ _ ρ1 T1 hc1 hsub F hF
  have hsq1 := subquot_of_sub ρ1 Ms hsub
  have hFs : Function.Surjective F.f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← T2.span, Submodule.span_le]
    intro y hy
    obtain ⟨x, _, rfl⟩ := hF y hy
    exact ⟨x, rfl⟩
  have hsq2 := subquot_of_quot ρ1 ρ2 Ms hsq1 F.f hFs F.equiv
  have hl := hLift V1 ρ1 T1 hc1 hsq1 V2 ρ2 T2 hc2 hsq2 F hF
  have h1 := col_le_of_lift PD F e' hl
  obtain ⟨e, heg, heT⟩ := hmat
  have : ContinuousSMul LL V2 := IsModuleTopology.toContinuousSMul LL V2
  let E : LatHom L2 T2 :=
    { f := (e.symm : (Fin k2 → LL) →ₗ[LL] V2)
      equiv := by
        intro g x
        apply e.injective
        rw [heg]
        simp [matRep]
      cont := IsModuleTopology.continuous_of_linearMap _
      T_le := by
        intro x hx
        rw [heT]
        simpa using (hL2 x).mp hx }
  let E' : LatHom T2 L2 :=
    { f := (e : V2 →ₗ[LL] (Fin k2 → LL))
      equiv := by
        intro g x
        change e (ρ2 g x) = _
        rw [heg]
        simp [matRep]
      cont := IsModuleTopology.continuous_of_linearMap _
      T_le := by
        intro x hx
        exact (hL2 _).mpr ((heT x).mp hx) }
  have h2 := lenModPow_le_of_retract PD E E' (fun x => by simp [E, E']) e'
  obtain ⟨kO, hkO⟩ := ENat.ne_top_iff_exists.mp hfin
  have h3 : F.col PD ≤ ((e' * rk * kO + r * c0 * kO : ℕ) : ℕ∞) := by
    refine (h1.trans h2).trans (hH1f.trans ?_)
    rw [← hkO] at hH0 ⊢
    push_cast
    exact add_le_add le_rfl hH0
  obtain ⟨mm, hmm, hle⟩ := ENat.le_natCast_iff.mp h3
  refine ⟨mm, kO, hmm, hkO.symm, ?_⟩
  have h4 : (mm : ℚ) ≤ ((e' * rk * kO + r * c0 * kO : ℕ) : ℚ) := by exact_mod_cast hle
  have h5 : (rk : ℚ) ≤ (n : ℚ) * m := by exact_mod_cast hrk
  push_cast at h4
  have h6 : (e' : ℚ) * rk * kO ≤ (e' : ℚ) * ((n : ℚ) * m) * kO := by gcongr
  nlinarith [h4, h6]
end Formalism.MainNotions.EmbeddingTypes
