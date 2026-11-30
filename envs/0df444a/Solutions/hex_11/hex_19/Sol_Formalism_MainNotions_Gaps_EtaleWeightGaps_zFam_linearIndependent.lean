-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.zFam_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:29:02.799458+00:00
-- url     : https://prove2.me/submissions/0e87f5c9-b37f-4df5-ae37-21cc7f5e0c4f

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_c9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WedgeDetNz
import Definitions.hex_57.hex_0e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyZeroChoice
import Theorems.hex_76.hex_df.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jF_injective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_84.hex_ab.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_zSum
import Theorems.hex_ee.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_ext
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N ρ : ℕ} {wL w0 : WeightFamilies.Wt D j}
    (w : Fin N → B.Cusp j wL) (ka : WeightFamilies.Wt D j) (al : Fin ρ → Fin (WeightFamilies.dimY D j) → ℕ) (th : Fin ρ → B.Cusp j w0)
    (zc : Fin ρ → (Idx D j N →₀ ℕ) →₀ B.Cusp j ka)
    (hzc : ∀ k β, X.inc ka (zc k β) = (SizeBoundsAlt.zPoly X w (al k) (th k)).coeff β)
    (hdet : ∃ φ : Fin ρ → B.Cusp j ka →ₗ[B.KO] B.KO, SizeBoundsAlt.detPoly φ zc ≠ 0) :
    LinearIndependent (Kp X la N) fun k => secPow X la w (al k) * emb X la N (X.inc w0 (th k)) := by
  classical
  obtain ⟨φ, hφ⟩ := hdet
  choose φ1 hφ1 using fun i => exists_ext X la N ka (φ i)
  let z1 : Fin ρ → ↥(Vw X la N ka) := fun k =>
    ∑ β ∈ (zc k).support, jF X la N (MvPolynomial.monomial β 1) • uV X la N ka (zc k β)
  have hent : ∀ i k, φ1 i (z1 k) = jF X la N (SizeBoundsAlt.polyOf (φ i) (zc k)) := by
    intro i k
    unfold SizeBoundsAlt.polyOf
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_smul, smul_eq_mul, hφ1, ← map_mul, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
  have hd : (Matrix.of fun i k => φ1 i (z1 k)).det = jF X la N (SizeBoundsAlt.detPoly φ zc) := by
    unfold SizeBoundsAlt.detPoly
    rw [RingHom.map_det]
    congr 1
    funext i k
    simp [hent]
  have hd0 : (Matrix.of fun i k => φ1 i (z1 k)).det ≠ 0 := by
    rw [hd]; exact (map_ne_zero_iff _ (jF_injective X la N)).mpr hφ
  have hli : LinearIndependent (Kp X la N) z1 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmv : (Matrix.of fun i k => φ1 i (z1 k)).mulVec g = 0 := by
      funext i
      have := congrArg (φ1 i) hg
      rw [map_sum, map_zero] at this
      simp only [map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact fun k => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd0 hmv) k
  have h2 := hli.map' (Vw X la N ka).subtype (Submodule.ker_subtype _)
  have h3 : (⇑(Vw X la N ka).subtype ∘ z1) = fun k => secPow X la w (al k) * emb X la N (X.inc w0 (th k)) := by
    funext k
    exact coe_zSum X la w ka (al k) (th k) (zc k) (hzc k)
  rwa [h3] at h2
end Formalism.MainNotions.Gaps.EtaleWeightGaps
