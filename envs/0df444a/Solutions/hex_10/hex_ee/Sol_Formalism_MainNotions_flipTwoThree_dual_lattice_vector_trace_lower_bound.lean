-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.dual_lattice_vector_trace_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:52:05.511565+00:00
-- url     : https://prove2.me/submissions/5dcebf6e-d280-4b43-b52c-f1247de13a68

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_4b.hex_18.Thm_Formalism_MainNotions_flipTwoThree_star_mem_inverseDifferent
import Theorems.hex_48.hex_59.Thm_Formalism_MainNotions_flipTwoThree_different_mul_dual_mem_range
import Theorems.hex_b7.hex_e6.Thm_Formalism_MainNotions_flipTwoThree_one_le_norm_mul_absNorm_discr
import Theorems.hex_d2.hex_a2.Thm_Formalism_MainNotions_flipTwoThree_totally_positive_trace_ge_of_norm_bound
import Theorems.hex_3d.hex_62.Thm_Formalism_MainNotions_flipTwoThree_exists_ideal_index_dual_to_lattice
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_0c.hex_e8.Thm_Formalism_L2_Herm_mem_dual
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (S : HSpace E)
    (hpos : ∀ (τ : E →+* ℂ) (x : S.V), x ≠ 0 → ∃ c : ℝ, 0 < c ∧ τ (S.hT x x) = (c : ℂ))
    (L : Submodule (𝓞 E) S.V) (q : ℕ) (hq0 : q ≠ 0) (hLat : LatT S q L) (x : S.V) (hx : x ≠ 0)
    (hd : ∀ y ∈ L.toAddSubgroup, ∃ z : ℤ, Algebra.trace ℚ E (S.hT x y) = z) :
    (finrank ℚ E : ℝ) / (|(discr E : ℝ)| ^ 2 * q) ^ ((1 : ℝ) / (finrank ℚ E : ℝ)) ≤
      ((Algebra.trace ℚ E (S.hT x x) : ℚ) : ℝ) := by
  have hD : ∀ y ∈ L, S.hT x y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    intro y hy
    rw [FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0)]
    intro a ha
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
    obtain ⟨z, hz⟩ := hd (o • y) (L.smul_mem o hy)
    rw [Algebra.traceForm_apply]
    refine ⟨z, ?_⟩
    rw [← algebraMap_smul E o y, map_smul, smul_eq_mul, mul_comm] at hz
    rw [hz]
    simp
  have hβ0 : S.hT x x ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := hpos (Classical.arbitrary (E →+* ℂ)) x hx
    rw [h0, map_zero] at hc
    have : c = 0 := by exact_mod_cast hc.symm
    linarith
  have hI1 : ∀ a ∈ differentIdeal ℤ (𝓞 E), a • x ∈ dualSub S L := by
    intro a ha l hl
    rw [← algebraMap_smul E a x, map_smul, smul_eq_mul, ← S.herm.eq x l]
    exact different_mul_dual_mem_range a ha _ (star_mem_inverseDifferent _ (hD l hl))
  have hdisc0 : (discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero E)
  obtain ⟨J, hJ, hJL, hJn⟩ := exists_ideal_index_dual_to_lattice S L q hq0 hLat x (differentIdeal ℤ (𝓞 E))
    (by rw [absNorm_differentIdeal E (𝒪 := 𝓞 E)]; exact hdisc0) hI1
  rw [absNorm_differentIdeal E (𝒪 := 𝓞 E)] at hJn
  have hN := one_le_norm_mul_absNorm_discr (S.hT x x) hβ0 J hJ (by
    intro a ha
    have h1 := hD (a • x) (hJL a ha)
    rwa [← algebraMap_smul E a x, map_smul, smul_eq_mul] at h1)
  have hDd : (((discr E).natAbs : ℕ) : ℝ) = |(discr E : ℝ)| := by
    rw [Nat.cast_natAbs]
    push_cast
    rfl
  have hDpos : 0 < |(discr E : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero E))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  apply totally_positive_trace_ge_of_norm_bound _ (fun τ => hpos τ x hx) _ (by positivity)
  have hN' : ((1 : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ (S.hT x x)| * (Ideal.absNorm J : ℚ) * ((discr E).natAbs : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast hN
  push_cast at hN'
  rw [hDd] at hN'
  have hr1 : ((Ideal.absNorm J : ℕ) : ℝ) ≤ q * |(discr E : ℝ)| := by
    rw [← hDd]
    exact_mod_cast hJn
  have habs : 0 ≤ |((Algebra.norm ℚ (S.hT x x) : ℚ) : ℝ)| := abs_nonneg _
  calc (1 : ℝ) ≤ _ := hN'
    _ = |((Algebra.norm ℚ (S.hT x x) : ℚ) : ℝ)| * (((Ideal.absNorm J : ℕ) : ℝ) * |(discr E : ℝ)|) := by ring
    _ ≤ |((Algebra.norm ℚ (S.hT x x) : ℚ) : ℝ)| * ((q * |(discr E : ℝ)|) * |(discr E : ℝ)|) := by
      apply mul_le_mul_of_nonneg_left _ habs
      exact mul_le_mul_of_nonneg_right hr1 hDpos.le
    _ = _ := by ring
end Formalism.MainNotions.flipTwoThree
