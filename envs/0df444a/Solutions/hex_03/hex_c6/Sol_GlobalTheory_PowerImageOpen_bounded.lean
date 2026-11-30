-- Prove2me | solution 1 for GlobalTheory.PowerImageOpen.bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:46:13.848999+00:00
-- url     : https://prove2.me/submissions/37a6aff1-a477-4d30-a3bf-1e64ac5d9709

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_PowerImageOpen_pow_mul_eq_smul
import Theorems.hex_00.hex_cc.Thm_GlobalTheory_PowerImageOpen_mem_powImage_iff
import Theorems.hex_de.hex_5b.Thm_GlobalTheory_PowerImageOpen_isClosed_powImage
import Theorems.hex_3e.hex_0c.Thm_GlobalTheory_PowerImageOpen_norm_l_lt_one
import Theorems.hex_ca.hex_b8.Thm_GlobalTheory_PowerImageOpen_not_isUnit_l
import Theorems.hex_fe.hex_09.Thm_GlobalTheory_PowerImageOpen_eq_zero_of_forall_mem
import Theorems.hex_b4.hex_ba.Thm_GlobalTheory_PowerImageOpen_isCompact_ball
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
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.PowerImageOpen
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] [IsModuleTopology ℚ_[l] LL]
    [IsTopologicalRing LL] (hinj : Function.Injective (algebraMap O LL))
    (ho : IsOpen (Set.range (algebraMap O LL)))
    {d : ℕ} (e : LL ≃ₗ[ℚ_[l]] (Fin d → ℚ_[l])) (he : Continuous e) (he' : Continuous e.symm) :
    ∃ n : ℕ, ∀ x ∈ Set.range (algebraMap O LL), ‖(l : ℚ_[l])‖ ^ n * ‖e x‖ ≤ 1 := by
  set c : ℝ := ‖(l : ℚ_[l])‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hc1 : c < 1 := norm_l_lt_one
  set K : Set LL := {y | ‖e y‖ ≤ 1} ∩ {y | c ≤ ‖e y‖} with hKdef
  have hK : IsCompact K :=
    (isCompact_ball e he' 1).inter_right (isClosed_le continuous_const (continuous_norm.comp he))
  have hl : ¬ IsUnit (l : O) := not_isUnit_l hinj ho
  have hempty : K ∩ ⋂ j, powImage l LL O j = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyK hy
    obtain ⟨_, ⟨o, rfl⟩, hoy⟩ := hy 0
    have hyo : y = algebraMap O LL o := by simpa using hoy.symm
    subst hyo
    have ho0 : o = 0 := eq_zero_of_forall_mem hl o fun j => (mem_powImage_iff hinj j o).1 (hy j)
    have hge : c ≤ ‖e (algebraMap O LL o)‖ := hyK.2
    rw [ho0, map_zero, map_zero, norm_zero] at hge
    exact absurd hge (not_le.2 hc0)
  have hanti : Antitone fun j : ℕ => powImage l LL O j := by
    intro i j hij y hy
    obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hy
    refine ⟨algebraMap O LL ((l : O) ^ (j - i) * p), ⟨_, rfl⟩, ?_⟩
    show (l : LL) ^ i * algebraMap O LL ((l : O) ^ (j - i) * p) = (l : LL) ^ j * algebraMap O LL p
    rw [map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
  obtain ⟨J, hJ⟩ := hK.elim_directed_family_closed (fun j => powImage l LL O j)
    (fun j => isClosed_powImage ho j) hempty hanti.directed_ge
  refine ⟨J, ?_⟩
  rintro x ⟨p, rfl⟩
  by_cases hx1 : ‖e (algebraMap O LL p)‖ ≤ 1
  · calc c ^ J * ‖e (algebraMap O LL p)‖ ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hc0.le hc1.le) hx1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [not_le] at hx1
    set N := ‖e (algebraMap O LL p)‖ with hN
    have hex : ∃ j : ℕ, c ^ j * N ≤ 1 := by
      have ht : Tendsto (fun j : ℕ => c ^ j * N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const N
      exact (ht.eventually (ge_mem_nhds zero_lt_one)).exists
    classical
    set j := Nat.find hex with hjdef
    have hj : c ^ j * N ≤ 1 := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, pow_zero, one_mul] at hj
      linarith
    have hjm : ¬ c ^ (j - 1) * N ≤ 1 := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos)
    by_contra hcon
    rw [not_le] at hcon
    have hJj : J ≤ j := by
      by_contra hlt
      rw [not_le] at hlt
      have h3 : c ^ J ≤ c ^ j := pow_le_pow_of_le_one hc0.le hc1.le hlt.le
      have h4 : c ^ J * N ≤ c ^ j * N := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      linarith
    have hnorm : ‖e ((l : LL) ^ j * algebraMap O LL p)‖ = c ^ j * N := by
      rw [pow_mul_eq_smul, map_smul, norm_smul, norm_pow]
    have hyK : (l : LL) ^ j * algebraMap O LL p ∈ K := by
      refine ⟨?_, ?_⟩
      · show ‖e _‖ ≤ 1
        rw [hnorm]
        exact hj
      · show c ≤ ‖e _‖
        rw [hnorm]
        have h1 : 1 < c ^ (j - 1) * N := not_le.1 hjm
        have h2 : c ^ j * N = c * (c ^ (j - 1) * N) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
        rw [h2]
        nlinarith
    have hyJ : (l : LL) ^ j * algebraMap O LL p ∈ powImage l LL O J :=
      hanti hJj (show _ ∈ powImage l LL O j from ⟨_, ⟨p, rfl⟩, rfl⟩)
    have hmem : (l : LL) ^ j * algebraMap O LL p ∈ K ∩ powImage l LL O J := ⟨hyK, hyJ⟩
    rw [hJ] at hmem
    exact hmem
end GlobalTheory.PowerImageOpen
