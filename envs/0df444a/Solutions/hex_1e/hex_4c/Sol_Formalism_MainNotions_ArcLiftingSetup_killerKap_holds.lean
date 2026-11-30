-- Prove2me | solution 1 for Formalism.MainNotions.ArcLiftingSetup.killerKap_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:46.91335+00:00
-- url     : https://prove2.me/submissions/37e6b1b4-d5bb-4312-943c-412e456b04e0

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_0a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_kappa_window_bound
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_58.hex_33.Thm_Formalism_WindowSums_arc_KillerVal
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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


section
noncomputable section
open Classical
namespace Formalism.MainNotions.ArcLiftingSetup
section R2
open PowerSeries
end R2
section Kap
private lemma chi_exists (l : ℕ) [Fact l.Prime] :
    ∃ χ : ℤ_[l]ˣ, PadicInt.valuation ((χ : ℤ_[l]) - 1) = 1 := by
  have hp : 1 < l := (Fact.out : l.Prime).one_lt
  have hlt : ((l : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  have h1 : ‖(1 + (l : ℤ_[l]))‖ = 1 := by
    rw [PadicInt.norm_add_eq_max_of_ne, norm_one, PadicInt.norm_p]
    · exact max_eq_left hlt.le
    · rw [norm_one, PadicInt.norm_p]
      exact hlt.ne'
  refine ⟨(PadicInt.isUnit_iff.mpr h1).unit, ?_⟩
  rw [IsUnit.unit_spec, add_sub_cancel_left, PadicInt.valuation_p]
private lemma kappa_bound_logb (l : ℕ) [Fact l.Prime] (hl2 : l ≠ 2) (G S h ell ro : ℕ) (a : Fin ro → ℤ)
    (JS : Finset ℤ)
    (hJS : JS ⊆ Finset.Icc (-(2 * G : ℤ)) G ∪
      Finset.univ.biUnion fun k => Finset.Ico (a k) (a k + S))
    (hD : ∀ i ∈ JS, |i| ≤ ((2 * h : ℕ) : ℤ)) :
    ((ell + ∑ i ∈ JS.erase 0, (ell + 1 + padicValInt l i) : ℕ) : ℝ) ≤
      (ell : ℝ) + ((3 * G + 1 + ro * S : ℕ) : ℝ) * (1 + ell) +
        (((3 * G + 1 : ℕ) : ℝ) / ((l : ℝ) - 1) + Real.logb l ((2 * h : ℕ) : ℝ) +
          ro * ((S : ℝ) / ((l : ℝ) - 1) + Real.logb l ((2 * h : ℕ) : ℝ))) := by
  obtain ⟨χ, hχ⟩ := chi_exists l
  have hv := (Formalism.WindowSums.arc_KillerVal l hl2 χ hχ ell JS).2
  have hv' : PadicInt.valuation ((Formalism.WindowSums.PP l χ ell JS).eval 1) =
      ell + ∑ i ∈ JS.erase 0, (ell + 1 + padicValInt l i) := by
    rw [hv, add_comm]
    simp_rw [add_comm 1 ell]

  have hsub : JS ⊆ Finset.univ.biUnion fun k : Fin (ro + 1) =>
      Finset.Ico ((Fin.cons (-(2 * G : ℤ)) a : Fin (ro + 1) → ℤ) k)
        ((Fin.cons (-(2 * G : ℤ)) a : Fin (ro + 1) → ℤ) k +
          ((Fin.cons (3 * G + 1) (fun _ => S) : Fin (ro + 1) → ℕ) k : ℤ)) := by
    intro i hi
    rcases Finset.mem_union.mp (hJS hi) with h1 | h2
    · rw [Finset.mem_Icc] at h1
      refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
      simp only [Fin.cons_zero, Finset.mem_Ico]
      push_cast
      omega
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h2
      refine Finset.mem_biUnion.mpr ⟨k.succ, Finset.mem_univ _, ?_⟩
      simpa only [Fin.cons_succ] using hk
  have hw := Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.kappa_window_bound l hl2 χ hχ ell (ro + 1) (2 * h)
    (Fin.cons (-(2 * G : ℤ)) a) (Fin.cons (3 * G + 1) fun _ => S) JS hsub (by exact_mod_cast hD)
  rw [← hv']
  refine hw.2.trans (le_of_eq ?_)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, nsmul_eq_mul]
  try push_cast
  try ring
end Kap
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section KillerBridge
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
end KillerBridge
end Formalism.MainNotions.ArcLiftingSetup
end
end

set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.ArcLiftingSetup
theorem _root_.solution : KillerKap 8 := by
  intro l hl h5 G S h ell ro a hGh h1 ha JS
  have : Fact l.Prime := ⟨hl⟩
  have hl2 : l ≠ 2 := by omega
  have hD : ∀ i ∈ JS, |i| ≤ ((2 * h : ℕ) : ℤ) := by
    intro i hi
    rw [abs_le]
    push_cast
    rcases Finset.mem_union.mp hi with h2 | h2
    · rw [Finset.mem_Icc] at h2
      omega
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h2
      rw [Finset.mem_Ico] at hk
      have := ha k
      omega
  have hlR : (5 : ℝ) ≤ l := by exact_mod_cast h5
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hLh : 0 ≤ Real.logb l h := Real.logb_nonneg (by linarith) hhR
  have hlog : Real.logb l ((2 * h : ℕ) : ℝ) ≤ 1 + Real.logb l h := by
    push_cast
    rw [Real.logb_mul (by norm_num) (by linarith)]
    have : Real.logb l 2 ≤ Real.logb l l :=
      Real.logb_le_logb_of_le (by linarith) (by norm_num) (by linarith)
    rw [Real.logb_self_eq_one (by linarith)] at this
    linarith
  have hdiv : ∀ x : ℝ, 0 ≤ x → x / ((l : ℝ) - 1) ≤ x := fun x hx =>
    div_le_self hx (by linarith)
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ ro := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ ell := Nat.cast_nonneg _
  have hrS : (0 : ℝ) ≤ (ro : ℝ) * S := mul_nonneg hr0 hS0
  rcases Nat.eq_zero_or_pos S with hS | hS
  ·
    have hJS : JS ⊆ Finset.Icc (-(2 * G : ℤ)) G ∪
        Finset.univ.biUnion fun k : Fin 0 => Finset.Ico ((Fin.elim0 k : ℤ)) ((Fin.elim0 k : ℤ) + S) := by
      intro i hi
      rcases Finset.mem_union.mp hi with h2 | h2
      · exact Finset.mem_union_left _ h2
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h2
        rw [Finset.mem_Ico, hS] at hk
        push_cast at hk
        omega
    have hb := kappa_bound_logb l hl2 G S h ell 0 (fun k => Fin.elim0 k) JS hJS hD
    refine hb.trans ?_
    have hd1 := hdiv ((3 * G + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    subst hS
    push_cast at hd1 hlog ⊢
    nlinarith [mul_nonneg hG0 hL0, mul_nonneg hr0 hLh]
  · have hb := kappa_bound_logb l hl2 G S h ell ro a JS (le_refl _) hD
    refine hb.trans ?_
    have hd1 := hdiv ((3 * G + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    have hd2 := hdiv (S : ℝ) hS0
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hrle : (ro : ℝ) ≤ ro * S := by nlinarith
    have h3 : (ro : ℝ) * ((S : ℝ) / ((l : ℝ) - 1) + Real.logb l ((2 * h : ℕ) : ℝ)) ≤
        ro * (S + (1 + Real.logb l h)) := mul_le_mul_of_nonneg_left (by linarith) hr0
    push_cast at hd1 h3 hlog ⊢
    nlinarith [mul_nonneg hG0 hL0, mul_nonneg hrS hL0, mul_nonneg hr0 hLh]
end Formalism.MainNotions.ArcLiftingSetup
