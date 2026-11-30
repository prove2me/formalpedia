-- Prove2me | Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:05:15.921139+00:00
-- url     : https://prove2.me/theorems/0c193a0b-23be-4e2e-9489-59e5dd1d38b6
-- title:
--   Norm Coeff Subst Le
-- statement:
--   Definitions and structural lemmas for Norm Coeff Subst Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormCoeffSubstLe.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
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
namespace GlobalTheory.HWL.ExpSub
open PowerSeries Filter Topology
section General
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def Ex (u a e : K⟦X⟧) : Prop :=
  ∀ k : ℕ, Tendsto (fun m : ℕ => coeff k (Polynomial.aeval u (trunc m a))) atTop (𝓝 (coeff k e))
theorem pow_bound (u : K⟦X⟧) (k : ℕ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (h : ∀ j ≤ k, ‖coeff j u‖ * ρ ^ j ≤ r) (n : ℕ) : ∀ j ≤ k, ‖coeff j (u ^ n)‖ * ρ ^ j ≤ r ^ n := by
  induction n with
  | zero =>
    intro j _
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with hj
    · simp [hj]
    · simp
  | succ n ih =>
    intro j hj
    rw [pow_succ, coeff_mul, ← le_div_iff₀ (pow_pos hρ j)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [le_div_iff₀ (pow_pos hρ j), norm_mul, ← hp', pow_add, mul_mul_mul_comm, pow_succ]
    exact mul_le_mul (ih _ (by omega)) (h _ (by omega)) (by positivity) (by positivity)
theorem exists_bound (u : K⟦X⟧) (hu : ‖constantCoeff u‖ < 1) (k : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 < C ∧ ∀ (p : Polynomial K) (B : ℝ), 0 ≤ B →
      (∀ m, ‖p.coeff m‖ * r ^ m ≤ B) → ‖coeff k (Polynomial.aeval u p)‖ ≤ C * B := by
  obtain ⟨r, hr0, hr1⟩ := exists_between hu
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr0
  have hev : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range (k + 1), ‖coeff j u‖ * ρ ^ j < r := by
    rw [eventually_all_finset]
    intro j _
    refine nhdsWithin_le_nhds ?_
    refine ContinuousAt.eventually_lt (f := fun ρ : ℝ => ‖coeff j u‖ * ρ ^ j) (g := fun _ => r)
      (by fun_prop) (by fun_prop) ?_
    rcases j with _ | j
    · simpa using hr0
    · simpa using hr
  obtain ⟨ρ, hρ, hρ0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hρ0 : 0 < ρ := hρ0
  have hb := pow_bound u k hρ0 hr.le (fun j hj => (hρ j (Finset.mem_range.2 (by omega))).le)
  refine ⟨r, (ρ ^ k)⁻¹, hr, hr1, by positivity, fun p B hB hp => ?_⟩
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => ?_
  rw [coeff_smul, smul_eq_mul, norm_mul, le_inv_mul_iff₀ (pow_pos hρ0 k)]
  calc ρ ^ k * (‖p.coeff n‖ * ‖coeff k (u ^ n)‖) = ‖p.coeff n‖ * (‖coeff k (u ^ n)‖ * ρ ^ k) := by ring
    _ ≤ ‖p.coeff n‖ * r ^ n := mul_le_mul_of_nonneg_left (hb n k le_rfl) (norm_nonneg _)
    _ ≤ B := hp n
theorem coeff_mul_le {f g : K⟦X⟧} (hf : ∀ m, ‖coeff m f‖ ≤ 1) (hg : ∀ m, ‖coeff m g‖ ≤ 1) (m : ℕ) :
    ‖coeff m (f * g)‖ ≤ 1 := by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)
theorem coeff_pow_le {f : K⟦X⟧} (hf : ∀ m, ‖coeff m f‖ ≤ 1) (n m : ℕ) : ‖coeff m (f ^ n)‖ ≤ 1 := by
  simpa using pow_bound f m one_pos zero_le_one (fun j _ => by simpa using hf j) n m le_rfl
theorem Ex.mul {u f g e e' : K⟦X⟧} (hu : ‖constantCoeff u‖ < 1) (hf : ∀ m, ‖coeff m f‖ ≤ 1)
    (hg : ∀ m, ‖coeff m g‖ ≤ 1) (he : Ex u f e) (he' : Ex u g e') : Ex u (f * g) (e * e') := by
  intro k
  obtain ⟨r, C, hr0, hr1, hC, hb⟩ := exists_bound u hu k
  have h1 : Tendsto (fun m : ℕ => coeff k (Polynomial.aeval u (trunc m f * trunc m g))) atTop
      (𝓝 (coeff k (e * e'))) := by
    simp only [map_mul, coeff_mul]
    exact tendsto_finset_sum _ fun p _ => (he _).mul (he' _)
  have h2 : Tendsto (fun m : ℕ => coeff k (Polynomial.aeval u (trunc m (f * g) - trunc m f * trunc m g)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m => C * r ^ m) (fun M => hb _ _ (by positivity) fun m => ?_) ?_
    · by_cases hm : m < M
      · have : (trunc M (f * g) - trunc M f * trunc M g).coeff m = 0 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_mul, coeff_trunc, if_pos hm, coeff_mul, sub_eq_zero]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          rw [coeff_trunc, coeff_trunc, if_pos (by omega), if_pos (by omega)]
        rw [this]; simp [pow_nonneg hr0.le]
      · have : ‖(trunc M (f * g) - trunc M f * trunc M g).coeff m‖ ≤ 1 := by
          rw [Polynomial.coeff_sub, coeff_trunc, if_neg hm, zero_sub, norm_neg, ← Polynomial.coeff_coe,
            Polynomial.coe_mul]
          refine coeff_mul_le (fun j => ?_) (fun j => ?_) m <;>
          · rw [Polynomial.coeff_coe, coeff_trunc]
            split_ifs
            · first | exact hf j | exact hg j
            · simp
        calc _ ≤ 1 * r ^ m := mul_le_mul_of_nonneg_right this (by positivity)
          _ ≤ r ^ M := by rw [one_mul]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr fun m => ?_
  rw [← map_add, ← map_add, add_sub_cancel]
theorem Ex.aeval {u f e : K⟦X⟧} (hu : ‖constantCoeff u‖ < 1) (hf : ∀ m, ‖coeff m f‖ ≤ 1)
    (he : Ex u f e) (p : Polynomial K) : Ex u (Polynomial.aeval f p) (Polynomial.aeval e p) := by
  have hpow : ∀ n : ℕ, Ex u (f ^ n) (e ^ n) := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [← tendsto_add_atTop_iff_nat 1]
      simp
    | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hu (coeff_pow_le hf n) hf he
  intro k
  simp only [Polynomial.aeval_eq_sum_range (p := p), map_sum, map_smul]
  exact tendsto_finset_sum _ fun n _ => (hpow n k).const_smul _
theorem Ex.of_approx {u f e : K⟦X⟧} (hu : ‖constantCoeff u‖ < 1) (F E : ℕ → K⟦X⟧)
    (h : ∀ N, Ex u (F N) (E N)) (hE : ∀ k, Tendsto (fun N => coeff k (E N)) atTop (𝓝 (coeff k e)))
    (hF : ∀ r : ℝ, 0 < r → r < 1 → ∀ ε > 0, ∀ᶠ N in atTop, ∀ m, ‖coeff m (f - F N)‖ * r ^ m ≤ ε) :
    Ex u f e := by
  intro k
  obtain ⟨r, C, hr0, hr1, hC, hb⟩ := exists_bound u hu k
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨N, hN1, hN2⟩ := ((hF r hr0 hr1 (ε / 3 / C) (by positivity)).and
    (Metric.tendsto_nhds.1 (hE k) _ hε3)).exists
  filter_upwards [Metric.tendsto_nhds.1 (h N k) _ hε3] with M hM
  have h3 := hb (trunc M (f - F N)) (ε / 3 / C) (by positivity) fun m => by
    rw [coeff_trunc]
    split_ifs
    · exact hN1 m
    · simp; positivity
  rw [map_sub, map_sub, map_sub, ← dist_eq_norm, mul_div_cancel₀ _ hC.ne'] at h3
  have := dist_triangle4 (coeff k (Polynomial.aeval u (trunc M f)))
    (coeff k (Polynomial.aeval u (trunc M (F N)))) (coeff k (E N)) (coeff k e)
  linarith
theorem norm_coeff_subst_le {Y : K⟦X⟧} (h0 : constantCoeff Y = 0) (hY : ∀ m, ‖coeff m Y‖ ≤ 1)
    (a : K⟦X⟧) (m : ℕ) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ n ≤ m, ‖coeff n a‖ ≤ B) :
    ‖coeff m (subst Y a)‖ ≤ B := by
  have hs : HasSubst Y := HasSubst.of_constantCoeff_zero' h0
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun n hn => ?_
    rw [smul_eq_mul, norm_mul]
    calc _ ≤ B * 1 := mul_le_mul (ha n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))) (coeff_pow_le hY n m)
          (norm_nonneg _) hB
      _ = B := mul_one B
  · intro n hn
    by_contra hlt
    apply hn
    have hlt' : m < n := by simpa using hlt
    have : X ^ n ∣ Y ^ n := pow_dvd_pow_of_dvd (X_dvd_iff.2 h0) n
    simp [X_pow_dvd_iff.1 this m hlt']
theorem weighted_subst_le {Y : K⟦X⟧} (h0 : constantCoeff Y = 0) (hY : ∀ m, ‖coeff m Y‖ ≤ 1)
    (a : K⟦X⟧) {r B : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha : ∀ n, ‖coeff n a‖ * r ^ n ≤ B) (m : ℕ) :
    ‖coeff m (subst Y a)‖ * r ^ m ≤ B := by
  have hB : 0 ≤ B := le_trans (by positivity) (ha 0)
  rw [← le_div_iff₀ (pow_pos hr0 m)]
  refine norm_coeff_subst_le h0 hY a m (by positivity) fun n hn => ?_
  rw [le_div_iff₀ (pow_pos hr0 m)]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hn) (norm_nonneg _)) (ha n)
theorem Ex.subst {u v Y a e : K⟦X⟧} (hu : ‖constantCoeff u‖ < 1) (h0 : constantCoeff Y = 0)
    (hY : ∀ m, ‖coeff m Y‖ ≤ 1) (hv : Ex u Y v)
    (ha : ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun k : ℕ => ‖coeff k a‖ * r ^ k) atTop (𝓝 0))
    (he : Ex v a e) : Ex u (PowerSeries.subst Y a) e := by
  have hs : HasSubst Y := HasSubst.of_constantCoeff_zero' h0
  refine Ex.of_approx hu _ _ (fun N => Ex.aeval hu hY hv (trunc N a)) he fun r hr0 hr1 ε hε => ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((ha r hr0 hr1).eventually (ge_mem_nhds hε))
  filter_upwards [eventually_ge_atTop N₀] with N hN m
  rw [← subst_coe hs, ← subst_sub hs]
  refine weighted_subst_le h0 hY _ hr0 hr1 (fun n => ?_) m
  rw [map_sub, Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hn
  · simpa using hε.le
  · rw [sub_zero]; exact hN₀ n (by omega)
theorem Ex.rescale {v a e : K⟦X⟧} (c : K) (he : Ex v a e) :
    Ex (PowerSeries.rescale c v) a (PowerSeries.rescale c e) := by
  intro k
  have : ∀ p : Polynomial K, Polynomial.aeval (PowerSeries.rescale c v) p =
      PowerSeries.rescale c (Polynomial.aeval v p) := fun p => by
    simp only [Polynomial.aeval_eq_sum_range (p := p), map_sum, ← map_pow]
    refine Finset.sum_congr rfl fun n _ => ?_
    ext j
    simp only [coeff_rescale, coeff_smul, smul_eq_mul, mul_left_comm]
  simp only [this, coeff_rescale]
  exact (he k).const_mul _
end General
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
end GlobalTheory.HWL.ExpSub


