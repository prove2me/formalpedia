-- Prove2me | solution 1 for BOLDSelect.Balance.bold_choice_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:29:02.443738+00:00
-- url     : https://prove2.me/submissions/cdc9f64a-6eb9-4484-abe9-8dc6d464a9bc

import Theorems.hex_bb.hex_ff.Thm_BOLDSelect_Balance_balanceSum_bernoulli
import Theorems.hex_6a.hex_67.Thm_BOLDSelect_Balance_gammaRate_bernoulli

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma bq_part (v t : ℝ) (hv : 0 < v) (ht : 0 < t) : v * Real.log (t / v) ≤ t - v := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have h2 : v * Real.log (t / v) ≤ v * (t / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bq_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bq_flip (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) : Real.log (a / b) = - Real.log (b / a) := by
  rw [← Real.log_inv, inv_div]

lemma bq_K_nonneg (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) :
    0 ≤ v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bq_part v t hv.1 ht.1
  have h2 := bq_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bq_flip _ _ ht.1 hv.1] at h1
  rw [bq_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bq_K_pos (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) (hne : v ≠ t) :
    0 < v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bq_part_lt v t hv.1 ht.1 hne
  have h2 := bq_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bq_flip _ _ ht.1 hv.1] at h1
  rw [bq_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bq_logit (L U : ℝ) (hU : U = (1 + Real.exp (-L))⁻¹) :
    (0 < U ∧ U < 1) ∧ Real.log (U / (1 - U)) = L := by
  have he : 0 < Real.exp (-L) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (-L) := by linarith
  have hU0 : 0 < U := by rw [hU]; exact inv_pos.2 hd
  have hU1 : U < 1 := by rw [hU]; exact inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨⟨hU0, hU1⟩, ?_⟩
  have h1 : U / (1 - U) = Real.exp L := by
    have hm : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    rw [hU, div_eq_iff (by rw [← hU]; linarith)]
    field_simp
    linear_combination -hm
  rw [h1, Real.log_exp]

lemma bq_mono (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : Real.log (a / (1 - a)) < Real.log (b / (1 - b))) : a < b := by
  by_contra hc
  push_neg at hc
  have : b / (1 - b) ≤ a / (1 - a) := by
    rw [div_le_div_iff₀ (by linarith [hb.2]) (by linarith [ha.2])]; nlinarith
  have := Real.log_le_log (div_pos hb.1 (by linarith [hb.2])) this
  linarith

lemma bq_between (A B p1 p2 U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < p1 ∧ p1 < 1)
    (h2 : 0 < p2 ∧ p2 < 1) (hlt : p2 < p1)
    (hU : U = (1 + Real.exp (-((A * Real.log (p1 / (1 - p1)) + B * Real.log (p2 / (1 - p2))) /
      (A + B))))⁻¹) :
    (0 < U ∧ U < 1) ∧ p2 < U ∧ U < p1 := by
  obtain ⟨hU01, hlog⟩ := bq_logit _ U hU
  refine ⟨hU01, ?_, ?_⟩
  · have hl : Real.log (p2 / (1 - p2)) < Real.log (p1 / (1 - p1)) := by
      apply Real.log_lt_log (div_pos h2.1 (by linarith [h2.2]))
      rw [div_lt_div_iff₀ (by linarith [h2.2]) (by linarith [h1.2])]; nlinarith
    apply bq_mono _ _ h2 hU01
    rw [hlog, lt_div_iff₀ (by linarith)]; nlinarith
  · have hl : Real.log (p2 / (1 - p2)) < Real.log (p1 / (1 - p1)) := by
      apply Real.log_lt_log (div_pos h2.1 (by linarith [h2.2]))
      rw [div_lt_div_iff₀ (by linarith [h2.2]) (by linarith [h1.2])]; nlinarith
    apply bq_mono _ _ hU01 h1
    rw [hlog, div_lt_iff₀ (by linarith)]; nlinarith

lemma bc3_between (A B p1 p2 U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < p1 ∧ p1 < 1)
    (h2 : 0 < p2 ∧ p2 < 1) (hlt : p2 < p1)
    (hU : U = 1 / (1 + Real.exp (-((A * (Real.log p1 - Real.log (1 - p1)) +
      B * (Real.log p2 - Real.log (1 - p2))) / (A + B))))) :
    (0 < U ∧ U < 1) ∧ p2 < U ∧ U < p1 := by
  have e1 : Real.log (p1 / (1 - p1)) = Real.log p1 - Real.log (1 - p1) :=
    Real.log_div h1.1.ne' (by linarith [h1.2])
  have e2 : Real.log (p2 / (1 - p2)) = Real.log p2 - Real.log (1 - p2) :=
    Real.log_div h2.1.ne' (by linarith [h2.2])
  exact bq_between A B p1 p2 U hA hB h1 h2 hlt (by rw [hU, one_div, e1, e2])

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (hθ : ∀ x, 0 < θ x ∧ θ x < 1)
    (b : Fin M) (hb : argmaxSet θ = {b}) (c : Fin M) :
    let U : Fin M → ℝ := fun x => 1 / (1 + Real.exp (-(((N b : ℝ) *
      (Real.log (θ b) - Real.log (1 - θ b)) + (N x : ℝ) * (Real.log (θ x) - Real.log (1 - θ x))) /
      ((N b : ℝ) + (N x : ℝ)))))
    BOLDChoice Fam N θ c ↔
      ((1 < ∑ x ∈ univ.erase b,
          (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) /
          (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x)))) → c = b) ∧
      (¬ (1 < ∑ x ∈ univ.erase b,
          (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) /
          (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x)))) →
        c ≠ b ∧ ∀ x, x ≠ b →
          (N b : ℝ) * (U c * Real.log (U c / θ b) + (1 - U c) * Real.log ((1 - U c) / (1 - θ b))) +
              (N c : ℝ) * (U c * Real.log (U c / θ c) +
                (1 - U c) * Real.log ((1 - U c) / (1 - θ c))) ≤
            (N b : ℝ) * (U x * Real.log (U x / θ b) +
                (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) +
              (N x : ℝ) * (U x * Real.log (U x / θ x) +
                (1 - U x) * Real.log ((1 - U x) / (1 - θ x)))) := by
  intro U
  have hNpos : ∀ x, (0 : ℝ) < N x := fun x => by exact_mod_cast hN x
  have hU01 : ∀ x, 0 < U x ∧ U x < 1 := fun x => (bq_logit _ (U x) (by
    show 1 / _ = _; rw [one_div])).1
  have hlt : ∀ x, x ≠ b → θ x < θ b := by
    intro x hx
    have hbm : b ∈ argmaxSet θ := by rw [hb]; exact Finset.mem_singleton_self _
    unfold argmaxSet at hbm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm
    refine lt_of_le_of_ne (hbm x) fun he => hx ?_
    have hxm : x ∈ argmaxSet θ := by
      unfold argmaxSet
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro z; rw [he]; exact hbm z
    rw [hb, Finset.mem_singleton] at hxm
    exact hxm
  have hUbt : ∀ x, x ≠ b → θ x < U x ∧ U x < θ b := fun x hx =>
    (bc3_between _ _ _ _ _ (hNpos b) (hNpos x) (hθ b) (hθ x) (hlt x hx) rfl).2
  have hden : ∀ x, x ≠ b →
      0 < U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x)) :=
    fun x hx => bq_K_pos _ _ (hU01 x) (hθ x) (hUbt x hx).1.ne'
  have hnum : ∀ x,
      0 ≤ U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b)) :=
    fun x => bq_K_nonneg _ _ (hU01 x) (hθ b)
  have hsum := balanceSum_bernoulli Fam hFam N hN θ hθ b U (fun x => rfl)
  have hbal : 1 < balanceSum Fam N θ b ↔
      1 < ∑ x ∈ univ.erase b,
          (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) /
          (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x))) := by
    have hterm : ∀ x ∈ univ.erase b,
        ENNReal.ofReal (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) /
          ENNReal.ofReal (U x * Real.log (U x / θ x) +
            (1 - U x) * Real.log ((1 - U x) / (1 - θ x))) =
        ENNReal.ofReal ((U x * Real.log (U x / θ b) +
            (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) /
          (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x)))) := by
      intro x hx
      rw [ENNReal.ofReal_div_of_pos (hden x (Finset.ne_of_mem_erase hx))]
    rw [hsum, Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
      (fun x hx => div_nonneg (hnum x) (hden x (Finset.ne_of_mem_erase hx)).le),
      ENNReal.one_lt_ofReal]
  have hgam : ∀ x, gammaRate Fam N θ b x = ENNReal.ofReal
      ((N b : ℝ) * (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) +
        (N x : ℝ) * (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x)))) :=
    fun x => gammaRate_bernoulli Fam hFam N θ b x (hN b) (hN x) (hθ b) (hθ x)
  have hcmp : ∀ x y, gammaRate Fam N θ b x ≤ gammaRate Fam N θ b y ↔
      (N b : ℝ) * (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) +
          (N x : ℝ) * (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x))) ≤
        (N b : ℝ) * (U y * Real.log (U y / θ b) + (1 - U y) * Real.log ((1 - U y) / (1 - θ b))) +
          (N y : ℝ) * (U y * Real.log (U y / θ y) +
            (1 - U y) * Real.log ((1 - U y) / (1 - θ y))) := by
    intro x y
    have h1 := hnum y
    have h2 := bq_K_nonneg _ _ (hU01 y) (hθ y)
    have := hNpos b; have := hNpos y
    rw [hgam, hgam, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hcard : (argmaxSet θ).card = 1 := by rw [hb]; rfl
  constructor
  · rintro ⟨-, h2⟩
    obtain ⟨h21, h22⟩ := h2 b hb
    refine ⟨fun h => h21 (hbal.2 h), fun h => ?_⟩
    obtain ⟨hcb, hmin⟩ := h22 (fun h' => h (hbal.1 h'))
    exact ⟨hcb, fun x hx => (hcmp c x).1 (hmin x hx)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => absurd hcard h, fun b' hb' => ?_⟩
    have hbb : b' = b := by
      rw [hb] at hb'
      exact (Finset.singleton_inj.1 hb').symm
    subst hbb
    refine ⟨fun h => h1 (hbal.1 h), fun h => ?_⟩
    obtain ⟨hcb, hmin⟩ := h2 (fun h' => h (hbal.2 h'))
    exact ⟨hcb, fun x hx => (hcmp c x).2 (hmin x hx)⟩


