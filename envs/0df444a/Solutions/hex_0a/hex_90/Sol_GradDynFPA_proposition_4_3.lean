-- Prove2me | solution 1 for GradDynFPA.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:50:45.733675+00:00
-- url     : https://prove2.me/submissions/46343a24-1a9c-4139-a842-f1d2d7430c5a

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS
import Theorems.hex_49.hex_48.Thm_GradDynFPA_vgrad_gS
import Theorems.hex_37.hex_f0.Thm_GradDynFPA_tangentCone_criterion
import Theorems.hex_85.hex_cd.Thm_GradDynFPA_theorem_4_1
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun

open GradDynFPA Finset

namespace T41

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Euclidean norm facts for `l2`/`dotp` via `EuclideanSpace` -/

noncomputable def E (v : α → ℝ) : EuclideanSpace ℝ α := WithLp.toLp 2 v

lemma l2_eq (v : α → ℝ) : l2 v = ‖E v‖ := by
  rw [EuclideanSpace.norm_eq, l2]; simp [E]

lemma dotp_eq (v w : α → ℝ) : dotp v w = inner ℝ (E v) (E w) := by
  simp [dotp, E, PiLp.inner_apply, mul_comm]

lemma E_add (v w : α → ℝ) : E (v + w) = E v + E w := rfl
lemma E_sub (v w : α → ℝ) : E (v - w) = E v - E w := rfl
lemma E_smul (c : ℝ) (v : α → ℝ) : E (c • v) = c • E v := rfl

lemma l2_nonneg (v : α → ℝ) : 0 ≤ l2 v := Real.sqrt_nonneg _

lemma abs_dotp_le (v w : α → ℝ) : |dotp v w| ≤ l2 v * l2 w := by
  rw [dotp_eq, l2_eq, l2_eq]; exact abs_real_inner_le_norm _ _

lemma l2_add_le (v w : α → ℝ) : l2 (v + w) ≤ l2 v + l2 w := by
  rw [l2_eq, l2_eq, l2_eq, E_add]; exact norm_add_le _ _

lemma l2_sub_le (v w : α → ℝ) : l2 (v - w) ≤ l2 v + l2 w := by
  rw [l2_eq, l2_eq, l2_eq, E_sub]; exact norm_sub_le _ _

lemma l2_smul (c : ℝ) (v : α → ℝ) : l2 (c • v) = |c| * l2 v := by
  rw [l2_eq, l2_eq, E_smul, norm_smul, Real.norm_eq_abs]

lemma l2_sub_comm (v w : α → ℝ) : l2 (v - w) = l2 (w - v) := by
  rw [l2_eq, l2_eq, E_sub, E_sub, norm_sub_rev]

lemma l2_sq (v : α → ℝ) : l2 v ^ 2 = ∑ a, v a ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)

lemma l2_le_of_sq_le (v : α → ℝ) (r : ℝ) (hr : 0 ≤ r) (h : ∑ a, v a ^ 2 ≤ r ^ 2) : l2 v ≤ r := by
  rw [l2]; exact Real.sqrt_le_iff.2 ⟨hr, h⟩

lemma le_one_of_simplex {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) (a : α) : y a ≤ 1 := by
  have := single_le_sum (f := y) (fun b _ => hy.1 b) (mem_univ a)
  rw [hy.2] at this; exact this

lemma l2_simplex_le {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) : l2 y ≤ 1 := by
  apply l2_le_of_sq_le _ _ zero_le_one
  calc ∑ a, y a ^ 2 ≤ ∑ a, y a := sum_le_sum fun a _ => by
        have h0 := hy.1 a; have h1 := le_one_of_simplex hy a; nlinarith
    _ = 1 ^ 2 := by rw [hy.2]; norm_num

/-! ### The gradient of `hS` -/

variable (S : Finset α)

noncomputable def sOut (y : α → ℝ) : ℝ := ∑ b ∈ univ \ S, y b
noncomputable def kk : ℝ := ((univ \ S).card : ℝ)
noncomputable def gh (y : α → ℝ) : α → ℝ :=
  fun a => if a ∈ S then -y a else (1 - sOut S y) / kk S

lemma split_sum (f : α → ℝ) : ∑ a, f a = ∑ a ∈ S, f a + ∑ a ∈ univ \ S, f a := by
  rw [add_comm, sum_sdiff (subset_univ S)]

lemma sum_sdiff_card (c : ℝ) : ∑ _a ∈ univ \ S, c = kk S * c := by
  simp [kk]

lemma hS_eq (y : α → ℝ) :
    hS S y = -(1 / (2 * kk S)) * (1 - sOut S y) ^ 2 - (1 / 2) * ∑ a ∈ S, y a ^ 2 := rfl

variable {S}

lemma kk_pos (hSs : S ⊂ univ) : 0 < kk S := by
  unfold kk
  have : (univ \ S).Nonempty := by
    obtain ⟨a, -, ha⟩ := exists_of_ssubset hSs
    exact ⟨a, by simp [ha]⟩
  exact_mod_cast this.card_pos

lemma simplex_split {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) :
    ∑ a ∈ S, y a = 1 - sOut S y := by
  have := split_sum S y; rw [hy.2] at this; unfold sOut; linarith

lemma sOut_nonneg {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) : 0 ≤ sOut S y :=
  sum_nonneg fun b _ => hy.1 b

lemma rIn_nonneg {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) : 0 ≤ 1 - sOut S y := by
  rw [← simplex_split hy]; exact sum_nonneg fun b _ => hy.1 b

lemma sumsq_le {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) :
    ∑ a ∈ S, y a ^ 2 ≤ (1 - sOut S y) ^ 2 := by
  rw [← simplex_split hy, sq, sum_mul]
  apply sum_le_sum
  intro a ha
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := y) (fun b _ => hy.1 b) ha) (hy.1 a)

lemma gh_sum (hSs : S ⊂ univ) {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) : ∑ a, gh S y a = 0 := by
  rw [split_sum S]
  have h1 : ∑ a ∈ S, gh S y a = -∑ a ∈ S, y a := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun a ha => by simp [gh, ha]
  have h2 : ∑ a ∈ univ \ S, gh S y a = ∑ _a ∈ univ \ S, (1 - sOut S y) / kk S :=
    sum_congr rfl fun a ha => by simp [gh, (mem_sdiff.1 ha).2]
  rw [h1, h2, sum_sdiff_card, simplex_split hy]
  have := kk_pos hSs
  field_simp; ring

lemma gh_sq_le (hSs : S ⊂ univ) {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) :
    ∑ a, gh S y a ^ 2 ≤ 2 := by
  rw [split_sum S]
  have h1 : ∑ a ∈ S, gh S y a ^ 2 = ∑ a ∈ S, y a ^ 2 :=
    sum_congr rfl fun a ha => by simp [gh, ha]
  have h2 : ∑ a ∈ univ \ S, gh S y a ^ 2 = ∑ _a ∈ univ \ S, ((1 - sOut S y) / kk S) ^ 2 :=
    sum_congr rfl fun a ha => by simp [gh, (mem_sdiff.1 ha).2]
  rw [h1, h2, sum_sdiff_card]
  have hk := kk_pos hSs
  have hk1 : 1 ≤ kk S := by
    unfold kk
    have : (univ \ S).Nonempty := by
      obtain ⟨a, -, ha⟩ := exists_of_ssubset hSs
      exact ⟨a, by simp [ha]⟩
    exact_mod_cast this.card_pos
  have hr := rIn_nonneg (S := S) hy
  have hs := sOut_nonneg (S := S) hy
  have hss := sumsq_le (S := S) hy
  have hr1 : 1 - sOut S y ≤ 1 := by linarith
  have e : kk S * ((1 - sOut S y) / kk S) ^ 2 = (1 - sOut S y) ^ 2 / kk S := by
    field_simp
  rw [e]
  have : (1 - sOut S y) ^ 2 / kk S ≤ (1 - sOut S y) ^ 2 := div_le_self (sq_nonneg _) hk1
  nlinarith

lemma l2_gh_le (hSs : S ⊂ univ) {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) :
    l2 (gh S y) ≤ 3 / 2 := by
  apply l2_le_of_sq_le _ _ (by norm_num)
  have := gh_sq_le hSs hy; nlinarith

lemma l2_gh_sub_le (hSs : S ⊂ univ) (y z : α → ℝ) :
    l2 (gh S y - gh S z) ≤ l2 (y - z) := by
  rw [l2, l2]
  apply Real.sqrt_le_sqrt
  rw [split_sum S, split_sum S (fun a => (y - z) a ^ 2)]
  have h1 : ∑ a ∈ S, (gh S y - gh S z) a ^ 2 = ∑ a ∈ S, (y - z) a ^ 2 :=
    sum_congr rfl fun a ha => by simp [gh, ha]; ring
  have h2 : ∑ a ∈ univ \ S, (gh S y - gh S z) a ^ 2 =
      ∑ _a ∈ univ \ S, ((sOut S z - sOut S y) / kk S) ^ 2 :=
    sum_congr rfl fun a ha => by simp [gh, (mem_sdiff.1 ha).2]; ring
  rw [h1, h2, sum_sdiff_card]
  have hk := kk_pos hSs
  have hcs : (sOut S y - sOut S z) ^ 2 ≤ kk S * ∑ a ∈ univ \ S, (y - z) a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ \ S) (f := fun a => (y - z) a)
    unfold sOut kk
    rw [← sum_sub_distrib]
    simpa using this
  have e : kk S * ((sOut S z - sOut S y) / kk S) ^ 2 = (sOut S y - sOut S z) ^ 2 / kk S := by
    field_simp; ring
  rw [e]
  have : (sOut S y - sOut S z) ^ 2 / kk S ≤ ∑ a ∈ univ \ S, (y - z) a ^ 2 := by
    rw [div_le_iff₀ hk]; linarith
  linarith

lemma hS_mid (hSs : S ⊂ univ) (y z : α → ℝ) :
    hS S y - hS S z = dotp (gh S ((1 / 2 : ℝ) • (y + z))) (y - z) := by
  have hk := kk_pos hSs
  unfold dotp
  rw [split_sum S]
  have h1 : ∑ a ∈ S, gh S ((1 / 2 : ℝ) • (y + z)) a * (y - z) a =
      -(1 / 2) * ∑ a ∈ S, (y a ^ 2 - z a ^ 2) := by
    rw [mul_sum]; exact sum_congr rfl fun a ha => by simp [gh, ha]; ring
  have hsm : sOut S ((1 / 2 : ℝ) • (y + z)) = (1 / 2) * (sOut S y + sOut S z) := by
    simp only [sOut, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← mul_sum, sum_add_distrib]
  have h2 : ∑ a ∈ univ \ S, gh S ((1 / 2 : ℝ) • (y + z)) a * (y - z) a =
      (1 - (1 / 2) * (sOut S y + sOut S z)) / kk S * (sOut S y - sOut S z) := by
    rw [← hsm]
    unfold sOut
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a ha => by simp [gh, (mem_sdiff.1 ha).2, sOut]
  rw [h1, h2, hS_eq, hS_eq, sum_sub_distrib]
  field_simp
  ring

/-! ### Properties of `gS` on the simplex -/

variable {c : α → ℝ}

lemma cy_le (hc1 : ∀ a ∈ S, c a = 0) (hc3 : ∀ a ∉ S, -2 / (((univ \ S).card : ℝ) + 1) ≤ c a ∧ c a ≤ 1)
    {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) : ∑ b, c b * y b ≤ sOut S y := by
  rw [split_sum S]
  have h1 : ∑ a ∈ S, c a * y a = 0 := sum_eq_zero fun a ha => by simp [hc1 a ha]
  rw [h1, zero_add]
  apply sum_le_sum
  intro a ha
  have := (hc3 a (mem_sdiff.1 ha).2).2
  have := hy.1 a
  nlinarith

lemma abs_one_sub_cy {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) :
    |1 - ∑ b, c b * y b| ≤ 1 + l2 c := by
  have h := abs_dotp_le c y
  have h2 := l2_simplex_le hy
  have h3 : l2 c * l2 y ≤ l2 c := by
    have := l2_nonneg c; nlinarith [l2_nonneg y]
  have : |∑ b, c b * y b| ≤ l2 c := by unfold dotp at h; linarith
  calc |1 - ∑ b, c b * y b| ≤ |1| + |∑ b, c b * y b| := abs_sub _ _
    _ ≤ 1 + l2 c := by rw [abs_one]; linarith

lemma vgrad_eq (y : α → ℝ) :
    vgrad (gS S c) y = fun a => (1 - ∑ b, c b * y b) * gh S y a - hS S y * c a := by
  funext a
  rw [(vgrad_gS S c y).2 a]
  rfl

lemma hS_bounds (hSs : S ⊂ univ) {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) :
    -1 ≤ hS S y ∧ hS S y ≤ 0 := by
  have hk := kk_pos hSs
  have hk1 : 1 ≤ kk S := by
    unfold kk
    have : (univ \ S).Nonempty := by
      obtain ⟨a, -, ha⟩ := exists_of_ssubset hSs
      exact ⟨a, by simp [ha]⟩
    exact_mod_cast this.card_pos
  have hr := rIn_nonneg (S := S) hy
  have hs := sOut_nonneg (S := S) hy
  have hss := sumsq_le (S := S) hy
  have hss0 : 0 ≤ ∑ a ∈ S, y a ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  rw [hS_eq]
  have e1 : 0 ≤ (1 / (2 * kk S)) * (1 - sOut S y) ^ 2 := by positivity
  have e2 : (1 / (2 * kk S)) * (1 - sOut S y) ^ 2 ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  constructor <;> nlinarith

theorem part1 (hSs : S ⊂ univ) (hc1 : ∀ a ∈ S, c a = 0) (hc2 : ∑ a, c a = 0)
    (hc3 : ∀ a ∉ S, -2 / (((univ \ S).card : ℝ) + 1) ≤ c a ∧ c a ≤ 1)
    {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) :
    ∑ a, vgrad (gS S c) y a = 0 ∧ ∀ a, y a = 0 → 0 ≤ vgrad (gS S c) y a := by
  rw [vgrad_eq]
  constructor
  · simp only
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, gh_sum hSs hy, hc2]; ring
  · intro a ha
    simp only
    by_cases haS : a ∈ S
    · simp [gh, haS, ha, hc1 a haS]
    · simp only [gh, haS, if_false]
      have hk := kk_pos hSs
      have hr := rIn_nonneg (S := S) hy
      have hcy := cy_le hc1 hc3 hy
      have hA : 1 - sOut S y ≤ 1 - ∑ b, c b * y b := by linarith
      have hb := hS_bounds hSs hy
      have hss := sumsq_le (S := S) hy
      have hss0 : 0 ≤ ∑ a ∈ S, y a ^ 2 := sum_nonneg fun a _ => sq_nonneg _
      have hca := hc3 a haS
      set r := 1 - sOut S y with hr_def
      set A := 1 - ∑ b, c b * y b
      set H := hS S y with hH
      have hHval : H = -(1 / (2 * kk S)) * r ^ 2 - (1 / 2) * ∑ a ∈ S, y a ^ 2 := by
        rw [hH, hS_eq]
      by_cases hcpos : 0 ≤ c a
      · have : 0 ≤ A * (r / kk S) := mul_nonneg (by linarith) (div_nonneg hr hk.le)
        have : 0 ≤ -H * c a := mul_nonneg (by linarith [hb.2]) hcpos
        nlinarith
      · push Not at hcpos
        -- |H| ≤ r²(k+1)/(2k), |c a| ≤ 2/(k+1)
        have hcard : ((univ \ S).card : ℝ) = kk S := rfl
        rw [hcard] at hca
        have hk1 : 0 < kk S + 1 := by linarith
        have hH1 : -H ≤ r ^ 2 * (kk S + 1) / (2 * kk S) := by
          rw [hHval]
          have : (kk S + 1) / (2 * kk S) * r ^ 2 = (1 / (2 * kk S)) * r ^ 2 + (1 / 2) * r ^ 2 := by
            field_simp; ring
          have h' : r ^ 2 * (kk S + 1) / (2 * kk S) = (kk S + 1) / (2 * kk S) * r ^ 2 := by ring
          rw [h', this]; nlinarith
        have hca' : -c a ≤ 2 / (kk S + 1) := by
          have := hca.1; rw [neg_div] at this; linarith
        have hHn : 0 ≤ -H := by linarith [hb.2]
        have key : -H * (-c a) ≤ r ^ 2 / kk S := by
          calc -H * (-c a) ≤ (r ^ 2 * (kk S + 1) / (2 * kk S)) * (2 / (kk S + 1)) :=
                mul_le_mul hH1 hca' (by linarith) (by positivity)
            _ = r ^ 2 / kk S := by field_simp
        have key2 : r ^ 2 / kk S ≤ A * (r / kk S) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hk, sq]
          exact mul_le_mul_of_nonneg_right hA hr
        nlinarith

theorem lip (hSs : S ⊂ univ) {y z : α → ℝ} (hy : y ∈ stdSimplex ℝ α) (hz : z ∈ stdSimplex ℝ α) :
    l2 (vgrad (gS S c) y - vgrad (gS S c) z) ≤ (1 + 4 * l2 c) * l2 (y - z) := by
  rw [vgrad_eq, vgrad_eq]
  set A := 1 - ∑ b, c b * y b
  have hdecomp : ((fun a => A * gh S y a - hS S y * c a) -
      fun a => (1 - ∑ b, c b * z b) * gh S z a - hS S z * c a) =
      A • (gh S y - gh S z) + (dotp c z - dotp c y) • gh S z - (hS S y - hS S z) • c := by
    funext a; simp [A, dotp, Pi.sub_apply]; ring
  rw [hdecomp]
  have hyz := l2_nonneg (y - z)
  have hc := l2_nonneg c
  have t1 : l2 (A • (gh S y - gh S z)) ≤ (1 + l2 c) * l2 (y - z) := by
    rw [l2_smul]
    exact mul_le_mul (abs_one_sub_cy hy) (l2_gh_sub_le hSs y z) (l2_nonneg _) (by linarith)
  have t2 : l2 ((dotp c z - dotp c y) • gh S z) ≤ l2 c * l2 (y - z) * (3 / 2) := by
    rw [l2_smul]
    have e : dotp c z - dotp c y = -dotp c (y - z) := by
      simp [dotp, mul_sub, sum_sub_distrib]
    rw [e, abs_neg]
    exact mul_le_mul (abs_dotp_le c (y - z)) (l2_gh_le hSs hz) (l2_nonneg _) (by positivity)
  have t3 : l2 ((hS S y - hS S z) • c) ≤ (3 / 2) * l2 (y - z) * l2 c := by
    rw [l2_smul, hS_mid hSs]
    have hm : (1 / 2 : ℝ) • (y + z) ∈ stdSimplex ℝ α := by
      have := convex_stdSimplex ℝ α hy hz (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
      simpa [smul_add] using this
    have := abs_dotp_le (gh S ((1 / 2 : ℝ) • (y + z))) (y - z)
    have h2 := l2_gh_le hSs hm
    exact mul_le_mul_of_nonneg_right (le_trans this
      (mul_le_mul_of_nonneg_right h2 (l2_nonneg _))) hc
  calc l2 (A • (gh S y - gh S z) + (dotp c z - dotp c y) • gh S z - (hS S y - hS S z) • c)
      ≤ l2 (A • (gh S y - gh S z) + (dotp c z - dotp c y) • gh S z) + l2 ((hS S y - hS S z) • c) :=
        l2_sub_le _ _
    _ ≤ l2 (A • (gh S y - gh S z)) + l2 ((dotp c z - dotp c y) • gh S z) +
          l2 ((hS S y - hS S z) • c) := by linarith [l2_add_le (A • (gh S y - gh S z)) ((dotp c z - dotp c y) • gh S z)]
    _ ≤ (1 + 4 * l2 c) * l2 (y - z) := by nlinarith

theorem osc (hSs : S ⊂ univ) {y z : α → ℝ} (hy : y ∈ stdSimplex ℝ α) (hz : z ∈ stdSimplex ℝ α) :
    gS S c y - gS S c z ≤ 2 * (1 + l2 c) := by
  have bound : ∀ w ∈ stdSimplex ℝ α, |gS S c w| ≤ 1 + l2 c := by
    intro w hw
    have hb := hS_bounds hSs hw
    have h1 : |hS S w| ≤ 1 := abs_le.2 ⟨hb.1, by linarith [hb.2]⟩
    have h2 := abs_one_sub_cy (c := c) hw
    rw [gS, abs_mul]
    have := abs_nonneg (1 - ∑ a, c a * w a)
    nlinarith [abs_nonneg (hS S w)]
  have := bound y hy; have := bound z hz
  have := le_abs_self (gS S c y); have := neg_abs_le (gS S c z)
  linarith

/-! ### Transfer to one-player profiles -/

lemma pgrad_unit (g : (α → ℝ) → ℝ) (z : Profile (fun _ : Unit => α))
    (hg : DifferentiableAt ℝ g (z ())) (a : α) :
    pgrad (fun w : Profile (fun _ : Unit => α) => g (w ())) z () a = vgrad g (z ()) a := by
  have hproj : HasFDerivAt (fun w : Profile (fun _ : Unit => α) => w ())
      (ContinuousLinearMap.proj () : Profile (fun _ : Unit => α) →L[ℝ] (α → ℝ)) z :=
    hasFDerivAt_apply () z
  have := hg.hasFDerivAt.comp z hproj
  simp only [pgrad, vgrad]
  rw [show (fun w : Profile (fun _ : Unit => α) => g (w ())) = g ∘ fun w => w () from rfl,
    this.fderiv]
  simp

lemma tc_single {β : Type*} [Fintype β] [DecidableEq β] (y v : β → ℝ) (hy : y ∈ stdSimplex ℝ β)
    (h1 : ∑ a, v a = 0) (h2 : ∀ a, y a = 0 → 0 ≤ v a) : v ∈ tangentCone (stdSimplex ℝ β) y :=
  (tangentCone_criterion.{_, 0, 0}).1 y v hy h1 h2

lemma tc_unit {β : Type*} [Fintype β] [DecidableEq β] (x v : Profile (fun _ : Unit => β))
    (hx : x ∈ mixedProfiles (fun _ : Unit => β))
    (h1 : ∀ i, ∑ a, v i a = 0) (h2 : ∀ i a, x i a = 0 → 0 ≤ v i a) :
    v ∈ tangentCone (mixedProfiles (fun _ : Unit => β)) x :=
  (tangentCone_criterion.{0, 0, _}).2 x v hx h1 h2

lemma pl2_unit (v : Profile (fun _ : Unit => α)) : pl2 v = l2 (v ()) := by
  simp [pl2, l2]

end T41

namespace PadSum

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma sub_sum {β : Type*} [AddCommMonoid β] (Al : Finset α) (P : α → Prop) [DecidablePred P]
    (g : α → β) :
    ∑ b ∈ (univ : Finset {a // a ∈ Al}).filter (fun b => P b.1), g b.1 = ∑ a ∈ Al.filter P, g a := by
  rw [sum_filter, sum_filter]
  exact Finset.sum_coe_sort Al (fun a => if P a then g a else 0)

lemma pad_val (Al : Finset α) (y : {a // a ∈ Al} → ℝ) (b : {a // a ∈ Al}) :
    padS Al y b.1 = y b := by simp [padS]

lemma pad_out (Al : Finset α) (y : {a // a ∈ Al} → ℝ) (a : α) (h : a ∉ Al) :
    padS Al y a = 0 := by simp [padS, h]

/-- the hS part of the extension identity -/
lemma hS_pad (S Al : Finset α) (hSAl : S ⊆ Al) (y : {a // a ∈ Al} → ℝ) :
    hS (S ∪ (univ \ Al)) (padS Al y) = hS (univ.filter (fun b : {a // a ∈ Al} => b.1 ∈ S)) y := by
  have e1 : univ \ (S ∪ (univ \ Al)) = Al.filter (fun a => a ∉ S) := by
    ext a; simp only [mem_sdiff, mem_univ, mem_union, true_and, mem_filter]; tauto
  have e2 : (univ \ univ.filter (fun b : {a // a ∈ Al} => b.1 ∈ S)) =
      (univ : Finset {a // a ∈ Al}).filter (fun b => b.1 ∉ S) := by
    ext b; simp
  have hcard : (univ \ (S ∪ (univ \ Al))).card =
      (univ \ univ.filter (fun b : {a // a ∈ Al} => b.1 ∈ S)).card := by
    rw [e1, e2, card_eq_sum_ones, card_eq_sum_ones]
    exact (sub_sum Al (fun a => a ∉ S) (fun _ => (1:ℕ))).symm
  have hsum : ∑ a ∈ univ \ (S ∪ (univ \ Al)), padS Al y a =
      ∑ b ∈ univ \ univ.filter (fun b : {a // a ∈ Al} => b.1 ∈ S), y b := by
    rw [e1, e2, ← sub_sum Al (fun a => a ∉ S) (padS Al y)]
    exact sum_congr rfl fun b _ => pad_val Al y b
  have hsq : ∑ a ∈ S ∪ (univ \ Al), padS Al y a ^ 2 =
      ∑ b ∈ univ.filter (fun b : {a // a ∈ Al} => b.1 ∈ S), y b ^ 2 := by
    have : ∑ a ∈ S ∪ (univ \ Al), padS Al y a ^ 2 = ∑ a ∈ Al.filter (fun a => a ∈ S), padS Al y a ^ 2 := by
      symm
      apply sum_subset
      · intro a ha; simp only [mem_filter] at ha; exact mem_union_left _ ha.2
      · intro a ha hn
        simp only [mem_filter, not_and] at hn
        have : a ∉ Al := by
          intro hA; rcases mem_union.1 ha with h | h
          · exact hn hA h
          · simp at h; exact h hA
        rw [pad_out Al y a this]; ring
    rw [this, ← sub_sum Al (fun a => a ∈ S) (fun a => padS Al y a ^ 2)]
    exact sum_congr rfl fun b _ => by rw [pad_val]
  unfold hS
  rw [hcard, hsum, hsq]

lemma dot_pad (Al : Finset α) (c y : {a // a ∈ Al} → ℝ) :
    ∑ a, padS Al c a * padS Al y a = ∑ b, c b * y b := by
  have : ∑ a, padS Al c a * padS Al y a = ∑ a ∈ Al, padS Al c a * padS Al y a := by
    symm; apply sum_subset (subset_univ _)
    intro a _ ha; rw [pad_out Al c a ha]; ring
  rw [this, ← Finset.sum_coe_sort Al]
  exact sum_congr rfl fun b _ => by rw [pad_val, pad_val]

lemma sum_pad (Al : Finset α) (c : {a // a ∈ Al} → ℝ) : ∑ a, padS Al c a = ∑ b, c b := by
  have : ∑ a, padS Al c a = ∑ a ∈ Al, padS Al c a := by
    symm; apply sum_subset (subset_univ _)
    intro a _ ha; rw [pad_out Al c a ha]
  rw [this, ← Finset.sum_coe_sort Al]
  exact sum_congr rfl fun b _ => by rw [pad_val]

end PadSum

open T41 PadSum

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (S Al : Finset α)
    (hSAl : S ⊂ Al) (c : {a // a ∈ Al} → ℝ)
    (hc1 : ∀ b : {a // a ∈ Al}, b.1 ∈ S → c b = 0)
    (hc2 : ∑ b, c b = 0)
    (hc3 : ∀ b : {a // a ∈ Al}, b.1 ∉ S →
      -2 / (((Al \ S).card : ℝ) + 1) ≤ c b ∧ c b ≤ 1) :
    (∀ y ∈ stdSimplex ℝ {a // a ∈ Al},
      gS (S ∪ (univ \ Al)) (padS Al c) (padS Al y) =
        gS (univ.filter (fun b : {a // a ∈ Al} => b.1 ∈ S)) c y) ∧
    LipschitzDifferentiableS (gS (S ∪ (univ \ Al)) (padS Al c)) ∧
    IsTangentialS (gS (S ∪ (univ \ Al)) (padS Al c)) ∧
    (∀ y ∈ stdSimplex ℝ α, (∀ a ∉ Al, y a = 0) →
      ∀ a ∉ Al, vgrad (gS (S ∪ (univ \ Al)) (padS Al c)) y a = 0) := by
  set T := S ∪ (univ \ Al) with hTdef
  have hT : T ⊂ univ := by
    obtain ⟨a, haAl, haS⟩ := exists_of_ssubset hSAl
    refine ssubset_of_subset_of_ne (subset_univ _) fun h => ?_
    have : a ∈ T := h ▸ mem_univ a
    rcases mem_union.1 this with h1 | h1
    · exact haS h1
    · simp at h1; exact h1 haAl
  set d := padS Al c with hd
  have hd1 : ∀ a ∈ T, d a = 0 := by
    intro a ha
    by_cases hA : a ∈ Al
    · rcases mem_union.1 ha with h | h
      · rw [hd, show a = (⟨a, hA⟩ : {a // a ∈ Al}).1 from rfl, pad_val]; exact hc1 _ h
      · simp at h; exact absurd hA h
    · exact pad_out Al c a hA
  have hd2 : ∑ a, d a = 0 := by rw [hd, sum_pad, hc2]
  have e1 : univ \ T = Al \ S := by
    ext a; simp only [hTdef, mem_sdiff, mem_univ, mem_union, true_and]; tauto
  have hd3 : ∀ a ∉ T, -2 / (((univ \ T).card : ℝ) + 1) ≤ d a ∧ d a ≤ 1 := by
    intro a ha
    have hA : a ∈ Al := by by_contra h; exact ha (mem_union_right _ (by simp [h]))
    have hS' : a ∉ S := fun h => ha (mem_union_left _ h)
    rw [e1, hd, show a = (⟨a, hA⟩ : {a // a ∈ Al}).1 from rfl, pad_val]
    exact hc3 _ hS'
  refine ⟨fun y _ => ?_, ?_, ?_, ?_⟩
  · unfold gS
    rw [hS_pad S Al hSAl.subset y, dot_pad]
  · refine ⟨1 + 4 * l2 d, fun y _ => (vgrad_gS T d y).1, fun y hy z hz => lip hT hy hz⟩
  · exact (theorem_4_1 T hT d hd1 hd2 hd3).1
  · intro y hy hzero a ha
    rw [vgrad_eq]
    have haT : a ∈ T := mem_union_right _ (by simp [ha])
    simp [gh, haT, hzero a ha, hd1 a haT]
