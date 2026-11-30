-- Prove2me | solution 1 for BourgainUnion.Euclidean.Route.hyperplane_collapse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:32:08.396847+00:00
-- url     : https://prove2.me/submissions/51403e48-adce-429b-a655-7c0c8736a13f

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Definitions.hex_96.hex_f8.Def_BourgainUnion_Euclidean_VoronoiModel
import Theorems.hex_3e.hex_3f.Thm_HilbertEmbedding_gaussian_feature_l2

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace GFCollapse
open BourgainUnion.Euclidean

/-! ### The scale profile -/

def tau (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else if x ≤ 2 then x * (x - 1) else if x ≤ 4 then x * (4 - x) / 2 else 0

lemma tau_nonneg (x : ℝ) : 0 ≤ tau x := by
  unfold tau; split_ifs <;> nlinarith

lemma tau_le_two (x : ℝ) : tau x ≤ 2 := by
  unfold tau; split_ifs <;> nlinarith

lemma tau_lip (x y : ℝ) : |tau x - tau y| ≤ 3 * |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
    rw [abs_le]; unfold tau
    constructor <;> split_ifs <;> nlinarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
    rw [abs_le]; unfold tau
    constructor <;> split_ifs <;> nlinarith

lemma tau_ne_zero {x : ℝ} (h : tau x ≠ 0) : 1 < x ∧ x < 4 := by
  unfold tau at h
  split_ifs at h with h1 h2 h3
  · exact absurd rfl h
  · constructor <;> linarith
  · refine ⟨by linarith, lt_of_le_of_ne h3 ?_⟩
    rintro rfl; norm_num at h
  · exact absurd rfl h

def hj (j : ℤ) (a : ℝ) : ℝ := (2:ℝ) ^ j * tau (a / (2:ℝ) ^ j)

lemma two_zpow_pos (j : ℤ) : (0:ℝ) < (2:ℝ) ^ j := zpow_pos (by norm_num) j

lemma hj_nonneg (j : ℤ) (a : ℝ) : 0 ≤ hj j a :=
  mul_nonneg (two_zpow_pos j).le (tau_nonneg _)

lemma hj_le (j : ℤ) (a : ℝ) : hj j a ≤ 2 * (2:ℝ) ^ j := by
  unfold hj; nlinarith [tau_le_two (a / (2:ℝ) ^ j), two_zpow_pos j]

lemma hj_lip (j : ℤ) (a b : ℝ) : |hj j a - hj j b| ≤ 3 * |a - b| := by
  unfold hj
  have hp := two_zpow_pos j
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  have h := tau_lip (a / (2:ℝ) ^ j) (b / (2:ℝ) ^ j)
  rw [← sub_div, abs_div, abs_of_pos hp] at h
  calc (2:ℝ) ^ j * |tau (a / 2 ^ j) - tau (b / 2 ^ j)| ≤ (2:ℝ) ^ j * (3 * (|a - b| / 2 ^ j)) :=
        mul_le_mul_of_nonneg_left h hp.le
    _ = 3 * |a - b| := by field_simp

lemma hj_zero (j : ℤ) : hj j 0 = 0 := by
  simp [hj, tau]

lemma hj_ne_zero {j : ℤ} {a : ℝ} (h : hj j a ≠ 0) : (2:ℝ) ^ j < a ∧ a < 4 * (2:ℝ) ^ j := by
  have hp := two_zpow_pos j
  have ht : tau (a / (2:ℝ) ^ j) ≠ 0 := by
    intro h0; apply h; simp [hj, h0]
  obtain ⟨h1, h2⟩ := tau_ne_zero ht
  rw [lt_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  constructor <;> linarith

/-- Support of the profile: at most two scales. -/
def T (a : ℝ) : Finset ℤ := if 0 < a then {Int.log 2 a, Int.log 2 a - 1} else ∅

lemma T_card (a : ℝ) : (T a).card ≤ 2 := by
  unfold T; split_ifs
  · exact Finset.card_le_two
  · simp

lemma hj_eq_zero_of_notMem {j : ℤ} {a : ℝ} (hj' : j ∉ T a) : hj j a = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := hj_ne_zero h
  have ha : 0 < a := lt_trans (two_zpow_pos j) h1
  have hm1 := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) ha
  have hm2 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) a
  push_cast at hm1 hm2
  have hjlt : j < Int.log 2 a + 1 := by
    rw [← zpow_lt_zpow_iff_right₀ (a := (2:ℝ)) (by norm_num)]; linarith
  have hjgt : Int.log 2 a < j + 2 := by
    rw [← zpow_lt_zpow_iff_right₀ (a := (2:ℝ)) (by norm_num), zpow_add₀ (by norm_num)]
    norm_num; linarith
  apply hj'
  simp only [T, if_pos ha, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Partition of unity of the two active scales. -/
lemma hj_pou {a : ℝ} (ha : 0 < a) :
    hj (Int.log 2 a) a + hj (Int.log 2 a - 1) a = a := by
  set m := Int.log 2 a
  have hm1 := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) ha
  have hm2 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) a
  push_cast at hm1 hm2
  have hp := two_zpow_pos m
  rw [zpow_add₀ (by norm_num), zpow_one] at hm2
  set y := a / (2:ℝ) ^ m with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hp]; linarith
  have hy2 : y < 2 := by rw [hy, div_lt_iff₀ hp]; linarith
  have h2 : a / (2:ℝ) ^ (m - 1) = 2 * y := by
    rw [zpow_sub₀ (by norm_num), zpow_one, hy]; field_simp
  have hp' : (2:ℝ) ^ (m - 1) = (2:ℝ) ^ m / 2 := by rw [zpow_sub₀ (by norm_num), zpow_one]
  unfold hj
  rw [h2, hp', ← hy]
  have hay : a = (2:ℝ) ^ m * y := by rw [hy]; field_simp
  unfold tau
  split_ifs <;> nlinarith

lemma exists_big_scale {a : ℝ} (ha : 0 < a) :
    ∃ j ∈ T a, a / 2 ≤ hj j a := by
  have h := hj_pou ha
  by_cases h1 : a / 2 ≤ hj (Int.log 2 a) a
  · exact ⟨_, by simp [T, ha], h1⟩
  · exact ⟨Int.log 2 a - 1, by simp [T, ha], by linarith⟩

/-! ### Block embedding into `ℓ²` -/

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

lemma hasSum_sq_coord (x : L2) : HasSum (fun n => (x n) ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2:ℝ≥0∞)) (by norm_num) x
  simp only [ENNReal.toReal_ofNat] at h
  have e : ∀ r : ℝ, r ^ (2:ℝ) = r ^ 2 := fun r => by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  simp only [e, Real.norm_eq_abs, sq_abs] at h
  exact h

lemma hasSum_blocks {β : Type} (X Y : β → L2) (S : Finset β)
    (hX : ∀ j ∉ S, X j = 0) (hY : ∀ j ∉ S, Y j = 0) :
    HasSum (fun p : β × ℕ => (X p.1 p.2 - Y p.1 p.2) ^ 2) (∑ j ∈ S, ‖X j - Y j‖ ^ 2) := by
  have hfib : ∀ j, HasSum (fun n => (X j n - Y j n) ^ 2) (‖X j - Y j‖ ^ 2) := by
    intro j
    have := hasSum_sq_coord (X j - Y j)
    simpa only [lp.coeFn_sub, Pi.sub_apply] using this
  have hout : ∀ j ∉ S, ‖X j - Y j‖ ^ 2 = 0 := by
    intro j hj; simp [hX j hj, hY j hj]
  have hsum : Summable (fun p : β × ℕ => (X p.1 p.2 - Y p.1 p.2) ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
    refine ⟨fun j => (hfib j).summable, ?_⟩
    have : (fun j => ∑' n, (X j n - Y j n) ^ 2) = fun j => ‖X j - Y j‖ ^ 2 :=
      funext fun j => (hfib j).tsum_eq
    rw [this]
    exact summable_of_ne_finset_zero hout
  have h1 := hsum.hasSum.prod_fiberwise hfib
  have h2 : HasSum (fun j => ‖X j - Y j‖ ^ 2) (∑ j ∈ S, ‖X j - Y j‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero hout
  rw [← h1.unique h2]
  exact hsum.hasSum

/-! ### The collapse map, for an abstract Gaussian feature map `G` -/

section
variable (G : L2 → L2) (hG : ∀ u v, @inner ℝ _ _ (G u) (G v) = Real.exp (-(‖u - v‖ ^ 2) / 2))

def e0 : L2 := lp.single 2 (0:ℕ) (1:ℝ)

lemma norm_e0 : ‖e0‖ = 1 := by
  unfold e0; rw [lp.norm_single (by norm_num)]; simp

def Gj (j : ℤ) (u : L2) : L2 := G (((2:ℝ) ^ j)⁻¹ • u)

def blocks (u : L2) (a : ℝ) : Option ℤ → L2 :=
  fun o => Option.elim o (a • e0) (fun j => hj j a • Gj G j u)

def S (a b : ℝ) : Finset (Option ℤ) := insert none ((T a ∪ T b).image some)

lemma blocks_eq_zero (u : L2) (a b : ℝ) : ∀ o ∉ S a b, blocks G u a o = 0 := by
  intro o ho
  cases o with
  | none => simp [S] at ho
  | some j =>
    have : j ∉ T a := by
      intro hj'; apply ho; simp [S, hj']
    simp [blocks, hj_eq_zero_of_notMem this]

lemma blocks_eq_zero' (u : L2) (a b : ℝ) : ∀ o ∉ S a b, blocks G u b o = 0 := by
  intro o ho
  cases o with
  | none => simp [S] at ho
  | some j =>
    have : j ∉ T b := by
      intro hj'; apply ho; simp [S, hj']
    simp [blocks, hj_eq_zero_of_notMem this]

def E : ℕ ≃ Option ℤ × ℕ := (Denumerable.eqv (Option ℤ × ℕ)).symm

def coords (u : L2) (a : ℝ) : ℕ → ℝ := fun n => blocks G u a (E n).1 (E n).2

lemma hasSum_coords (u v : L2) (a b : ℝ) :
    HasSum (fun n => (coords G u a n - coords G v b n) ^ 2)
      (∑ o ∈ S a b, ‖blocks G u a o - blocks G v b o‖ ^ 2) := by
  have h := hasSum_blocks (blocks G u a) (blocks G v b) (S a b)
    (blocks_eq_zero G u a b) (blocks_eq_zero' G v a b)
  rw [← E.hasSum_iff] at h
  exact h

lemma mem_coords (u : L2) (a : ℝ) : Memℓp (coords G u a) 2 := by
  apply memℓp_gen
  have h := hasSum_blocks (blocks G u a) (fun _ => 0) (S a a)
    (blocks_eq_zero G u a a) (fun _ _ => rfl)
  rw [← E.hasSum_iff] at h
  refine h.summable.congr (fun n => ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.norm_eq_abs, coords]
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp

def psi (u : L2) (a : ℝ) : L2 := ⟨coords G u a, mem_coords G u a⟩

lemma dist_psi_sq (u v : L2) (a b : ℝ) :
    dist (psi G u a) (psi G v b) ^ 2 = ∑ o ∈ S a b, ‖blocks G u a o - blocks G v b o‖ ^ 2 := by
  rw [dist_eq_norm]
  have h1 := hasSum_sq_coord (psi G u a - psi G v b)
  simp only [lp.coeFn_sub, Pi.sub_apply] at h1
  exact h1.unique (hasSum_coords G u v a b)

lemma psi_zero (u : L2) : psi G u 0 = 0 := by
  ext n
  simp only [psi, coords, blocks]
  rcases (E n) with ⟨o, m⟩
  cases o with
  | none => simp
  | some j => simp [hj_zero]

include hG in
lemma norm_Gj (j : ℤ) (u : L2) : ‖Gj G j u‖ = 1 := by
  have h := hG (((2:ℝ) ^ j)⁻¹ • u) (((2:ℝ) ^ j)⁻¹ • u)
  rw [real_inner_self_eq_norm_sq, sub_self, norm_zero] at h
  simp at h
  unfold Gj
  rcases h with h | h
  · exact h
  · have := norm_nonneg (G (((2:ℝ) ^ j)⁻¹ • u)); linarith

def xs (j : ℤ) (u v : L2) : ℝ := (((2:ℝ) ^ j)⁻¹ * ‖u - v‖) ^ 2 / 2

include hG in
lemma inner_Gj (j : ℤ) (u v : L2) :
    @inner ℝ _ _ (Gj G j u) (Gj G j v) = Real.exp (-(xs j u v)) := by
  unfold Gj xs
  rw [hG, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (two_zpow_pos j))]
  congr 1; ring

include hG in
lemma term_eq (j : ℤ) (u v : L2) (A B : ℝ) :
    ‖A • Gj G j u - B • Gj G j v‖ ^ 2 =
      (A - B) ^ 2 + 2 * A * B * (1 - Real.exp (-(xs j u v))) := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, norm_Gj G hG, norm_Gj G hG,
    real_inner_smul_left, real_inner_smul_right, inner_Gj G hG]
  simp only [Real.norm_eq_abs, mul_one]
  rw [sq_abs, sq_abs]; ring

lemma dist_psi_sq' (u v : L2) (a b : ℝ) :
    dist (psi G u a) (psi G v b) ^ 2 = (a - b) ^ 2 +
      ∑ j ∈ T a ∪ T b, ‖hj j a • Gj G j u - hj j b • Gj G j v‖ ^ 2 := by
  rw [dist_psi_sq, S, Finset.sum_insert (by simp), Finset.sum_image (by simp)]
  congr 1
  simp only [blocks, Option.elim, ← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, sq_abs]

include hG in
/-- Upper bound for the scale terms. -/
lemma term_le (j : ℤ) (u v : L2) (a b : ℝ) :
    ‖hj j a • Gj G j u - hj j b • Gj G j v‖ ^ 2 ≤ 9 * (a - b) ^ 2 + 4 * ‖u - v‖ ^ 2 := by
  rw [term_eq G hG]
  have hA := hj_nonneg j a
  have hB := hj_nonneg j b
  have hA2 := hj_le j a
  have hB2 := hj_le j b
  have hl := hj_lip j a b
  have hp := two_zpow_pos j
  have hx : 0 ≤ xs j u v := by unfold xs; positivity
  have h1 : 1 - Real.exp (-(xs j u v)) ≤ xs j u v := by
    have := Real.add_one_le_exp (-(xs j u v)); linarith
  have hsq : (hj j a - hj j b) ^ 2 ≤ 9 * (a - b) ^ 2 := by
    have := sq_le_sq' (abs_le.1 hl).1 (abs_le.1 hl).2
    nlinarith [sq_abs (a - b)]
  have hAB : hj j a * hj j b * xs j u v ≤ 2 * ‖u - v‖ ^ 2 := by
    unfold xs
    have e : (((2:ℝ) ^ j)⁻¹ * ‖u - v‖) ^ 2 / 2 = ‖u - v‖ ^ 2 / (2 * ((2:ℝ) ^ j) ^ 2) := by
      field_simp
    rw [e]
    have hAB' : hj j a * hj j b ≤ 4 * ((2:ℝ) ^ j) ^ 2 := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖u - v‖]
  have h2 : 2 * hj j a * hj j b * (1 - Real.exp (-(xs j u v))) ≤ 2 * hj j a * hj j b * xs j u v :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

include hG in
lemma dist_psi_le (u v : L2) (a b : ℝ) :
    dist (psi G u a) (psi G v b) ≤ 7 * (‖u - v‖ + |a - b|) := by
  have hcard : (T a ∪ T b).card ≤ 4 :=
    (Finset.card_union_le _ _).trans (by linarith [T_card a, T_card b])
  have hsum : ∑ j ∈ T a ∪ T b, ‖hj j a • Gj G j u - hj j b • Gj G j v‖ ^ 2 ≤
      4 * (9 * (a - b) ^ 2 + 4 * ‖u - v‖ ^ 2) := by
    calc _ ≤ ∑ _j ∈ T a ∪ T b, (9 * (a - b) ^ 2 + 4 * ‖u - v‖ ^ 2) :=
          Finset.sum_le_sum (fun j _ => term_le G hG j u v a b)
      _ = (T a ∪ T b).card * (9 * (a - b) ^ 2 + 4 * ‖u - v‖ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (9 * (a - b) ^ 2 + 4 * ‖u - v‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have h := dist_psi_sq' G u v a b
  have hd := dist_nonneg (x := psi G u a) (y := psi G v b)
  have hn := norm_nonneg (u - v)
  have hab := abs_nonneg (a - b)
  nlinarith [sq_abs (a - b)]

/-- Lower bound for one scale term. -/
lemma term_lower (A B a δ x : ℝ) (ha : 0 < a) (hA : a / 2 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hx : δ ^ 2 / (2 * a ^ 2) ≤ x) :
    min δ a ^ 2 / 16 ≤ (A - B) ^ 2 + 2 * A * B * (1 - Real.exp (-x)) := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hk : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have h1 := Real.add_one_le_exp x
    have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [h2, div_le_iff₀ (by linarith)]
    have hpos := Real.exp_pos x
    rw [show (1 - (Real.exp x)⁻¹) * (1 + x) = (1 + x) - (1 + x) / Real.exp x by field_simp]
    have : (1 + x) / Real.exp x ≤ 1 := by rw [div_le_one hpos]; linarith
    linarith
  have hmin1 : min δ a ≤ a := min_le_right _ _
  have hmin2 : min δ a ≤ δ := min_le_left _ _
  have hmin0 : 0 ≤ min δ a := le_min hδ ha.le
  have hm2a : min δ a ^ 2 ≤ a ^ 2 := by nlinarith
  have hm2d : min δ a ^ 2 ≤ δ ^ 2 := by nlinarith
  have hE1 : 0 ≤ 1 - Real.exp (-x) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hx0); linarith
  by_cases hBA : B ≤ A / 2
  · have : 0 ≤ 2 * A * B * (1 - Real.exp (-x)) := by
      have : 0 ≤ A := by linarith
      positivity
    nlinarith
  · push Not at hBA
    have hsq : 0 ≤ (A - B) ^ 2 := sq_nonneg _
    have h2AB : A ^ 2 * (1 - Real.exp (-x)) ≤ 2 * A * B * (1 - Real.exp (-x)) := by
      apply mul_le_mul_of_nonneg_right _ hE1; nlinarith
    have hA2 : a ^ 2 / 4 ≤ A ^ 2 := by nlinarith
    have hmain : min δ a ^ 2 / 16 ≤ a ^ 2 / 4 * (x / (1 + x)) := by
      by_cases hx1 : 1 ≤ x
      · have : 1 / 2 ≤ x / (1 + x) := by rw [le_div_iff₀ (by linarith)]; linarith
        nlinarith
      · push Not at hx1
        have : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
        have hxa : δ ^ 2 / 16 ≤ a ^ 2 / 4 * (x / 2) := by
          have : δ ^ 2 ≤ 2 * a ^ 2 * x := by
            rw [div_le_iff₀ (by positivity)] at hx; linarith
          nlinarith
        nlinarith
    have : a ^ 2 / 4 * (x / (1 + x)) ≤ A ^ 2 * (1 - Real.exp (-x)) :=
      mul_le_mul hA2 hk (by positivity) (by positivity)
    linarith

include hG in
lemma dist_psi_ge (u v : L2) (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) :
    min (‖u - v‖ + |a - b|) (a + b) / 9 ≤ dist (psi G u a) (psi G v b) := by
  have hd := dist_nonneg (x := psi G u a) (y := psi G v b)
  have hsq := dist_psi_sq' G u v a b
  have hnn : ∀ j ∈ T a ∪ T b, 0 ≤ ‖hj j a • Gj G j u - hj j b • Gj G j v‖ ^ 2 :=
    fun _ _ => sq_nonneg _
  have hab : |a - b| = a - b := abs_of_nonneg (by linarith)
  -- distance dominates the height difference
  have h1 : a - b ≤ dist (psi G u a) (psi G v b) := by
    have : (a - b) ^ 2 ≤ dist (psi G u a) (psi G v b) ^ 2 := by
      rw [hsq]; linarith [Finset.sum_nonneg hnn]
    nlinarith
  rcases eq_or_lt_of_le (le_trans hb hba) with ha0 | ha
  · have hb0 : b = 0 := by linarith
    subst hb0
    rw [← ha0]; simp
  · obtain ⟨j, hjT, hjA⟩ := exists_big_scale ha
    have hjlt : (2:ℝ) ^ j < a := (hj_ne_zero (by linarith)).1
    have hp := two_zpow_pos j
    set δ := ‖u - v‖ with hδdef
    have hx : δ ^ 2 / (2 * a ^ 2) ≤ xs j u v := by
      unfold xs
      rw [← hδdef, mul_pow, inv_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : ((2:ℝ) ^ j) ^ 2 ≤ a ^ 2 := by nlinarith
      have : δ ^ 2 * ((2:ℝ) ^ j) ^ 2 ≤ δ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      rw [show (((2:ℝ) ^ j) ^ 2)⁻¹ * δ ^ 2 * (2 * a ^ 2) = 2 * (δ ^ 2 * a ^ 2) / ((2:ℝ) ^ j) ^ 2 by
        field_simp]
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hterm := term_lower (hj j a) (hj j b) a δ (xs j u v) ha hjA (hj_nonneg j b)
      (norm_nonneg _) hx
    rw [← term_eq G hG] at hterm
    have hsingle := Finset.single_le_sum hnn (Finset.mem_union_left _ hjT)
    have h2 : min δ a / 4 ≤ dist (psi G u a) (psi G v b) := by
      have : min δ a ^ 2 / 16 ≤ dist (psi G u a) (psi G v b) ^ 2 := by
        rw [hsq]; nlinarith [sq_nonneg (a - b)]
      have hm0 : 0 ≤ min δ a := le_min (norm_nonneg _) ha.le
      nlinarith
    have hm : min (δ + |a - b|) (a + b) ≤ 2 * min δ a + (a - b) := by
      rw [hab]
      rcases le_total δ a with h | h
      · rw [min_eq_left h]
        exact le_trans (min_le_left _ _) (by linarith [norm_nonneg (u - v)])
      · rw [min_eq_right h]
        exact le_trans (min_le_right _ _) (by linarith)
    linarith

end

end GFCollapse

open GFCollapse BourgainUnion.Euclidean in
theorem solution : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∃ ψ : H2 → ℝ → H2, HyperplaneCollapse a b ψ := by
  obtain ⟨G, hG⟩ := HilbertEmbedding.gaussian_feature_l2
  refine ⟨1/9, 7, by norm_num, by norm_num, psi G, psi_zero G, ?_⟩
  intro u v h j hh hj'
  rw [dist_eq_norm u v]
  refine ⟨?_, ?_⟩
  · rcases le_total j h with hjh | hhj
    · have := dist_psi_ge G hG u v h j hj' hjh
      linarith
    · have := dist_psi_ge G hG v u j h hh hhj
      rw [dist_comm, norm_sub_rev, abs_sub_comm, add_comm j h] at this
      linarith
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 7)]
    refine le_min (dist_psi_le G hG u v h j) ?_
    have h1 := dist_psi_le G hG u u h 0
    have h2 := dist_psi_le G hG v v 0 j
    rw [psi_zero] at h1 h2
    have h3 := dist_triangle (psi G u h) 0 (psi G v j)
    simp only [sub_self, norm_zero, zero_add, sub_zero, zero_sub, abs_neg] at h1 h2
    rw [abs_of_nonneg hh] at h1
    rw [abs_of_nonneg hj'] at h2
    linarith
