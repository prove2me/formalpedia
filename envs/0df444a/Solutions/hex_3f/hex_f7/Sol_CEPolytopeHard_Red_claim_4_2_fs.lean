-- Prove2me | solution 1 for CEPolytopeHard.Red.claim_4_2_fs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:54:28.099132+00:00
-- url     : https://prove2.me/submissions/47a7fbf4-a173-45d1-8fd1-8d593d797dad

import Mathlib
import Definitions.hex_23.hex_28.Def_CEPolytopeHard_nnorm
import Definitions.hex_39.hex_db.Def_CEPolytopeHard_IsStochastic
import Definitions.hex_53.hex_50.Def_CEPolytopeHard_geo
import Definitions.hex_99.hex_30.Def_CEPolytopeHard_condVar
import Definitions.hex_1c.hex_c4.Def_CEPolytopeHard_hEnt
import Definitions.hex_95.hex_67.Def_CEPolytopeHard_liftG
import Theorems.hex_85.hex_22.Thm_CEPolytopeHard_Red_geo_basic
import Theorems.hex_01.hex_3d.Thm_CEPolytopeHard_eq_11
set_option autoImplicit false
namespace CEPolytopeHard.FB
open CEPolytopeHard
section norms
variable {ι : Type} [Fintype ι]
lemma nnorm_sq (v : ι → ℝ) : nnorm v ^ 2 = (1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2 := by
  unfold nnorm
  rw [Real.sq_sqrt]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => sq_nonneg _)
lemma nnorm_nonneg' (v : ι → ℝ) : 0 ≤ nnorm v := Real.sqrt_nonneg _
lemma ndot_le (u v : ι → ℝ) :
    (1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c ≤ nnorm u * nnorm v := by
  have hD : (0 : ℝ) ≤ 1 / (Fintype.card ι : ℝ) := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h2 : ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c) ^ 2 ≤
      ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c ^ 2) * ((1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2) := by
    have : ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c) ^ 2 =
        (1 / (Fintype.card ι : ℝ)) ^ 2 * (∑ c, u c * v c) ^ 2 := by ring
    rw [this]
    have h3 : ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c ^ 2) * ((1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2)
        = (1 / (Fintype.card ι : ℝ)) ^ 2 * ((∑ c, u c ^ 2) * ∑ c, v c ^ 2) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  calc (1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c
      ≤ |(1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c| := le_abs_self _
    _ ≤ Real.sqrt (((1 / (Fintype.card ι : ℝ)) * ∑ c, u c ^ 2) *
          ((1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2)) := Real.abs_le_sqrt h2
    _ = nnorm u * nnorm v := by
      unfold nnorm
      rw [Real.sqrt_mul (mul_nonneg hD (Finset.sum_nonneg fun c _ => sq_nonneg _))]
lemma nnorm_add_le (u v : ι → ℝ) : nnorm (u + v) ≤ nnorm u + nnorm v := by
  have h1 : nnorm (u + v) ^ 2 ≤ (nnorm u + nnorm v) ^ 2 := by
    rw [nnorm_sq]
    have e : (1 / (Fintype.card ι : ℝ)) * ∑ c, (u + v) c ^ 2 =
        (1 / (Fintype.card ι : ℝ)) * ∑ c, u c ^ 2 + 2 * ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c)
          + (1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2 := by
      simp only [Pi.add_apply]
      rw [mul_comm 2, mul_assoc, ← mul_add, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e, ← nnorm_sq, ← nnorm_sq]
    nlinarith [ndot_le u v]
  exact abs_le_of_sq_le_sq' h1 (add_nonneg (nnorm_nonneg' u) (nnorm_nonneg' v)) |>.2
lemma nnorm_smul (a : ℝ) (v : ι → ℝ) : nnorm (a • v) = |a| * nnorm v := by
  unfold nnorm
  have : (1 / (Fintype.card ι : ℝ)) * ∑ c, (a • v) c ^ 2 =
      a ^ 2 * ((1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
lemma nnorm_neg (v : ι → ℝ) : nnorm (-v) = nnorm v := by
  have := nnorm_smul (-1) v
  simpa using this
lemma nnorm_sub_le (u v : ι → ℝ) : nnorm (u - v) ≤ nnorm u + nnorm v := by
  have := nnorm_add_le u (-v)
  rwa [← sub_eq_add_neg, nnorm_neg] at this
lemma nnorm_sub_comm (u v : ι → ℝ) : nnorm (u - v) = nnorm (v - u) := by
  rw [← neg_sub, nnorm_neg]
lemma nnorm_zero' : nnorm (0 : ι → ℝ) = 0 := by
  simp [nnorm]
lemma nnorm_sum_le {κ : Type} (s : Finset κ) (g : κ → ι → ℝ) :
    nnorm (∑ j ∈ s, g j) ≤ ∑ j ∈ s, nnorm (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nnorm_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nnorm_add_le _ _).trans (by linarith)
lemma nnorm_wsum_le {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) (g : κ → ι → ℝ) :
    nnorm (∑ j, w j • g j) ≤ ∑ j, w j * nnorm (g j) := by
  refine (nnorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [nnorm_smul, abs_of_nonneg (hw j)]
lemma nnorm_le_one {v : ι → ℝ} (hv : ∀ c, |v c| ≤ 1) : nnorm v ≤ 1 := by
  unfold nnorm
  rw [Real.sqrt_le_one]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · have hD : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h
    rw [div_mul_eq_mul_div, one_mul, div_le_one hD]
    calc ∑ c, v c ^ 2 ≤ ∑ _c : ι, (1 : ℝ) := Finset.sum_le_sum fun c _ => by
            have := hv c
            nlinarith [abs_nonneg (v c), sq_abs (v c)]
      _ = Fintype.card ι := by simp
lemma nnorm_le_one_of_Icc {u v : ι → ℝ} (hu : u ∈ Set.Icc (0 : ι → ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ι → ℝ) 1) : nnorm (u - v) ≤ 1 := by
  apply nnorm_le_one
  intro c
  have h1 := hu.1 c; have h2 := hu.2 c; have h3 := hv.1 c; have h4 := hv.2 c
  simp only [Pi.zero_apply, Pi.one_apply] at h1 h2 h3 h4
  rw [Pi.sub_apply, abs_le]; constructor <;> linarith
lemma nnorm_le_one_of_Icc' {v : ι → ℝ} (hv : v ∈ Set.Icc (0 : ι → ℝ) 1) : nnorm v ≤ 1 := by
  have := nnorm_le_one_of_Icc hv (show (0 : ι → ℝ) ∈ Set.Icc (0 : ι → ℝ) 1 from
    ⟨le_refl _, zero_le_one⟩)
  simpa using this
lemma wvar {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∑ j, w j = 1) (y : κ → ℝ) (c : ℝ) :
    ∑ j, w j * (y j - c) ^ 2 =
      ∑ j, w j * (y j - ∑ a, w a * y a) ^ 2 + (∑ a, w a * y a - c) ^ 2 := by
  set m := ∑ a, w a * y a with hm
  have h1 : ∑ j, w j * (y j - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, ← hm, sub_self]
  have e : ∀ j, w j * (y j - c) ^ 2 =
      w j * (y j - m) ^ 2 + 2 * (m - c) * (w j * (y j - m)) + (m - c) ^ 2 * w j := fun j => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hw]
  ring
lemma wvar_vec {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∑ j, w j = 1) (v : κ → ι → ℝ)
    (c : ι → ℝ) :
    ∑ j, w j * nnorm (v j - c) ^ 2 =
      ∑ j, w j * nnorm (v j - ∑ a, w a • v a) ^ 2 + nnorm (∑ a, w a • v a - c) ^ 2 := by
  simp only [nnorm_sq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have key : ∀ c', ∑ j, w j * (v j c' - c c') ^ 2 =
      ∑ j, w j * (v j c' - ∑ a, w a * v a c') ^ 2 + (∑ a, w a * v a c' - c c') ^ 2 :=
    fun c' => wvar w hw (fun j => v j c') (c c')
  have swap : ∀ F : κ → ι → ℝ, ∑ j, w j * ((1 / (Fintype.card ι : ℝ)) * ∑ c', F j c') =
      (1 / (Fintype.card ι : ℝ)) * ∑ c', ∑ j, w j * F j c' := by
    intro F
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  rw [swap, swap, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun c' _ => key c'
lemma mean_min {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∑ j, w j = 1) (v : κ → ι → ℝ)
    (c : ι → ℝ) :
    ∑ j, w j * nnorm (v j - ∑ a, w a • v a) ^ 2 ≤ ∑ j, w j * nnorm (v j - c) ^ 2 := by
  rw [wvar_vec w hw v c]
  exact le_add_of_nonneg_right (sq_nonneg _)
lemma wjensen {κ : Type} [Fintype κ] (w : κ → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1)
    (a : κ → ℝ) : ∑ j, w j * a j ≤ Real.sqrt (∑ j, w j * a j ^ 2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun j => w j * a j) (f := w)
    (g := fun j => w j * a j ^ 2) Finset.univ (fun j _ => hw0 j)
    (fun j _ => mul_nonneg (hw0 j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
  rw [hw, one_mul] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)
lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
end norms
lemma stat_swap {k : ℕ} (μ : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (hW : ∀ j, ∑ i, μ i * W i j = μ j) (F : Fin k → ℝ) :
    ∑ i, μ i * ∑ j, W i j * F j = ∑ j, μ j * F j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hW j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
end CEPolytopeHard.FB
namespace CEPolytopeHard.FB
open CEPolytopeHard
lemma geo_entry {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (i a : Fin k) :
    (1 - t) * ∑ j, geo P t i j * P j a = geo P t i a - t * (if i = a then 1 else 0) := by
  obtain ⟨-, h, -⟩ := Red.geo_basic P hP t ht0 ht1
  have := congrFun (congrFun h i) a
  rw [Matrix.mul_apply] at this
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  rw [Finset.mul_sum]
  have e : ∑ j, geo P t i j * ((1 - t) * P j a) = ∑ j, (1 - t) * (geo P t i j * P j a) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [e] at this
  have e2 : (t * if i = a then (1:ℝ) else 0) = if i = a then t else 0 := by split_ifs <;> simp
  rw [e2]
  linarith
lemma geo_rowsum {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (i : Fin k) : ∑ j, geo P t i j = 1 :=
  (Red.geo_basic P hP t ht0 ht1).2.2.2.2.1.2 i
lemma geo_nonneg {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (i j : Fin k) : 0 ≤ geo P t i j :=
  (Red.geo_basic P hP t ht0 ht1).2.2.2.2.1.1 i j
lemma geo_stat {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (μ : Fin k → ℝ) (hμ : IsStationary P μ) (j : Fin k) :
    ∑ i, μ i * geo P t i j = μ j :=
  ((Red.geo_basic P hP t ht0 ht1).2.2.2.2.2.1 μ hμ).2.2 j
lemma resolvent_real {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (y : Fin k → ℝ) (i : Fin k) :
    ∑ j, geo P s i j * (y j - ∑ a, P j a * y a) =
      s / (1 - s) * (y i - ∑ j, geo P s i j * y j) := by
  have hS : (1 - s) * ∑ j, geo P s i j * ∑ a, P j a * y a = ∑ a, geo P s i a * y a - s * y i := by
    have : ∑ j, geo P s i j * ∑ a, P j a * y a = ∑ a, (∑ j, geo P s i j * P j a) * y a := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, Finset.mul_sum]
    have e : ∀ a, (1 - s) * ((∑ j, geo P s i j * P j a) * y a) =
        geo P s i a * y a - s * (if i = a then y a else 0) := fun a => by
      rw [← mul_assoc, geo_entry P hP s hs0 hs1.le i a]
      split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  have h1s : (1 - s) ≠ 0 := by linarith
  simp only [mul_sub, Finset.sum_sub_distrib]
  field_simp
  linear_combination (-1 : ℝ) * hS
lemma resolvent_vec {k : ℕ} {ι : Type} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (y : Fin k → ι → ℝ) (i : Fin k) :
    ∑ j, geo P s i j • (y j - ∑ a, P j a • y a) =
      (s / (1 - s)) • (y i - ∑ j, geo P s i j • y j) := by
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  exact resolvent_real P hP s hs0 hs1 (fun j => y j c) i
lemma xbar_mem {k : ℕ} {ι : Type} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (x : Fin k → ι → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ι → ℝ) 1)
    (i : Fin k) : xbar P x s i ∈ Set.Icc (0 : ι → ℝ) 1 := by
  constructor
  · intro c
    simp only [xbar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (geo_nonneg P hP s hs0 hs1 i j) ((hx j).1 c)
  · intro c
    simp only [xbar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    calc ∑ j, geo P s i j * x j c ≤ ∑ j, geo P s i j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((hx j).2 c)
            (geo_nonneg P hP s hs0 hs1 i j)
      _ = 1 := by simp only [mul_one]; exact geo_rowsum P hP s hs0 hs1 i
lemma geo_one_xbar {k : ℕ} {ι : Type} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P)
    (x : Fin k → ι → ℝ) (i : Fin k) : xbar P x 1 i = x i := by
  have h1 := (Red.geo_basic P hP 1 one_pos le_rfl).2.2.2.2.2.2
  simp only [xbar, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
end CEPolytopeHard.FB
namespace CEPolytopeHard.FB
open CEPolytopeHard
lemma entropy_le_log {k : ℕ} (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    ∑ j, Real.negMulLog (p j) ≤ Real.log k := by
  have hk : (0 : ℝ) < k := by
    have : k ≠ 0 := by
      rintro rfl
      simp at hp1
    positivity
  have hpt : ∀ j, Real.negMulLog (p j) ≤ 1 / k - p j + p j * Real.log k := by
    intro j
    rcases (hp j).eq_or_lt with h | h
    · rw [← h]; simp only [Real.negMulLog_zero, zero_mul, sub_zero, add_zero]; positivity
    · have hy : 0 < 1 / (k * p j) := by positivity
      have hl := Real.log_le_sub_one_of_pos hy
      rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hk) (ne_of_gt h)] at hl
      have := mul_le_mul_of_nonneg_left hl h.le
      have e : p j * ((k * p j)⁻¹ - 1) = 1 / k - p j := by field_simp
      rw [Real.negMulLog]
      nlinarith
  calc ∑ j, Real.negMulLog (p j) ≤ ∑ j, (1 / (k : ℝ) - p j + p j * Real.log k) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = Real.log k := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
lemma hEnt_le {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (μ : Fin k → ℝ)
    (hμ : IsStationary P μ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    hEnt P μ t ≤ Real.log k := by
  unfold hEnt
  calc ∑ i, μ i * ∑ j, Real.negMulLog (geo P t i j) ≤ ∑ i, μ i * Real.log k :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (entropy_le_log _ (geo_nonneg P hP t ht0 ht1 i) (geo_rowsum P hP t ht0 ht1 i)) (hμ.1 i)
    _ = Real.log k := by rw [← Finset.sum_mul, hμ.2.1, one_mul]
lemma hEnt_one {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (μ : Fin k → ℝ) :
    hEnt P μ 1 = 0 := by
  have h1 := (Red.geo_basic P hP 1 one_pos le_rfl).2.2.2.2.2.2
  unfold hEnt
  rw [h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
  rw [Matrix.one_apply]; split_ifs <;> simp
lemma nnorm_layer_le {r d : ℕ} (hr : 1 ≤ r) (v : Fin r × Fin d → ℝ) (ℓ : Fin r) :
    nnorm (layer v ℓ) ≤ Real.sqrt r * nnorm v := by
  unfold nnorm
  rw [← Real.sqrt_mul (Nat.cast_nonneg r)]
  apply Real.sqrt_le_sqrt
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, layer]
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsub : ∑ c : Fin d, v (ℓ, c) ^ 2 ≤ ∑ p : Fin r × Fin d, v p ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun a : Fin r => ∑ c : Fin d, v (a, c) ^ 2)
      (fun a _ => Finset.sum_nonneg fun c _ => sq_nonneg _) (Finset.mem_univ ℓ)
  have e : (r : ℝ) * (1 / ((r : ℝ) * d) * ∑ p : Fin r × Fin d, v p ^ 2) =
      1 / (d : ℝ) * ∑ p : Fin r × Fin d, v p ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp
    · have : (d : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hsub (by positivity)
noncomputable def Tsc (δ B : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else δ / 64 / B ^ n
lemma Tsc_succ (δ B : ℝ) (n : ℕ) : Tsc δ B (n + 1) = δ / 64 / B ^ (n + 1) := by simp [Tsc]
lemma Tsc_pos {δ B : ℝ} (hδ0 : 0 < δ) (hB0 : 0 < B) (n : ℕ) : 0 < Tsc δ B n := by
  unfold Tsc; split_ifs
  · norm_num
  · positivity
lemma Tsc_le_one {δ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hB1 : 1 ≤ B) (n : ℕ) : Tsc δ B n ≤ 1 := by
  unfold Tsc; split_ifs
  · exact le_rfl
  · have : 1 ≤ B ^ n := one_le_pow₀ hB1
    rw [div_le_one (by positivity)]
    linarith
lemma Tsc_half {δ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hB1 : 1 ≤ B) (n : ℕ) :
    Tsc δ B (n + 1) ≤ 1 / 2 := by
  rw [Tsc_succ]
  have : 1 ≤ B ^ (n + 1) := one_le_pow₀ hB1
  rw [div_le_iff₀ (by positivity)]
  nlinarith
lemma Tsc_lt {δ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hB2 : 2 ≤ B) (n : ℕ) :
    Tsc δ B (n + 1) < Tsc δ B n := by
  rw [Tsc_succ]
  have hB0 : 0 < B := by linarith
  unfold Tsc
  split_ifs with h
  · subst h
    rw [zero_add, pow_one, div_lt_one hB0]; nlinarith
  · rw [div_lt_div_iff_of_pos_left (by positivity) (by positivity) (by positivity), pow_succ]
    have : 0 < B ^ n := by positivity
    nlinarith
lemma arithA {δ B η : ℝ} {n r : ℕ} (hδ0 : 0 < δ) (hB1 : 1 ≤ B) (hnr : n + 1 ≤ r)
    (hη : η ≤ δ / (16 * B ^ r)) :
    (8 * Tsc δ B (n + 1) + η) / (B ^ (n + 1))⁻¹ ≤ δ / 8 + δ / 16 := by
  have hB0 : 0 < B := by linarith
  have hBn : 0 < B ^ (n + 1) := by positivity
  have hBnr : B ^ (n + 1) ≤ B ^ r := pow_le_pow_right₀ hB1 hnr
  have e : (8 * Tsc δ B (n + 1) + η) / (B ^ (n + 1))⁻¹ = δ / 8 + η * B ^ (n + 1) := by
    rw [Tsc_succ]; field_simp; ring
  rw [e]
  have h1 : η * B ^ (n + 1) ≤ δ / (16 * B ^ r) * B ^ r := by
    rcases le_or_gt 0 η with h0 | h0
    · exact mul_le_mul hη hBnr hBn.le (by positivity)
    · have : η * B ^ (n + 1) < 0 := mul_neg_of_neg_of_pos h0 hBn
      have : 0 ≤ δ / (16 * B ^ r) * B ^ r := by positivity
      linarith
  have e2 : δ / (16 * B ^ r) * B ^ r = δ / 16 := by field_simp
  linarith
lemma arithX1 {δ c0 lk : ℝ} {r N cl : ℕ} (hδ0 : 0 < δ) (hc0 : 0 < c0) (hr : (0 : ℝ) < r)
    (hlogk : lk ≤ (cl : ℝ)) (hrN : (cl : ℝ) * N ≤ r) (hN : 128 * c0 / δ ^ 2 ≤ (N : ℝ)) :
    2 * lk / r ≤ δ ^ 2 / (64 * c0) := by
  rw [div_le_div_iff₀ hr (by positivity)]
  have hNd : 128 * c0 ≤ N * δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hN; linarith
  have hcl : (0 : ℝ) ≤ cl := Nat.cast_nonneg _
  have h1 : 128 * c0 * (cl : ℝ) ≤ δ ^ 2 * r := by
    calc 128 * c0 * (cl : ℝ) ≤ N * δ ^ 2 * cl := mul_le_mul_of_nonneg_right hNd hcl
      _ = δ ^ 2 * ((cl : ℝ) * N) := by ring
      _ ≤ δ ^ 2 * r := mul_le_mul_of_nonneg_left hrN (by positivity)
  have h2 : 128 * c0 * lk ≤ 128 * c0 * cl := mul_le_mul_of_nonneg_left hlogk (by positivity)
  linarith
lemma arithX2 {δ B c0 : ℝ} {n : ℕ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hB2 : 2 ≤ B) (hc0 : 0 < c0)
    (hbδ : 2 ^ 14 * c0 ≤ B * δ ^ 3) :
    2 * (B ^ (n + 1))⁻¹ / Tsc δ B n ≤ δ ^ 2 / (128 * c0) := by
  have hB0 : 0 < B := by linarith
  have h128 : 2 * (B ^ (n + 1))⁻¹ / Tsc δ B n ≤ 128 / (δ * B) := by
    unfold Tsc
    split_ifs with h
    · subst h
      rw [zero_add, pow_one, div_one, show 2 * B⁻¹ = 2 / B by ring,
        div_le_div_iff₀ hB0 (by positivity)]
      nlinarith
    · have hBp : 0 < B ^ n := by positivity
      have e : 2 * (B ^ (n + 1))⁻¹ / (δ / 64 / B ^ n) = 128 / (δ * B) := by
        rw [pow_succ]; field_simp; ring
      rw [e]
  refine h128.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
lemma arithX3 {δ B c0 η : ℝ} {n r : ℕ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hB2 : 2 ≤ B) (hc0 : 0 < c0)
    (hbδ : 2 ^ 14 * c0 ≤ B * δ ^ 3) (hr1 : 1 ≤ r) (hnr : n + 1 ≤ r) (hη0 : 0 ≤ η)
    (hη : η ≤ δ / (16 * B ^ r)) :
    2 * η / Tsc δ B n ≤ δ ^ 2 / (2048 * c0) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have h8 : 2 * η / Tsc δ B n ≤ 8 / B := by
    unfold Tsc
    split_ifs with h
    · subst h
      rw [div_one]
      have hBr1 : B ≤ B ^ r := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ r := pow_le_pow_right₀ hB1 hr1
      have h1 : δ / (16 * B ^ r) ≤ δ / (16 * B) :=
        div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
      have h2 : δ / (16 * B) ≤ 4 / B := by
        rw [div_le_div_iff₀ (by positivity) hB0]; nlinarith
      have : 8 / B = 2 * (4 / B) := by ring
      linarith
    · have hBp : 0 < B ^ n := by positivity
      have hBnr : B ^ n * B ≤ B ^ r := by rw [← pow_succ]; exact pow_le_pow_right₀ hB1 hnr
      have hBr : 0 < B ^ r := by positivity
      have e : 2 * η / (δ / 64 / B ^ n) = 128 * η * B ^ n / δ := by field_simp; ring
      rw [e, div_le_div_iff₀ hδ0 hB0]
      have h1 : 128 * η * B ^ n * B ≤ 128 * (δ / (16 * B ^ r)) * (B ^ n * B) := by
        have := mul_le_mul_of_nonneg_right hη (show 0 ≤ 128 * (B ^ n * B) by positivity)
        linarith
      have h2 : 128 * (δ / (16 * B ^ r)) * (B ^ n * B) ≤ 128 * (δ / (16 * B ^ r)) * B ^ r :=
        mul_le_mul_of_nonneg_left hBnr (by positivity)
      have e2 : 128 * (δ / (16 * B ^ r)) * B ^ r = 8 * δ := by field_simp; ring
      linarith
  refine h8.trans ?_
  rw [div_le_div_iff₀ hB0 (by positivity)]
  have : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  nlinarith
lemma arithFinal {δ L E Y : ℝ} (hδ0 : 0 < δ) (hL : 1 ≤ L) (hE : E ≤ δ / 8 + δ / 16)
    (hY : Y ≤ δ ^ 2 / (16 * (L + 1) ^ 2)) : E + 2 * L * Real.sqrt Y < δ := by
  have hsqrt : Real.sqrt Y ≤ δ / (4 * (L + 1)) := by
    calc _ ≤ Real.sqrt (δ ^ 2 / (16 * (L + 1) ^ 2)) := Real.sqrt_le_sqrt hY
      _ = δ / (4 * (L + 1)) := by
          rw [show δ ^ 2 / (16 * (L + 1) ^ 2) = (δ / (4 * (L + 1))) ^ 2 by field_simp; ring]
          exact Real.sqrt_sq (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2 * L by linarith)
  have e : 2 * L * (δ / (4 * (L + 1))) = δ / 2 * (L / (L + 1)) := by field_simp; ring
  have h2 : L / (L + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h3 : δ / 2 * (L / (L + 1)) ≤ δ / 2 := mul_le_of_le_one_right (by positivity) h2
  linarith
lemma sum3_le {δ c0 a1 a2 a3 : ℝ} (hc0 : 0 < c0) (h1 : a1 ≤ δ ^ 2 / (64 * c0))
    (h2 : a2 ≤ δ ^ 2 / (128 * c0)) (h3 : a3 ≤ δ ^ 2 / (2048 * c0)) :
    a1 + (a2 + a3) ≤ δ ^ 2 / (16 * c0) := by
  have e : δ ^ 2 / (64 * c0) + δ ^ 2 / (128 * c0) + δ ^ 2 / (2048 * c0) =
      49 / 2048 * (δ ^ 2 / c0) := by field_simp; ring
  have e2 : δ ^ 2 / (16 * c0) = 128 / 2048 * (δ ^ 2 / c0) := by field_simp; ring
  have : 0 ≤ δ ^ 2 / c0 := by positivity
  nlinarith
lemma logk_le_clog {k K : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ K) : Real.log k ≤ (Nat.clog 2 K : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h1 : Real.log k ≤ Real.log K := Real.log_le_log (by linarith) (by exact_mod_cast hk)
  have h2 : (K : ℝ) ≤ 2 ^ Nat.clog 2 K := by exact_mod_cast Nat.le_pow_clog (by norm_num) K
  have hK0 : (0 : ℝ) < K := by have : (1:ℝ) ≤ K := by exact_mod_cast hk1.trans hk
                               linarith
  have h3 : Real.log K ≤ Nat.clog 2 K * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_le_log hK0 h2
  have h4 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h5 : (0 : ℝ) ≤ Nat.clog 2 K := Nat.cast_nonneg _
  have h6 : (Nat.clog 2 K : ℝ) * Real.log 2 ≤ Nat.clog 2 K := by
    have := mul_le_mul_of_nonneg_left h4.le h5; linarith
  linarith
lemma layer_fix {r d k : ℕ} (b : ℕ) (f : (Fin d → ℝ) → Fin d → ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    (X : Fin k → Fin r × Fin d → ℝ) (ℓ : Fin r) (j : Fin k) :
    layer (X j - ∑ a, P j a • liftG b f (X a)) ℓ =
      layer (X j) ℓ - ∑ a, P j a • (layer (X a) ℓ +
        ((b : ℝ) ^ (ℓ.val + 1))⁻¹ • (f (layer (X a) ℓ) - layer (X a) ℓ)) := by
  funext c
  have hz : (b : ℝ) ^ (-((ℓ.val : ℤ) + 1)) = ((b : ℝ) ^ (ℓ.val + 1))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg]
    congr 1
  simp only [layer, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftG, hz,
    Pi.add_apply]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring
theorem c42 {d k r b K : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, f x ∈ Set.Icc (0 : Fin d → ℝ) 1) (L : ℝ) (hL : 1 ≤ L)
    (hlip : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      nnorm (f x - f y) ≤ L * nnorm (x - y))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hK : 2 ≤ K) (hk : k ≤ K)
    (hr : (1 + Nat.clog 2 K) * ⌈128 * (L + 1) ^ 2 / δ ^ 2⌉₊ ≤ r)
    (hb2 : 2 ≤ b) (hb : 2 ^ 14 * (L + 1) ^ 2 / δ ^ 3 ≤ (b : ℝ))
    (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ)
    (X : Fin k → Fin r × Fin d → ℝ) (hX : ∀ i, X i ∈ Set.Icc (0 : Fin r × Fin d → ℝ) 1)
    (hfix : ∑ i, μ i * nnorm (X i - ∑ j, P i j • liftG b f (X j)) ≤ liftZeta r b δ) :
    ∃ i, 0 < μ i ∧ ∃ ℓ : Fin r, nnorm (f (layer (X i) ℓ) - layer (X i) ℓ) ≤ δ := by
  have hB2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
  have hB0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by linarith
  have hc0p : (0 : ℝ) < (L + 1) ^ 2 := by positivity
  have hN : 128 * (L + 1) ^ 2 / δ ^ 2 ≤ (⌈128 * (L + 1) ^ 2 / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hNpos : (0 : ℝ) < (⌈128 * (L + 1) ^ 2 / δ ^ 2⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hN1 : 1 ≤ ⌈128 * (L + 1) ^ 2 / δ ^ 2⌉₊ := by
    have : (0 : ℕ) < ⌈128 * (L + 1) ^ 2 / δ ^ 2⌉₊ := by exact_mod_cast hNpos
    omega
  have hr1 : 1 ≤ r := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hr
  have hrpos : (0 : ℝ) < r := by have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
                                 linarith
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; have := hμ.2.1; simp at this
    · exact h
  have hbδ : 2 ^ 14 * (L + 1) ^ 2 ≤ (b : ℝ) * δ ^ 3 := by
    rw [div_le_iff₀ (by positivity)] at hb; linarith
  have hrN : (Nat.clog 2 K : ℝ) * (⌈128 * (L + 1) ^ 2 / δ ^ 2⌉₊ : ℝ) ≤ r := by
    have : (Nat.clog 2 K) * ⌈128 * (L + 1) ^ 2 / δ ^ 2⌉₊ ≤ r :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ_of_le le_rfl |>.trans (by omega))) hr
    exact_mod_cast this
  have hsum : ∑ n ∈ Finset.range r, (hEnt P μ (Tsc δ b (n + 1)) - hEnt P μ (Tsc δ b n)) ≤
      ∑ n ∈ Finset.range r, Real.log k / r := by
    rw [Finset.sum_range_sub (fun n => hEnt P μ (Tsc δ b n)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hrpos)]
    have h0 : Tsc δ b 0 = 1 := by simp [Tsc]
    simp only [h0, hEnt_one P hP μ, sub_zero]
    exact hEnt_le P hP μ hμ _ (Tsc_pos hδ0 hB0 r) (Tsc_le_one hδ0 hδ1 hB1 r)
  obtain ⟨n, hn, hnle⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.2 (by omega)) hsum
  have hnr : n < r := Finset.mem_range.1 hn
  let ℓ : Fin r := ⟨n, hnr⟩
  have hBn : (0 : ℝ) < (b : ℝ) ^ (n + 1) := by positivity
  have hα0 : (0 : ℝ) < ((b : ℝ) ^ (n + 1))⁻¹ := inv_pos.2 hBn
  have hα1 : ((b : ℝ) ^ (n + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have hx : ∀ j, layer (X j) ℓ ∈ Set.Icc (0 : Fin d → ℝ) 1 := fun j =>
    ⟨fun c => (hX j).1 (ℓ, c), fun c => (hX j).2 (ℓ, c)⟩
  obtain ⟨-, -, p3, p4⟩ := CEPolytopeHard.eq_11 P hP μ hμ (fun j => layer (X j) ℓ) hx f hf L hL
    hlip _ hα0 hα1 _ le_rfl _ (Tsc_pos hδ0 hB0 (n + 1)) (Tsc_half hδ0 hδ1 hB1 n)
  have hmain := p3.trans (p4 (Tsc δ b n) r (Tsc_lt hδ0 hδ1 hB2 n) (Tsc_le_one hδ0 hδ1 hB1 n)
    hrpos hnle)
  clear p3 p4
  generalize hηdef : (∑ j, μ j * nnorm (layer (X j) ℓ - ∑ a, P j a • (layer (X a) ℓ +
      ((b : ℝ) ^ (n + 1))⁻¹ • (f (layer (X a) ℓ) - layer (X a) ℓ)))) = η at hmain
  have hη : η ≤ δ / (16 * (b : ℝ) ^ r) := by
    have h1 : η ≤ Real.sqrt r * ∑ i, μ i * nnorm (X i - ∑ j, P i j • liftG b f (X j)) := by
      rw [← hηdef, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hμ.1 j)
      have := nnorm_layer_le hr1 (X j - ∑ a, P j a • liftG b f (X a)) ℓ
      rwa [layer_fix] at this
    have h2 := mul_le_mul_of_nonneg_left hfix (Real.sqrt_nonneg (r : ℝ))
    have hsq : Real.sqrt r ≤ r := by
      have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h3 : Real.sqrt r * liftZeta r b δ ≤ δ / (16 * (b : ℝ) ^ r) := by
      unfold liftZeta
      calc Real.sqrt r * (δ / (16 * r * (b : ℝ) ^ r)) ≤ r * (δ / (16 * r * (b : ℝ) ^ r)) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = δ / (16 * (b : ℝ) ^ r) := by field_simp
    linarith
  have hη0 : 0 ≤ η := by
    rw [← hηdef]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hμ.1 j) (nnorm_nonneg' _)
  have hA := arithA (n := n) hδ0 hB1 hnr hη
  have hX1 := arithX1 hδ0 hc0p hrpos (logk_le_clog hk1 hk) hrN hN
  have hX2 := arithX2 (n := n) hδ0 hδ1 hB2 hc0p hbδ
  have hX3 := arithX3 (n := n) hδ0 hδ1 hB2 hc0p hbδ hr1 hnr hη0 hη
  have hY : 2 * Real.log k / r + 2 * (((b : ℝ) ^ (n + 1))⁻¹ + η) / Tsc δ b n ≤
      δ ^ 2 / (16 * (L + 1) ^ 2) := by
    have e : 2 * (((b : ℝ) ^ (n + 1))⁻¹ + η) / Tsc δ b n =
        2 * ((b : ℝ) ^ (n + 1))⁻¹ / Tsc δ b n + 2 * η / Tsc δ b n := by ring
    rw [e]
    exact sum3_le hc0p hX1 hX2 hX3
  have htot := arithFinal hδ0 hL hA hY
  have hlt : ∑ i, μ i * nnorm (f (layer (X i) ℓ) - layer (X i) ℓ) < δ := lt_of_le_of_lt hmain htot
  by_contra hcon
  push Not at hcon
  have hge : δ ≤ ∑ i, μ i * nnorm (f (layer (X i) ℓ) - layer (X i) ℓ) := by
    calc δ = ∑ i, μ i * δ := by rw [← Finset.sum_mul, hμ.2.1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          rcases (hμ.1 i).eq_or_lt with h | h
          · rw [← h]; simp
          · exact mul_le_mul_of_nonneg_left (hcon i h ℓ).le (hμ.1 i)
  linarith
end CEPolytopeHard.FB
open CEPolytopeHard
theorem solution {d k r b K : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, f x ∈ Set.Icc (0 : Fin d → ℝ) 1) (L : ℝ) (hL : 1 ≤ L)
    (hlip : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      nnorm (f x - f y) ≤ L * nnorm (x - y))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hK : 2 ≤ K) (hk : k ≤ K)
    (hr : (1 + Nat.clog 2 K) * ⌈128 * (L + 1) ^ 2 / δ ^ 2⌉₊ ≤ r)
    (hb2 : 2 ≤ b) (hb : 2 ^ 14 * (L + 1) ^ 2 / δ ^ 3 ≤ (b : ℝ))
    (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ)
    (X : Fin k → Fin r × Fin d → ℝ) (hX : ∀ i, X i ∈ Set.Icc (0 : Fin r × Fin d → ℝ) 1)
    (hfix : ∑ i, μ i * nnorm (X i - ∑ j, P i j • liftG b f (X j)) ≤ liftZeta r b δ) :
    ∃ i, 0 < μ i ∧ ∃ ℓ : Fin r, nnorm (f (layer (X i) ℓ) - layer (X i) ℓ) ≤ δ :=
  CEPolytopeHard.FB.c42 f hf L hL hlip δ hδ0 hδ1 hK hk hr hb2 hb P hP μ hμ X hX hfix
