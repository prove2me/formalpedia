-- Prove2me | solution 1 for CEPolytopeHard.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:11.839852+00:00
-- url     : https://prove2.me/submissions/131a3bcc-86dc-4fc4-bae3-74270ac570a6

import Mathlib
import Definitions.hex_23.hex_28.Def_CEPolytopeHard_nnorm
import Definitions.hex_39.hex_db.Def_CEPolytopeHard_IsStochastic
import Definitions.hex_53.hex_50.Def_CEPolytopeHard_geo
import Definitions.hex_99.hex_30.Def_CEPolytopeHard_condVar
import Definitions.hex_1c.hex_c4.Def_CEPolytopeHard_hEnt
import Theorems.hex_85.hex_22.Thm_CEPolytopeHard_Red_geo_basic
import Theorems.hex_a7.hex_bf.Thm_BanditAlgorithm_bernoulli_relative_entropy_pinsker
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
lemma gibbs_term {p q P Q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) (hP : 0 < P)
    (hQ : 0 < Q) :
    p * Real.log (P / Q) + p - q * (P / Q) ≤ p * Real.log p - p * Real.log q := by
  rcases hp.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, add_zero, zero_sub, sub_self, neg_nonpos]
    positivity
  · have hq' : 0 < q := lt_of_le_of_ne hq (fun h' => (ne_of_gt h) (hac h'.symm))
    have hPQ : 0 < P / Q := div_pos hP hQ
    have hy : 0 < q * (P / Q) / p := by positivity
    have hl := Real.log_le_sub_one_of_pos hy
    rw [Real.log_div (ne_of_gt (by positivity)) (ne_of_gt h),
      Real.log_mul (ne_of_gt hq') (ne_of_gt hPQ)] at hl
    have h2 : p * (Real.log q + Real.log (P / Q) - Real.log p) ≤ q * (P / Q) - p := by
      calc _ ≤ p * (q * (P / Q) / p - 1) := mul_le_mul_of_nonneg_left hl h.le
        _ = _ := by field_simp
    have e : p * (Real.log q + Real.log (P / Q) - Real.log p) =
        p * Real.log q + p * Real.log (P / Q) - p * Real.log p := by ring
    linarith
lemma logsum {κ : Type} (s : Finset κ) (p q : κ → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hac : ∀ a, q a = 0 → p a = 0) :
    (∑ a ∈ s, p a) * Real.log ((∑ a ∈ s, p a) / (∑ a ∈ s, q a)) ≤
      ∑ a ∈ s, (p a * Real.log (p a) - p a * Real.log (q a)) := by
  rcases (Finset.sum_nonneg fun a (_ : a ∈ s) => hp a).eq_or_lt with h | h
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun a (_ : a ∈ s) => hp a).1 h.symm
    rw [← h, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun a ha => by rw [hz a ha]; simp).symm
  · obtain ⟨a, ha, hpa⟩ : ∃ a ∈ s, 0 < p a := by
      by_contra hc
      push Not at hc
      have : ∑ a ∈ s, p a ≤ 0 := Finset.sum_nonpos hc
      linarith
    have hqa : 0 < q a := lt_of_le_of_ne (hq a) (fun h' => (ne_of_gt hpa) (hac a h'.symm))
    have hQ : 0 < ∑ a ∈ s, q a :=
      lt_of_lt_of_le hqa (Finset.single_le_sum (fun b _ => hq b) ha)
    have hsum := Finset.sum_le_sum fun b (_ : b ∈ s) =>
      gibbs_term (P := ∑ a ∈ s, p a) (Q := ∑ a ∈ s, q a) (hp b) (hq b) (hac b) h hQ
    have e : ∑ b ∈ s, (p b * Real.log ((∑ a ∈ s, p a) / (∑ a ∈ s, q a)) + p b -
        q b * ((∑ a ∈ s, p a) / (∑ a ∈ s, q a))) =
        (∑ a ∈ s, p a) * Real.log ((∑ a ∈ s, p a) / (∑ a ∈ s, q a)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      field_simp
      ring
    linarith
lemma pinsker_fin {κ : Type} [Fintype κ] (p q : κ → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) (hac : ∀ a, q a = 0 → p a = 0) :
    (∑ a, |p a - q a|) ^ 2 ≤ 2 * ∑ a, (p a * Real.log (p a) - p a * Real.log (q a)) := by
  classical
  set A := Finset.univ.filter (fun a => q a ≤ p a) with hA
  set B := Finset.univ.filter (fun a => ¬ q a ≤ p a) with hB
  set P := ∑ a ∈ A, p a with hPdef
  set Q := ∑ a ∈ A, q a with hQdef
  have hPc : ∑ a ∈ B, p a = 1 - P := by
    rw [← hp1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => q a ≤ p a)]; ring
  have hQc : ∑ a ∈ B, q a = 1 - Q := by
    rw [← hq1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => q a ≤ p a)]; ring
  have habs : ∑ a, |p a - q a| = 2 * (P - Q) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => q a ≤ p a)]
    have e1 : ∑ a ∈ A, |p a - q a| = ∑ a ∈ A, (p a - q a) :=
      Finset.sum_congr rfl fun a ha => abs_of_nonneg (by
        have := (Finset.mem_filter.1 ha).2; linarith)
    have e2 : ∑ a ∈ B, |p a - q a| = ∑ a ∈ B, (q a - p a) :=
      Finset.sum_congr rfl fun a ha => by
        have := (Finset.mem_filter.1 ha).2
        rw [abs_of_neg (by push Not at this; linarith)]; ring
    rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hPc, hQc]; ring
  have hKL0 : 0 ≤ ∑ a, (p a * Real.log (p a) - p a * Real.log (q a)) := by
    have := logsum Finset.univ p q hp hq hac
    rwa [hp1, hq1, div_one, Real.log_one, mul_zero] at this
  have hsplit : ∑ a, (p a * Real.log (p a) - p a * Real.log (q a)) =
      ∑ a ∈ A, (p a * Real.log (p a) - p a * Real.log (q a)) +
        ∑ a ∈ B, (p a * Real.log (p a) - p a * Real.log (q a)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => q a ≤ p a) _).symm
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun a _ => hp a
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => hq a
  have hP1 : 0 ≤ 1 - P := hPc ▸ Finset.sum_nonneg fun a _ => hp a
  have hQ1 : 0 ≤ 1 - Q := hQc ▸ Finset.sum_nonneg fun a _ => hq a
  rw [habs]
  by_cases hQz : Q = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun a (_ : a ∈ A) => hq a).1 hQz
    have hPz : P = 0 := Finset.sum_eq_zero fun a ha => hac a (hz a ha)
    rw [hPz, hQz]; nlinarith
  by_cases hQo : 1 - Q = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun a (_ : a ∈ B) => hq a).1 (hQc.trans hQo)
    have hPz : 1 - P = 0 := hPc ▸ Finset.sum_eq_zero fun a ha => hac a (hz a ha)
    have : P - Q = 0 := by linarith
    rw [this]; nlinarith
  have hQpos : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hQz)
  have hQlt : Q < 1 := by
    have := lt_of_le_of_ne hQ1 (Ne.symm hQo); linarith
  have h1 := logsum A p q hp hq hac
  have h2 := logsum B p q hp hq hac
  rw [hPc, hQc] at h2
  have hb := BanditAlgorithm.bernoulli_relative_entropy_pinsker P Q ⟨hP0, by linarith⟩ ⟨hQpos, hQlt⟩
  unfold BanditAlgorithm.bernoulliRelativeEntropy at hb
  rw [hsplit]
  nlinarith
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
lemma eq9_pt {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (x : Fin k → ι → ℝ) (f : (ι → ℝ) → ι → ℝ) (α : ℝ) (hα0 : 0 < α)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (i : Fin k) :
    nnorm (x i - xbar P x s i) ≤
      (1 - s) / s * ∑ j, geo P s i j * ∑ a, P j a *
        (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) := by
  have h1 : ∀ j, (∑ a, P j a • (α • (f (x a) - x a)) +
      (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) = x j - ∑ a, P j a • x a := by
    intro j
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  have key : x i - xbar P x s i = ((1 - s) / s) • ∑ j, geo P s i j •
      (∑ a, P j a • (α • (f (x a) - x a)) + (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) := by
    simp only [h1]
    rw [resolvent_vec P hP s hs0 hs1 x i, smul_smul]
    have : (1 - s) / s * (s / (1 - s)) = 1 := by
      have : (1 - s) ≠ 0 := by linarith
      field_simp
    rw [this, one_smul]
    rfl
  have hc : 0 ≤ (1 - s) / s := div_nonneg (by linarith) hs0.le
  rw [key, nnorm_smul, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (nnorm_wsum_le _ (geo_nonneg P hP s hs0 hs1.le i) _).trans
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (geo_nonneg P hP s hs0 hs1.le i j))
  calc nnorm (∑ a, P j a • (α • (f (x a) - x a)) +
        (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))))
      ≤ nnorm (∑ a, P j a • (α • (f (x a) - x a))) +
        nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) := nnorm_add_le _ _
    _ ≤ ∑ a, P j a * nnorm (α • (f (x a) - x a)) +
        nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) :=
          add_le_add_left (nnorm_wsum_le _ (hP.1 j) _) _
    _ = _ := by
      simp only [nnorm_smul, abs_of_pos hα0, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hP.2 j, one_mul]
theorem eq9 {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ) (x : Fin k → ι → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ι → ℝ) 1) (f : (ι → ℝ) → ι → ℝ)
    (hf : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, f y ∈ Set.Icc (0 : ι → ℝ) 1) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (η : ℝ)
    (hη : ∑ j, μ j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) ≤ η) :
    (∀ s : ℝ, 0 < s → s < 1 →
      ∑ i, μ i * nnorm (x i - xbar P x s i) ≤
        (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ∧
      (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ≤
        (α + η) / s) ∧
    (∀ s : ℝ, 0 < s → s ≤ 1 →
      ∑ i, μ i * nnorm (x i - xbar P x s i) ≤ (α + η) / s ∧
      condVar P μ x s ≤ ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 ∧
      ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 =
        2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c ∧
      2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c =
        2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c ∧
      2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c ≤
        2 * ∑ i, μ i * nnorm (x i - xbar P x s i) ∧
      condVar P μ x s ≤ 2 * (α + η) / s) := by
  have hη0 : 0 ≤ η := le_trans (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hμ.1 j) (nnorm_nonneg' _)) hη
  have part1 : ∀ s : ℝ, 0 < s → s < 1 →
      ∑ i, μ i * nnorm (x i - xbar P x s i) ≤
        (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ∧
      (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ≤
        (α + η) / s := by
    intro s hs0 hs1
    constructor
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (eq9_pt P hP x f α hα0 s hs0 hs1 i) (hμ.1 i)
    · rw [stat_swap μ (geo P s) (geo_stat P hP s hs0 hs1.le μ hμ)]
      have hZ : ∀ j, ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ≤
          α + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) := by
        intro j
        calc _ ≤ ∑ a, P j a * (α + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by
                have := nnorm_le_one_of_Icc (hf (x a) (hx a)) (hx a)
                nlinarith) (hP.1 j a)
          _ = _ := by rw [← Finset.sum_mul, hP.2 j, one_mul]
      have hsum : ∑ j, μ j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ≤
          α + η := by
        calc _ ≤ ∑ j, μ j * (α + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hZ j) (hμ.1 j)
          _ = α * ∑ j, μ j + ∑ j, μ j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ ≤ α + η := by rw [hμ.2.1, mul_one]; linarith
      calc (1 - s) / s * _ ≤ (1 - s) / s * (α + η) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg (by linarith) hs0.le)
        _ ≤ (α + η) / s := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs0]
            nlinarith
  refine ⟨part1, ?_⟩
  intro s hs0 hs1
  set D : ℝ := (Fintype.card ι : ℝ) with hD
  have hrow := geo_rowsum P hP s hs0 hs1
  have hstat := geo_stat P hP s hs0 hs1 μ hμ
  have c1 : ∑ i, μ i * nnorm (x i - xbar P x s i) ≤ (α + η) / s := by
    rcases hs1.lt_or_eq with h | h
    · exact (part1 s hs0 h).1.trans (part1 s hs0 h).2
    · subst h
      simp only [geo_one_xbar P hP x, sub_self, nnorm_zero', mul_zero, Finset.sum_const_zero]
      positivity
  have c2 : condVar P μ x s ≤ ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (mean_min (fun j => geo P s i j) (hrow i) x (x i)) (hμ.1 i)
  have c3 : ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 =
      2 / D * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c := by
    set Sq : Fin k → ℝ := fun j => ∑ c, x j c ^ 2 with hSq
    have hpt : ∀ i j, nnorm (x j - x i) ^ 2 =
        2 / D * ∑ c, (x i c - x j c) * x i c + (1 / D) * (Sq j - Sq i) := by
      intro i j
      rw [nnorm_sq, hSq]
      show (1 / D) * ∑ c, (x j - x i) c ^ 2 = _
      simp only [Pi.sub_apply]
      rw [show 2 / D = 1 / D * 2 by ring, mul_assoc, ← mul_add]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hB : ∀ i, ∑ j, geo P s i j * ((1 / D) * (Sq j - Sq i)) =
        (1 / D) * ∑ j, geo P s i j * Sq j - (1 / D) * Sq i := by
      intro i
      have e : ∀ j, geo P s i j * ((1 / D) * (Sq j - Sq i)) =
          (1 / D) * (geo P s i j * Sq j) - ((1 / D) * Sq i) * geo P s i j := fun j => by ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i, mul_one]
    have hBsum : ∑ i, μ i * ∑ j, geo P s i j * ((1 / D) * (Sq j - Sq i)) = 0 := by
      simp only [hB]
      have e : ∀ i, μ i * ((1 / D) * ∑ j, geo P s i j * Sq j - (1 / D) * Sq i) =
          (1 / D) * (μ i * ∑ j, geo P s i j * Sq j) - (1 / D) * (μ i * Sq i) := fun i => by ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [stat_swap μ (geo P s) hstat Sq]
      ring
    calc ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2
        = ∑ i, μ i * ∑ j, geo P s i j * (2 / D * ∑ c, (x i c - x j c) * x i c) +
          ∑ i, μ i * ∑ j, geo P s i j * ((1 / D) * (Sq j - Sq i)) := by
          simp only [hpt, mul_add, Finset.sum_add_distrib]
      _ = 2 / D * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c := by
          rw [hBsum, add_zero]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun c _ => by ring
  have c4 : 2 / D * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c =
      2 / D * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c := by
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hxb : ∀ c, xbar P x s i c = ∑ j, geo P s i j * x j c := fun c => by
      simp [xbar, Finset.sum_apply]
    simp only [hxb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : ∀ j, geo P s i j * ((x i c - x j c) * x i c) =
        (x i c * x i c) * geo P s i j - x i c * (geo P s i j * x j c) := fun j => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i]
    ring
  have c5 : 2 / D * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c ≤
      2 * ∑ i, μ i * nnorm (x i - xbar P x s i) := by
    have e : 2 / D * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c =
        2 * ∑ i, μ i * ((1 / D) * ∑ c, (x i - xbar P x s i) c * x i c) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 i)
    calc _ ≤ nnorm (x i - xbar P x s i) * nnorm (x i) := ndot_le _ _
      _ ≤ nnorm (x i - xbar P x s i) * 1 :=
          mul_le_mul_of_nonneg_left (nnorm_le_one_of_Icc' (hx i)) (nnorm_nonneg' _)
      _ = _ := mul_one _
  refine ⟨c1, c2, c3, c4, c5, ?_⟩
  calc condVar P μ x s ≤ _ := c2
    _ = _ := c3
    _ = _ := c4
    _ ≤ _ := c5
    _ ≤ 2 * ((α + η) / s) := by linarith
    _ = 2 * (α + η) / s := by ring
end CEPolytopeHard.FB
namespace CEPolytopeHard.FB
open CEPolytopeHard
lemma condVar_eq {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ) (x : Fin k → ι → ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    condVar P μ x s = ∑ j, μ j * nnorm (x j) ^ 2 - ∑ i, μ i * nnorm (xbar P x s i) ^ 2 := by
  have h : ∀ i, ∑ j, geo P s i j * nnorm (x j - xbar P x s i) ^ 2 =
      ∑ j, geo P s i j * nnorm (x j) ^ 2 - nnorm (xbar P x s i) ^ 2 := by
    intro i
    have := wvar_vec (fun j => geo P s i j) (geo_rowsum P hP s hs0 hs1 i) x 0
    simp only [sub_zero] at this
    rw [this]
    simp only [xbar]
    ring
  unfold condVar
  simp only [h, mul_sub, Finset.sum_sub_distrib]
  rw [stat_swap μ (geo P s) (geo_stat P hP s hs0 hs1 μ hμ) (fun j => nnorm (x j) ^ 2)]
noncomputable def Kts {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (t s : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (t / s) • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 - t / s) • (P * geo P t)
lemma Kts_apply {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (t s : ℝ) (i j : Fin k) :
    Kts P t s i j = t / s * (if i = j then 1 else 0) + (1 - t / s) * ∑ a, P i a * geo P t a j := by
  simp [Kts, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply]
lemma Kts_facts {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (μ : Fin k → ℝ)
    (hμ : IsStationary P μ) (t s : ℝ) (ht : 0 < t) (hts : t < s) (hs : s ≤ 1) :
    (∀ i j, 0 ≤ Kts P t s i j) ∧ (∀ i, ∑ j, Kts P t s i j = 1) ∧
    (∀ j, ∑ i, μ i * Kts P t s i j = μ j) ∧ geo P t = Kts P t s * geo P s := by
  have hs0 : 0 < s := ht.trans hts
  have ht1 : t ≤ 1 := hts.le.trans hs
  have hq0 : 0 ≤ t / s := div_nonneg ht.le hs0.le
  have hq1 : 0 ≤ 1 - t / s := by
    rw [sub_nonneg, div_le_one hs0]; exact hts.le
  have hPG : ∀ i j, 0 ≤ ∑ a, P i a * geo P t a j := fun i j =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hP.1 i a) (geo_nonneg P hP t ht ht1 a j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [Kts_apply]
    have : 0 ≤ t / s * (if i = j then (1:ℝ) else 0) := mul_nonneg hq0 (by split_ifs <;> norm_num)
    exact add_nonneg this (mul_nonneg hq1 (hPG i j))
  · intro i
    simp only [Kts_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    have : ∑ j, ∑ a, P i a * geo P t a j = 1 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, geo_rowsum P hP t ht ht1, mul_one]
      exact hP.2 i
    rw [this]; ring
  · intro j
    simp only [Kts_apply, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ i, μ i * (t / s * (if i = j then 1 else 0)) = t / s * μ j := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have e2 : ∑ i, μ i * ((1 - t / s) * ∑ a, P i a * geo P t a j) = (1 - t / s) * μ j := by
      have := stat_swap μ P hμ.2.2 (fun a => geo P t a j)
      rw [geo_stat P hP t ht ht1 μ hμ j] at this
      rw [← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]; ring
  · obtain ⟨-, hGAt, -, hcommt, -⟩ := Red.geo_basic P hP t ht ht1
    obtain ⟨-, -, hAGs, -⟩ := Red.geo_basic P hP s hs0 hs
    have e1 : geo P t - (1 - t) • (P * geo P t) = t • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      rw [← hGAt, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hcommt]
    have h1 : geo P t * (1 - (1 - s) • P) = s • Kts P t s := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hcommt]
      calc geo P t - (1 - s) • (P * geo P t)
          = (geo P t - (1 - t) • (P * geo P t)) + ((1 - t) - (1 - s)) • (P * geo P t) := by
            module
        _ = t • (1 : Matrix (Fin k) (Fin k) ℝ) + (s - t) • (P * geo P t) := by
            rw [e1]; congr 2; ring
        _ = s • Kts P t s := by
            simp only [Kts, smul_add, smul_smul]
            congr 2
            · field_simp
            · field_simp
    have h2 : s • geo P t = s • (Kts P t s * geo P s) := by
      calc s • geo P t = geo P t * (s • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
        _ = geo P t * ((1 - (1 - s) • P) * geo P s) := by rw [hAGs]
        _ = (geo P t * (1 - (1 - s) • P)) * geo P s := by rw [Matrix.mul_assoc]
        _ = (s • Kts P t s) * geo P s := by rw [h1]
        _ = s • (Kts P t s * geo P s) := by rw [Matrix.smul_mul]
    exact smul_right_injective _ (ne_of_gt hs0) h2
theorem veb {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ) (x : Fin k → ι → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ι → ℝ) 1) (t s : ℝ) (ht : 0 < t) (hts : t < s) (hs : s ≤ 1) :
    condVar P μ x t - condVar P μ x s ≤ 2 * (hEnt P μ t - hEnt P μ s) := by
  have hs0 : 0 < s := ht.trans hts
  have ht1 : t ≤ 1 := hts.le.trans hs
  obtain ⟨hK0, hK1, hKμ, hK4⟩ := Kts_facts P hP μ hμ t s ht hts hs
  set K := Kts P t s with hKdef
  have hKe : ∀ i a, geo P t i a = ∑ b, K i b * geo P s b a := fun i a => by
    rw [hK4, Matrix.mul_apply]
  have hxb : ∀ i, ∑ a, K i a • xbar P x s a = xbar P x t i := by
    intro i
    funext c
    simp only [xbar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hKe, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have hV : condVar P μ x t - condVar P μ x s =
      ∑ i, μ i * ∑ j, K i j * nnorm (xbar P x s j - xbar P x t i) ^ 2 := by
    rw [condVar_eq P hP μ hμ x t ht ht1, condVar_eq P hP μ hμ x s hs0 hs]
    have h : ∀ i, ∑ j, K i j * nnorm (xbar P x s j - xbar P x t i) ^ 2 =
        ∑ j, K i j * nnorm (xbar P x s j) ^ 2 - nnorm (xbar P x t i) ^ 2 := by
      intro i
      have := wvar_vec (fun j => K i j) (hK1 i) (xbar P x s) 0
      simp only [sub_zero, hxb i] at this
      rw [this]; ring
    simp only [h, mul_sub, Finset.sum_sub_distrib]
    rw [stat_swap μ K hKμ (fun j => nnorm (xbar P x s j) ^ 2)]
    ring
  set KL : Fin k → Fin k → ℝ := fun i j => ∑ a, (geo P s j a * Real.log (geo P s j a) -
      geo P s j a * Real.log (geo P t i a)) with hKL
  have hent : ∑ i, μ i * ∑ j, K i j * KL i j = hEnt P μ t - hEnt P μ s := by
    have hA : ∀ i, ∑ j, K i j * KL i j =
        ∑ j, K i j * ∑ a, geo P s j a * Real.log (geo P s j a) -
          ∑ a, geo P t i a * Real.log (geo P t i a) := by
      intro i
      simp only [hKL, Finset.sum_sub_distrib, mul_sub]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hKe i a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [hA, mul_sub, Finset.sum_sub_distrib]
    rw [stat_swap μ K hKμ (fun j => ∑ a, geo P s j a * Real.log (geo P s j a))]
    unfold hEnt
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, mul_neg]
    ring
  have hpt : ∀ i j, K i j * nnorm (xbar P x s j - xbar P x t i) ^ 2 ≤ K i j * (2 * KL i j) := by
    intro i j
    rcases (hK0 i j).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    apply mul_le_mul_of_nonneg_left _ (hK0 i j)
    have hdiff : xbar P x s j - xbar P x t i = ∑ a, (geo P s j a - geo P t i a) • x a := by
      funext c
      simp only [xbar, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib]
    have hn : nnorm (xbar P x s j - xbar P x t i) ≤ ∑ a, |geo P s j a - geo P t i a| := by
      rw [hdiff]
      refine (nnorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [nnorm_smul]
      calc |geo P s j a - geo P t i a| * nnorm (x a) ≤ |geo P s j a - geo P t i a| * 1 :=
            mul_le_mul_of_nonneg_left (nnorm_le_one_of_Icc' (hx a)) (abs_nonneg _)
        _ = _ := mul_one _
    have hac : ∀ a, geo P t i a = 0 → geo P s j a = 0 := by
      intro a h
      have hle : K i j * geo P s j a ≤ geo P t i a := by
        rw [hKe i a]
        exact Finset.single_le_sum (f := fun b => K i b * geo P s b a)
          (fun b _ => mul_nonneg (hK0 i b) (geo_nonneg P hP s hs0 hs b a)) (Finset.mem_univ j)
      rw [h] at hle
      have h0 := geo_nonneg P hP s hs0 hs j a
      by_contra hne
      have : 0 < K i j * geo P s j a := mul_pos hpos (lt_of_le_of_ne h0 (Ne.symm hne))
      linarith
    have hP' := pinsker_fin (fun a => geo P s j a) (fun a => geo P t i a)
      (geo_nonneg P hP s hs0 hs j) (geo_nonneg P hP t ht ht1 i)
      (geo_rowsum P hP s hs0 hs j) (geo_rowsum P hP t ht ht1 i) hac
    calc nnorm (xbar P x s j - xbar P x t i) ^ 2 ≤ (∑ a, |geo P s j a - geo P t i a|) ^ 2 :=
          pow_le_pow_left₀ (nnorm_nonneg' _) hn 2
      _ ≤ _ := hP'
  rw [hV]
  calc ∑ i, μ i * ∑ j, K i j * nnorm (xbar P x s j - xbar P x t i) ^ 2
      ≤ ∑ i, μ i * ∑ j, K i j * (2 * KL i j) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => hpt i j) (hμ.1 i)
    _ = 2 * ∑ i, μ i * ∑ j, K i j * KL i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hent]
end CEPolytopeHard.FB
namespace CEPolytopeHard.FB
open CEPolytopeHard
lemma eq11_pt {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (x : Fin k → ι → ℝ) (f : (ι → ℝ) → ι → ℝ) (α : ℝ) (hα0 : 0 < α)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (i : Fin k) :
    nnorm (∑ j, geo P t i j • (f (x j) - x j)) ≤
        2 * t / α * nnorm (x i - xbar P x t i) +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) +
          2 * t * (nnorm (f (x i) - x i) + ∑ j, geo P t i j * nnorm (f (x j) - x j)) := by
  have htl : t < 1 := by linarith
  have hG0 := geo_nonneg P hP t ht0 htl.le i
  set Δ : Fin k → ι → ℝ := fun j => f (x j) - x j with hΔ
  set c := t / (1 - t) with hc
  have hc0 : 0 ≤ c := div_nonneg ht0.le (by linarith)
  have hc2 : c ≤ 2 * t := by
    rw [hc, div_le_iff₀ (by linarith)]; nlinarith
  set A := ∑ j, geo P t i j • Δ j with hA
  have hy := resolvent_vec P hP t ht0 htl (fun j => x j + α • Δ j) i
  have he : ∀ j, x j - ∑ a, P j a • (x a + α • (f (x a) - x a)) =
      ((x j + α • Δ j) - ∑ a, P j a • (x a + α • Δ a)) - α • Δ j := by
    intro j; simp only [hΔ]; abel
  have hE : ∑ j, geo P t i j • (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) =
      c • ((x i + α • Δ i) - ∑ j, geo P t i j • (x j + α • Δ j)) - α • A := by
    have h2 : ∑ j, geo P t i j • (((x j + α • Δ j) - ∑ a, P j a • (x a + α • Δ a)) - α • Δ j) =
        ∑ j, geo P t i j • ((x j + α • Δ j) - ∑ a, P j a • (x a + α • Δ a)) - α • A := by
      rw [hA, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_sub, smul_smul, smul_smul, mul_comm]
    beta_reduce at hy
    rw [Finset.sum_congr rfl fun j _ => congrArg (geo P t i j • ·) (he j), h2, hy]
  have hyi : (x i + α • Δ i) - ∑ j, geo P t i j • (x j + α • Δ j) =
      (x i - xbar P x t i) + α • (Δ i - A) := by
    simp only [xbar, hA, smul_add, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, smul_smul]
    have : ∀ j, geo P t i j * α = α * geo P t i j := fun j => mul_comm _ _
    simp only [this]
    abel
  rw [hyi] at hE
  have hαA : α • A = c • (x i - xbar P x t i) -
      ∑ j, geo P t i j • (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) + (c * α) • (Δ i - A) := by
    rw [hE]; module
  have hnA : nnorm A ≤ ∑ j, geo P t i j * nnorm (Δ j) := nnorm_wsum_le _ hG0 _
  have hnD : nnorm (Δ i - A) ≤ nnorm (Δ i) + ∑ j, geo P t i j * nnorm (Δ j) :=
    (nnorm_sub_le _ _).trans (by linarith)
  have hmain : α * nnorm A ≤ c * nnorm (x i - xbar P x t i) +
      ∑ j, geo P t i j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) +
      c * α * (nnorm (Δ i) + ∑ j, geo P t i j * nnorm (Δ j)) := by
    have h1 : α * nnorm A = nnorm (α • A) := by rw [nnorm_smul, abs_of_pos hα0]
    rw [h1, hαA]
    calc _ ≤ nnorm (c • (x i - xbar P x t i) -
          ∑ j, geo P t i j • (x j - ∑ a, P j a • (x a + α • (f (x a) - x a)))) +
          nnorm ((c * α) • (Δ i - A)) := nnorm_add_le _ _
      _ ≤ (nnorm (c • (x i - xbar P x t i)) +
          nnorm (∑ j, geo P t i j • (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))))) +
          nnorm ((c * α) • (Δ i - A)) := add_le_add_left (nnorm_sub_le _ _) _
      _ ≤ _ := by
          rw [nnorm_smul, nnorm_smul, abs_of_nonneg hc0, abs_of_nonneg (mul_nonneg hc0 hα0.le)]
          have := nnorm_wsum_le _ hG0
            (fun j => x j - ∑ a, P j a • (x a + α • (f (x a) - x a)))
          have := mul_le_mul_of_nonneg_left hnD (mul_nonneg hc0 hα0.le)
          linarith
  have hX0 := nnorm_nonneg' (x i - xbar P x t i)
  have hS0 : 0 ≤ ∑ j, geo P t i j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hG0 j) (nnorm_nonneg' _)
  have hT0 : 0 ≤ nnorm (Δ i) + ∑ j, geo P t i j * nnorm (Δ j) :=
    add_nonneg (nnorm_nonneg' _) (Finset.sum_nonneg fun j _ => mul_nonneg (hG0 j) (nnorm_nonneg' _))
  have hdiv : nnorm A ≤ c / α * nnorm (x i - xbar P x t i) +
      1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) +
      c * (nnorm (Δ i) + ∑ j, geo P t i j * nnorm (Δ j)) := by
    rw [← mul_le_mul_iff_of_pos_left hα0]
    have e : α * (c / α * nnorm (x i - xbar P x t i) +
      1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) +
      c * (nnorm (Δ i) + ∑ j, geo P t i j * nnorm (Δ j))) = c * nnorm (x i - xbar P x t i) +
      ∑ j, geo P t i j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) +
      c * α * (nnorm (Δ i) + ∑ j, geo P t i j * nnorm (Δ j)) := by
      field_simp
    rw [e]; exact hmain
  refine hdiv.trans ?_
  have h1 : c / α * nnorm (x i - xbar P x t i) ≤ 2 * t / α * nnorm (x i - xbar P x t i) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc2 hα0.le) hX0
  have h2 : c * (nnorm (Δ i) + ∑ j, geo P t i j * nnorm (Δ j)) ≤
      2 * t * (nnorm (Δ i) + ∑ j, geo P t i j * nnorm (Δ j)) := mul_le_mul_of_nonneg_right hc2 hT0
  simp only [hΔ] at h2 ⊢
  linarith
theorem eq11 {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ) (x : Fin k → ι → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ι → ℝ) 1) (f : (ι → ℝ) → ι → ℝ)
    (hf : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, f y ∈ Set.Icc (0 : ι → ℝ) 1) (L : ℝ) (hL : 1 ≤ L)
    (hlip : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, ∀ z ∈ Set.Icc (0 : ι → ℝ) 1,
      nnorm (f y - f z) ≤ L * nnorm (y - z))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (η : ℝ)
    (hη : ∑ j, μ j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) ≤ η)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    (∀ i, nnorm (∑ j, geo P t i j • (f (x j) - x j)) ≤
        2 * t / α * nnorm (x i - xbar P x t i) +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) +
          2 * t * (nnorm (f (x i) - x i) + ∑ j, geo P t i j * nnorm (f (x j) - x j)) ∧
      2 * t / α * nnorm (x i - xbar P x t i) +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) +
          2 * t * (nnorm (f (x i) - x i) + ∑ j, geo P t i j * nnorm (f (x j) - x j)) ≤
        8 * t / α +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ∧
    ∑ i, μ i * nnorm (∑ j, geo P t i j • (f (x j) - x j)) ≤ (8 * t + η) / α ∧
    ∑ i, μ i * nnorm (f (x i) - x i) ≤
      (8 * t + η) / α + 2 * L * Real.sqrt (condVar P μ x t) ∧
    ∀ s r : ℝ, t < s → s ≤ 1 → 0 < r → hEnt P μ t - hEnt P μ s ≤ Real.log k / r →
      (8 * t + η) / α + 2 * L * Real.sqrt (condVar P μ x t) ≤
        (8 * t + η) / α + 2 * L * Real.sqrt (2 * Real.log k / r + 2 * (α + η) / s) := by
  have htl : t ≤ 1 := by linarith
  have hG0 := geo_nonneg P hP t ht0 htl
  have hrow := geo_rowsum P hP t ht0 htl
  have hstat := geo_stat P hP t ht0 htl μ hμ
  have p1 : ∀ i, nnorm (∑ j, geo P t i j • (f (x j) - x j)) ≤
        2 * t / α * nnorm (x i - xbar P x t i) +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) +
          2 * t * (nnorm (f (x i) - x i) + ∑ j, geo P t i j * nnorm (f (x j) - x j)) ∧
      2 * t / α * nnorm (x i - xbar P x t i) +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) +
          2 * t * (nnorm (f (x i) - x i) + ∑ j, geo P t i j * nnorm (f (x j) - x j)) ≤
        8 * t / α +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) := by
    intro i
    refine ⟨eq11_pt P hP x f α hα0 t ht0 ht1 i, ?_⟩
    have hX : nnorm (x i - xbar P x t i) ≤ 1 :=
      nnorm_le_one_of_Icc (hx i) (xbar_mem P hP t ht0 htl x hx i)
    have hD : ∀ j, nnorm (f (x j) - x j) ≤ 1 := fun j => nnorm_le_one_of_Icc (hf _ (hx j)) (hx j)
    have hDs : ∑ j, geo P t i j * nnorm (f (x j) - x j) ≤ 1 := by
      calc _ ≤ ∑ j, geo P t i j * 1 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hD j) (hG0 i j)
        _ = 1 := by simp only [mul_one]; exact hrow i
    have h1 : 2 * t / α * nnorm (x i - xbar P x t i) ≤ 2 * t / α :=
      mul_le_of_le_one_right (by positivity) hX
    have h2 : 2 * t * (nnorm (f (x i) - x i) + ∑ j, geo P t i j * nnorm (f (x j) - x j)) ≤
        2 * t * 2 := mul_le_mul_of_nonneg_left (by linarith [hD i]) (by linarith)
    have h3 : 4 * t ≤ 4 * t / α := by
      rw [le_div_iff₀ hα0]; nlinarith
    have h4 : 2 * t / α + 4 * t / α = 6 * t / α := by ring
    have h5 : 6 * t / α ≤ 8 * t / α := div_le_div_of_nonneg_right (by linarith) hα0.le
    linarith
  have p2 : ∑ i, μ i * nnorm (∑ j, geo P t i j • (f (x j) - x j)) ≤ (8 * t + η) / α := by
    calc _ ≤ ∑ i, μ i * (8 * t / α +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((p1 i).1.trans (p1 i).2) (hμ.1 i)
      _ = 8 * t / α * ∑ i, μ i + 1 / α * ∑ i, μ i * ∑ j, geo P t i j *
            nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (8 * t + η) / α := by
          rw [hμ.2.1, stat_swap μ (geo P t) hstat, mul_one]
          have := mul_le_mul_of_nonneg_left hη (show 0 ≤ 1 / α by positivity)
          have e : (8 * t + η) / α = 8 * t / α + 1 / α * η := by ring
          linarith
  have p3pt : ∀ i, ∑ j, geo P t i j * nnorm (f (x j) - x j) ≤
      nnorm (∑ j, geo P t i j • (f (x j) - x j)) +
        2 * L * Real.sqrt (∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2) := by
    intro i
    set Δ : Fin k → ι → ℝ := fun j => f (x j) - x j with hΔ
    set A := ∑ j, geo P t i j • Δ j with hA
    have hxb := xbar_mem P hP t ht0 htl x hx i
    have hJ := wjensen (fun j => geo P t i j) (hG0 i) (hrow i) (fun j => nnorm (Δ j))
    have hW := wvar_vec (fun j => geo P t i j) (hrow i) Δ 0
    simp only [sub_zero] at hW
    have hM := mean_min (fun j => geo P t i j) (hrow i) Δ (f (xbar P x t i) - xbar P x t i)
    have hlj : ∀ j, nnorm (Δ j - (f (xbar P x t i) - xbar P x t i)) ^ 2 ≤
        (2 * L) ^ 2 * nnorm (x j - xbar P x t i) ^ 2 := by
      intro j
      have e : Δ j - (f (xbar P x t i) - xbar P x t i) =
          (f (x j) - f (xbar P x t i)) - (x j - xbar P x t i) := by simp only [hΔ]; abel
      have hb : nnorm (Δ j - (f (xbar P x t i) - xbar P x t i)) ≤
          2 * L * nnorm (x j - xbar P x t i) := by
        rw [e]
        have h1 := nnorm_sub_le (f (x j) - f (xbar P x t i)) (x j - xbar P x t i)
        have h2 := hlip _ (hx j) _ hxb
        have h3 := nnorm_nonneg' (x j - xbar P x t i)
        nlinarith
      rw [← mul_pow]
      exact pow_le_pow_left₀ (nnorm_nonneg' _) hb 2
    have hsq : ∑ j, geo P t i j * nnorm (Δ j) ^ 2 ≤
        nnorm A ^ 2 + (2 * L) ^ 2 * ∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2 := by
      rw [hW]
      have : ∑ j, geo P t i j * nnorm (Δ j - (f (xbar P x t i) - xbar P x t i)) ^ 2 ≤
          (2 * L) ^ 2 * ∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_left (hlj j) (hG0 i j)
          linarith
      linarith
    have hV0 : 0 ≤ ∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hG0 i j) (sq_nonneg _)
    calc ∑ j, geo P t i j * nnorm (Δ j) ≤ Real.sqrt (∑ j, geo P t i j * nnorm (Δ j) ^ 2) := hJ
      _ ≤ Real.sqrt (nnorm A ^ 2 + (2 * L) ^ 2 *
            ∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2) := Real.sqrt_le_sqrt hsq
      _ ≤ Real.sqrt (nnorm A ^ 2) + Real.sqrt ((2 * L) ^ 2 *
            ∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2) :=
          sqrt_add_le' (sq_nonneg _) (mul_nonneg (sq_nonneg _) hV0)
      _ = nnorm A + 2 * L * Real.sqrt (∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2) := by
          rw [Real.sqrt_sq (nnorm_nonneg' _), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (by linarith)]
  have p3 : ∑ i, μ i * nnorm (f (x i) - x i) ≤
      (8 * t + η) / α + 2 * L * Real.sqrt (condVar P μ x t) := by
    rw [← stat_swap μ (geo P t) hstat (fun j => nnorm (f (x j) - x j))]
    have hJ := wjensen μ hμ.1 hμ.2.1
      (fun i => Real.sqrt (∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2))
    have hsq : ∀ i, Real.sqrt (∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2) ^ 2 =
        ∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2 := fun i =>
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hG0 i j) (sq_nonneg _))
    simp only [hsq] at hJ
    calc ∑ i, μ i * ∑ j, geo P t i j * nnorm (f (x j) - x j)
        ≤ ∑ i, μ i * (nnorm (∑ j, geo P t i j • (f (x j) - x j)) +
          2 * L * Real.sqrt (∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (p3pt i) (hμ.1 i)
      _ = ∑ i, μ i * nnorm (∑ j, geo P t i j • (f (x j) - x j)) +
          2 * L * ∑ i, μ i * Real.sqrt (∑ j, geo P t i j * nnorm (x j - xbar P x t i) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (8 * t + η) / α + 2 * L * Real.sqrt (condVar P μ x t) := by
          have := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2 * L by linarith)
          unfold condVar
          linarith
  refine ⟨p1, p2, p3, ?_⟩
  intro s r hts hs1 hr hh
  have hV := veb P hP μ hμ x hx t s ht0 hts hs1
  have hVs := ((eq9 P hP μ hμ x hx f hf α hα0 hα1 η hη).2 s (ht0.trans hts) hs1).2.2.2.2.2
  have hle : condVar P μ x t ≤ 2 * Real.log k / r + 2 * (α + η) / s := by
    have : 2 * (hEnt P μ t - hEnt P μ s) ≤ 2 * (Real.log k / r) := by linarith
    have e : 2 * (Real.log k / r) = 2 * Real.log k / r := by ring
    linarith
  have := Real.sqrt_le_sqrt hle
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * L by linarith)
  linarith
end CEPolytopeHard.FB
open CEPolytopeHard
theorem solution {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ) (x : Fin k → ι → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ι → ℝ) 1) (f : (ι → ℝ) → ι → ℝ)
    (hf : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, f y ∈ Set.Icc (0 : ι → ℝ) 1) (L : ℝ) (hL : 1 ≤ L)
    (hlip : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, ∀ z ∈ Set.Icc (0 : ι → ℝ) 1,
      nnorm (f y - f z) ≤ L * nnorm (y - z))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (η : ℝ)
    (hη : ∑ j, μ j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) ≤ η)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    (∀ i, nnorm (∑ j, geo P t i j • (f (x j) - x j)) ≤
        2 * t / α * nnorm (x i - xbar P x t i) +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) +
          2 * t * (nnorm (f (x i) - x i) + ∑ j, geo P t i j * nnorm (f (x j) - x j)) ∧
      2 * t / α * nnorm (x i - xbar P x t i) +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) +
          2 * t * (nnorm (f (x i) - x i) + ∑ j, geo P t i j * nnorm (f (x j) - x j)) ≤
        8 * t / α +
          1 / α * ∑ j, geo P t i j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ∧
    ∑ i, μ i * nnorm (∑ j, geo P t i j • (f (x j) - x j)) ≤ (8 * t + η) / α ∧
    ∑ i, μ i * nnorm (f (x i) - x i) ≤
      (8 * t + η) / α + 2 * L * Real.sqrt (condVar P μ x t) ∧
    ∀ s r : ℝ, t < s → s ≤ 1 → 0 < r → hEnt P μ t - hEnt P μ s ≤ Real.log k / r →
      (8 * t + η) / α + 2 * L * Real.sqrt (condVar P μ x t) ≤
        (8 * t + η) / α + 2 * L * Real.sqrt (2 * Real.log k / r + 2 * (α + η) / s) :=
  CEPolytopeHard.FB.eq11 P hP μ hμ x hx f hf L hL hlip α hα0 hα1 η hη t ht0 ht1
