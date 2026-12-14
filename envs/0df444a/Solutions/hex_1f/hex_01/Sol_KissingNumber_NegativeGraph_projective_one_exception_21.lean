-- Prove2me | solution 1 for KissingNumber.NegativeGraph.projective_one_exception_21
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-14T19:36:28.344023+00:00
-- url     : https://prove2.me/submissions/8acfa779-e3d1-469d-bd69-2de0df32747d

import Definitions.hex_77.hex_0a.Def_KissingNumber
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

/-! An unconditional structural restriction for arbitrary 41-point codes:
sets with all absolute inner products at most one half have size at most 20.
Frobenius projection onto trace-free symmetric matrices gives the elementary
quartic LP inequality. No assumption of antipodal symmetry is used. -/

open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096

namespace KissingNumber
namespace NegativeGraph

abbrev Axes := Fin 5 × Fin 5

noncomputable def dot {ι : Type} [Fintype ι] (a b : ι → ℝ) : ℝ := ∑ k, a k * b k

noncomputable def delta (a b : Fin 5) : ℝ := if a = b then 1 else 0

noncomputable def moment (x : Fin 5 → ℝ) (a : Axes) : ℝ :=
  x a.1 * x a.2 - delta a.1 a.2 / 5

noncomputable def projection (a b : Axes) : ℝ :=
  (delta a.1 b.1 * delta a.2 b.2 + delta a.1 b.2 * delta a.2 b.1) / 2 -
  delta a.1 a.2 * delta b.1 b.2 / 5

lemma moment_symm (x : Fin 5 → ℝ) (a b : Fin 5) :
    moment x (a,b) = moment x (b,a) := by
  simp only [moment]
  rw [mul_comm (x a) (x b)]
  simp [delta, eq_comm]

lemma moment_trace (x : Fin 5 → ℝ) (hx : dot x x = 1) :
    ∑ a : Fin 5, moment x (a,a) = 0 := by
  simp [moment, delta, Finset.sum_sub_distrib]
  change dot x x - 1 = 0
  simp [hx]

lemma projection_moment (x : Fin 5 → ℝ) (hx : dot x x = 1) (a : Axes) :
    (∑ b, projection a b * moment x b) = moment x a := by
  classical
  rcases a with ⟨u,v⟩
  calc
    _ = (∑ b : Axes, delta u b.1 * (delta v b.2 * moment x b)) / 2 +
        (∑ b : Axes, delta v b.1 * (delta u b.2 * moment x b)) / 2 -
        delta u v * (∑ b : Fin 5, moment x (b,b)) / 5 := by
      have hd : (∑ b : Axes, delta b.1 b.2 * moment x b) = ∑ b : Fin 5, moment x (b,b) := by
        simp [Fintype.sum_prod_type, delta]
      rw [← hd]
      simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      simp only [projection, Prod.fst, Prod.snd]
      ring
    _ = _ := by
      rw [moment_trace x hx]
      simp [Fintype.sum_prod_type, delta, moment_symm x v u]

private def idelta (a b : Fin 5) : ℤ := if a = b then 1 else 0

private def projectionNum (a b : Axes) : ℤ :=
  5 * (idelta a.1 b.1 * idelta a.2 b.2 + idelta a.1 b.2 * idelta a.2 b.1) -
  2 * idelta a.1 a.2 * idelta b.1 b.2

private lemma cast_idelta (a b : Fin 5) : (idelta a b : ℝ) = delta a b := by
  by_cases h : a = b <;> simp [idelta, delta, h]

private lemma projection_eq (a b : Axes) : projection a b = (projectionNum a b : ℝ) / 10 := by
  simp only [projectionNum, projection, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_ofNat, cast_idelta]
  ring

lemma projection_norm_sq : (∑ a : Axes × Axes, (projection a.1 a.2)^2) = 14 := by
  have h : (∑ a : Axes × Axes, (projectionNum a.1 a.2)^2) = (1400 : ℤ) := by
    decide +kernel
  have hr := congrArg (fun k : ℤ => (k : ℝ)) h
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_ofNat] at hr
  simp_rw [projection_eq, div_pow, ← Finset.sum_div, hr]
  norm_num

lemma dot_moment (x y : Fin 5 → ℝ) (hx : dot x x = 1) (hy : dot y y = 1) :
    dot (moment x) (moment y) = (dot x y)^2 - 1/5 := by
  classical
  have hd (w : Fin 5 → ℝ) : (∑ a : Axes, delta a.1 a.2 * (w a.1 * w a.2)) = dot w w := by
    simp [Fintype.sum_prod_type, delta, dot]
  have hdd : (∑ a : Axes, delta a.1 a.2 * delta a.1 a.2) = (5 : ℝ) := by
    rw [Fintype.sum_prod_type]
    have h (a b : Fin 5) : delta a b * delta a b = delta a b := by
      by_cases h : a = b <;> simp [delta, h]
    simp [h, delta]
  calc
    _ = (∑ a : Axes, (x a.1 * y a.1) * (x a.2 * y a.2)) -
        (∑ a : Axes, delta a.1 a.2 * (x a.1 * x a.2)) / 5 -
        (∑ a : Axes, delta a.1 a.2 * (y a.1 * y a.2)) / 5 +
        (∑ a : Axes, delta a.1 a.2 * delta a.1 a.2) / 25 := by
      simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      unfold dot
      apply Finset.sum_congr rfl
      intro a _
      unfold moment
      ring
    _ = _ := by
      rw [hd, hd, hdd, hx, hy]
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, dot]
      ring

lemma sum_moment_nonneg {ι : Type} [Fintype ι] (S : ι → Axes → ℝ) :
    0 ≤ ∑ i, ∑ j, dot (S i) (S j) := by
  have h : (∑ i, ∑ j, dot (S i) (S j)) = ∑ a, (∑ i, S i a)^2 := by
    rw [← Fintype.sum_prod_type (fun i : ι × ι => dot (S i.1) (S i.2))]
    unfold dot
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  rw [h]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma dot_energy {ι : Type} [Fintype ι] (S : ι → Axes → ℝ) :
    (∑ i, ∑ j, (dot (S i) (S j))^2) =
      ∑ a : Axes × Axes, (∑ i, S i a.1 * S i a.2)^2 := by
  rw [← Fintype.sum_prod_type (fun i : ι × ι => (dot (S i.1) (S i.2))^2)]
  have h₁ (i : ι × ι) : (dot (S i.1) (S i.2))^2 =
      ∑ a : Axes × Axes, (S i.1 a.1 * S i.1 a.2) * (S i.2 a.1 * S i.2 a.2) := by
    rw [Fintype.sum_prod_type]
    simp only [dot, sq, Finset.sum_mul_sum]
    iterate 2 (apply Finset.sum_congr rfl; intro _ _)
    ring
  have h₂ (a : Axes × Axes) : (∑ i, S i a.1 * S i a.2)^2 =
      ∑ i : ι × ι, (S i.1 a.1 * S i.1 a.2) * (S i.2 a.1 * S i.2 a.2) := by
    rw [Fintype.sum_prod_type]
    simp [sq, Finset.sum_mul_sum]
  simp_rw [h₁, h₂]
  exact Finset.sum_comm

lemma moment_energy {ι : Type} [Fintype ι] (x : ι → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) :
    ((Fintype.card ι : ℝ) * (4/5))^2 ≤ 14 *
      ∑ i, ∑ j, (dot (moment (x i)) (moment (x j)))^2 := by
  let S := fun i => moment (x i)
  let B : Axes × Axes → ℝ := fun a => ∑ i, S i a.1 * S i a.2
  let P : Axes × Axes → ℝ := fun a => projection a.1 a.2
  have h : (∑ a, P a * B a) = (Fintype.card ι : ℝ) * (4/5) := by
    simp only [B, P, S, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hi (i : ι) : (∑ a : Axes × Axes, projection a.1 a.2 *
        (moment (x i) a.1 * moment (x i) a.2)) = 4/5 := by
      rw [Fintype.sum_prod_type]
      have hab (a : Axes) : (∑ b, projection a b * (moment (x i) a * moment (x i) b)) =
          moment (x i) a * moment (x i) a := by
        calc
          _ = moment (x i) a * (∑ b, projection a b * moment (x i) b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            ring
          _ = _ := by rw [projection_moment (x i) (hx i) a]
      simp_rw [hab]
      change dot (moment (x i)) (moment (x i)) = _
      rw [dot_moment _ _ (hx i) (hx i), hx i]
      norm_num
    simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ P B
  rw [h] at hc
  exact hc.trans_eq (by rw [projection_norm_sq, dot_energy])

end NegativeGraph
end KissingNumber

open scoped BigOperators InnerProductSpace

namespace KissingNumber.NegativeGraph

noncomputable def quartic (t : ℝ) : ℝ := t^2 * (t^2 - 1/4)

lemma quartic_on_interval {t : ℝ} (h : |t| ≤ 1/2) : quartic t ≤ 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hs : t^2 ≤ 1/4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ t + 1/2) (sub_nonneg.mpr hu)]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hs)

lemma quartic_eq_zero {t : ℝ} (h : quartic t = 0) : t^2 = 0 ∨ t^2 = 1/4 := by
  rw [quartic, mul_eq_zero] at h
  exact h.imp id (fun h => sub_eq_zero.mp h)

lemma quartic_expansion {ι : Type} [Fintype ι] (x : ι → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) :
    (∑ i, ∑ j, quartic (dot (x i) (x j))) =
      (∑ i, ∑ j, (dot (moment (x i)) (moment (x j)))^2) +
      (3/20) * (∑ i, ∑ j, dot (moment (x i)) (moment (x j))) -
      (Fintype.card ι : ℝ)^2 / 100 := by
  have h (i j : ι) : quartic (dot (x i) (x j)) =
      (dot (moment (x i)) (moment (x j)))^2 +
      (3/20) * dot (moment (x i)) (moment (x j)) - 1/100 := by
    rw [dot_moment _ _ (hx i) (hx j)]
    unfold quartic
    ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma quartic_energy {ι : Type} [Fintype ι] (x : ι → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) :
    (Fintype.card ι : ℝ)^2 / 28 +
      (3/20) * (∑ i, ∑ j, dot (moment (x i)) (moment (x j))) ≤
        ∑ i, ∑ j, quartic (dot (x i) (x j)) := by
  rw [quartic_expansion x hx]
  nlinarith only [moment_energy x hx]

private lemma compare_to_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → Fin 5 → ℝ) (hx : ∀ i, dot (x i) (x i) = 1)
    (hsep : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ 1/2) (i j : ι) :
    quartic (dot (x i) (x j)) ≤ if i = j then 3/4 else 0 := by
  by_cases h : i = j
  · subst j
    norm_num [hx, quartic]
  · simpa [h] using quartic_on_interval (hsep i j h)

private lemma trace_free_zero {ι : Type} [Fintype ι] (S : ι → Axes → ℝ)
    (h : ∑ i, ∑ j, dot (S i) (S j) = 0) (a : Axes) : ∑ i, S i a = 0 := by
  have he : (∑ i, ∑ j, dot (S i) (S j)) = ∑ a, (∑ i, S i a)^2 := by
    rw [← Fintype.sum_prod_type (fun i : ι × ι => dot (S i.1) (S i.2))]
    unfold dot
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  rw [he, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h
  exact mul_self_eq_zero.mp (by simpa only [pow_two] using h a (Finset.mem_univ a))

private lemma zero_row {ι : Type} [Fintype ι] (S : ι → Axes → ℝ)
    (h : ∀ a, ∑ i, S i a = 0) (i : ι) : ∑ j, dot (S i) (S j) = 0 := by
  simp only [dot]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, h]

/-- The projective cardinality bound in dimension five, via degree four and
    an integrality obstruction at the equality case. -/
theorem projective_cap {ι : Type} [Fintype ι] (x : ι → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1)
    (hsep : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ 1/2) : Fintype.card ι ≤ 20 := by
  classical
  let D (i j : ι) : ℝ := if i = j then 3/4 else 0
  let G (i j : ι) : ℝ := quartic (dot (x i) (x j))
  have hD : (∑ i, ∑ j, D i j) = (Fintype.card ι : ℝ) * (3/4) := by
    simp [D]
  have hle (i j : ι) : G i j ≤ D i j := compare_to_diagonal x hx hsep _ _
  have htot : (∑ i, ∑ j, G i j) ≤ (Fintype.card ι : ℝ) * (3/4) := by
    rw [← hD]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hle i j))
  have he := quartic_energy x hx
  have hm := sum_moment_nonneg (fun i => moment (x i))
  by_contra! hcap
  have hn : (21 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcap
  have hnr : (Fintype.card ι : ℝ) = 21 := by
    change _ ≤ ∑ i, ∑ j, G i j at he
    nlinarith [sq_nonneg ((Fintype.card ι : ℝ) - 21)]
  have hnc : Fintype.card ι = 21 := by exact_mod_cast hnr
  have heq : (∑ i, ∑ j, G i j) = (Fintype.card ι : ℝ) * (3/4) := by
    change _ ≤ ∑ i, ∑ j, G i j at he
    rw [hnr] at he htot ⊢
    linarith
  have hmeq : (∑ i, ∑ j, dot (moment (x i)) (moment (x j))) = 0 := by
    change _ ≤ ∑ i, ∑ j, G i j at he
    rw [heq, hnr] at he
    linarith
  have hgap : (∑ i, ∑ j, (D i j - G i j)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [heq, hD, sub_self]
  have hzero (i j : ι) : G i j = D i j := by
    have hh (p q : ι) : 0 ≤ D p q - G p q := sub_nonneg.mpr (hle p q)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => Finset.sum_nonneg (fun q _ => hh p q))).mp hgap i (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun q _ => hh i q)).mp hi j (Finset.mem_univ j))).symm
  let i : ι := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  have hrow := zero_row (fun j => moment (x j)) (trace_free_zero _ hmeq) i
  simp_rw [dot_moment _ _ (hx i) (hx _), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hnr] at hrow
  have hterm (j : ι) : (dot (x i) (x j))^2 =
      (if j = i then 1 else 0) + (if j ≠ i ∧ (dot (x i) (x j))^2 = 1/4 then 1/4 else 0) := by
    by_cases hij : j = i
    · subst j
      simp [hx]
    have hz : quartic (dot (x i) (x j)) = 0 := by
      simpa [G, D, Ne.symm hij] using hzero i j
    rcases quartic_eq_zero hz with h | h <;> norm_num [hij, h]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib] at hrow
  rw [show (∑ j : ι, if j = i then (1 : ℝ) else 0) = 1 by simp, ← Finset.sum_filter] at hrow
  simp only [Finset.sum_const, nsmul_eq_mul] at hrow
  let d := (Finset.univ.filter (fun j : ι => j ≠ i ∧ (dot (x i) (x j))^2 = 1/4)).card
  change 1 + (d : ℝ) * (1/4) - 21 * (1/5) = 0 at hrow
  have hintegral : ((d : ℝ) * 5) = 64 := by linarith
  have impossible : d * 5 = 64 := by exact_mod_cast hintegral
  omega

end KissingNumber.NegativeGraph

open scoped BigOperators

namespace KissingNumber.NegativeGraph

private noncomputable def q (u : ℝ) := u*(u-1/4)
private noncomputable def lo (u : ℝ) := if u ≤ 1/8 then u else 0
private noncomputable def rnd (u : ℝ) := if u ≤ 1/8 then 0 else (1:ℝ)/4
private noncomputable def pos (u : ℝ) := max (q u) 0
private noncomputable def neg (u : ℝ) := max (-(q u)) 0

private lemma point_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ lo u ∧ lo u ≤ 8*neg u ∧ lo u/4-(lo u)^2 ≤ neg u ∧
    -(8*neg u) ≤ u-rnd u ∧ u-rnd u ≤ lo u+4*pos u := by
  have hn : 0 ≤ neg u := le_max_right _ _
  have hp : 0 ≤ pos u := le_max_right _ _
  have hN : -q u ≤ neg u := le_max_left _ _
  have hP : q u ≤ pos u := le_max_left _ _
  by_cases hl : u ≤ 1/8
  · have h := mul_nonneg hu (show 0 ≤ 1-8*u by linarith)
    unfold q at hN
    simp only [lo, rnd, if_pos hl, sub_zero]
    exact ⟨hu, by nlinarith only [h,hN], by nlinarith only [hN], by linarith, by linarith⟩
  · simp only [lo, rnd, if_neg hl, zero_div, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add]
    refine ⟨le_rfl, by linarith, hn, ?_⟩
    by_cases hb : u ≤ 1/4
    · have hh := mul_nonneg (show 0 ≤ 8*u-1 by linarith [lt_of_not_ge hl]) (sub_nonneg.mpr hb)
      unfold q at hN
      exact ⟨by nlinarith only [hh,hN], by linarith⟩
    · have hh := sq_nonneg (u-1/4)
      unfold q at hP
      exact ⟨by linarith, by nlinarith only [hh,hP]⟩

private lemma parity_core {ι : Type} (s : Finset ι) (u : ι → ℝ) (M : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ u i) (hM : 0 ≤ M)
    (hsum : 2 * (∑ i ∈ s, u i) = 336/5 + M)
    (hbudget : 2 * (∑ i ∈ s, neg (u i)) + (3/20)*M ≤ 2 * (∑ i ∈ s, pos (u i))) :
    (109/5000 : ℝ) < 2 * (∑ i ∈ s, pos (u i)) := by
  classical
  let P := 2 * (∑ i ∈ s, neg (u i))
  let U := 2 * (∑ i ∈ s, pos (u i))
  let A := 2 * (∑ i ∈ s, lo (u i))
  let E := 2 * (∑ i ∈ s, (u i-rnd (u i)))
  let k := (s.filter (fun i => ¬u i ≤ 1/8)).card
  have hRounded : (∑ i ∈ s, rnd (u i)) = (k:ℝ)/4 := by
    have hh (i : ι) : rnd (u i) = if ¬u i ≤ 1/8 then 1/4 else 0 := by
      by_cases h : u i ≤ 1/8
      · rw [rnd, if_pos h, if_neg (not_not_intro h)]
      · rw [rnd, if_neg h, if_pos h]
    simp only [hh, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, k]
    ring
  have hE : E = 336/5 + M - (k:ℝ)/2 := by
    simp only [E, Finset.sum_sub_distrib, hRounded]
    linarith only [hsum]
  have ha' := Finset.sum_le_sum (s := s) fun i hi => (point_bounds (h0 i hi)).2.1
  have hEn' := Finset.sum_le_sum (s := s) fun i hi => (point_bounds (h0 i hi)).2.2.2.1
  have hEp' := Finset.sum_le_sum (s := s) fun i hi => (point_bounds (h0 i hi)).2.2.2.2
  rw [← Finset.mul_sum] at ha'
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hEn'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hEp'
  have ha : A ≤ 8*P := by dsimp [A,P]; linarith only [ha']
  have hEn : -(8*P) ≤ E := by dsimp [P,E]; linarith only [hEn']
  have hEp : E ≤ A+4*U := by dsimp [E,A,U]; linarith only [hEp']
  have hsquares := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) fun i hi => (point_bounds (h0 i hi)).1
  have hPa := Finset.sum_le_sum (s := s) fun i hi => (point_bounds (h0 i hi)).2.2.1
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hPa
  have hPa' : A/4-A^2/2 ≤ P := by dsimp [A,P]; nlinarith only [hsquares,hPa]
  change P + (3/20)*M ≤ U at hbudget
  change (109/5000 : ℝ) < U
  by_contra! hU
  by_cases hk : k ≤ 134
  · have hk' : (k:ℝ) ≤ 134 := by exact_mod_cast hk
    have hb : (141/1250 : ℝ) ≤ A := by linarith only [hk',hM,hE,hEp,hU]
    have hAtop : A ≤ 1/4 := by linarith only [ha,hbudget,hM,hU]
    have hh := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (1:ℝ)/4-(A+141/1250)/2 by linarith only [hAtop])
    nlinarith only [hh,hPa',hbudget,hM,hU]
  · have hk' : (135:ℝ) ≤ k := by exact_mod_cast (show 135 ≤ k by omega)
    linarith only [hk',hM,hE,hEn,hU,hbudget]

private def upper : Finset (Fin 21 × Fin 21) :=
  Finset.univ.filter (fun a => a.1 < a.2)

private lemma double_upper (g : Fin 21 → Fin 21 → ℝ)
    (hg : ∀ i j, g i j = g j i) :
    (∑ i, ∑ j, if i ≠ j then g i j else 0) = 2 * ∑ a ∈ upper, g a.1 a.2 := by
  classical
  rw [← Fintype.sum_prod_type (fun a : Fin 21 × Fin 21 => if a.1 ≠ a.2 then g a.1 a.2 else 0)]
  have hp (a : Fin 21 × Fin 21) : (if a.1 ≠ a.2 then g a.1 a.2 else 0) =
      (if a.1 < a.2 then g a.1 a.2 else 0) + (if a.2 < a.1 then g a.1 a.2 else 0) := by
    rcases lt_trichotomy a.1 a.2 with h | h | h
    · simp only [if_pos h, if_neg (not_lt_of_ge h.le), if_pos h.ne, add_zero]
    · simp [h]
    · simp only [if_pos h, if_neg (not_lt_of_ge h.le), if_pos h.ne.symm, zero_add]
  rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter]
  have hs : (∑ a ∈ Finset.univ.filter (fun a : Fin 21 × Fin 21 => a.2 < a.1), g a.1 a.2) =
      ∑ a ∈ upper, g a.1 a.2 := by
    refine Finset.sum_equiv (Equiv.prodComm _ _) (fun a => ?_) (fun a _ => hg a.1 a.2)
    simp [upper]
  change (∑ a ∈ upper, g a.1 a.2) + _ = _
  rw [hs, two_mul]

private lemma sum_minus_diag (g : Fin 21 → Fin 21 → ℝ) (v : ℝ)
    (hd : ∀ i, g i i = v) :
    (∑ i, ∑ j, if i ≠ j then g i j else 0) = (∑ i, ∑ j, g i j) - 21*v := by
  classical
  have h (i j : Fin 21) : (if i ≠ j then g i j else 0) = g i j - (if i=j then v else 0) := by
    by_cases he : i=j
    · subst j
      simp [hd]
    · simp [he]
  simp_rw [h, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq, nsmul_eq_mul]

/-- Every 21 unit vectors in real dimension five have a positive-part
quartic energy on ordered distinct pairs strictly exceeding `109/5000`. -/
theorem projective_parity_energy (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) :
    (109/5000 : ℝ) < ∑ i, ∑ j, if i ≠ j then max (quartic (dot (x i) (x j))) 0 else 0 := by
  classical
  let u (i j : Fin 21) := (dot (x i) (x j))^2
  let M := ∑ i, ∑ j, dot (moment (x i)) (moment (x j))
  have hu (i j) : u i j = u j i := by simp [u, dot, mul_comm]
  have hd (i) : u i i = 1 := by simp [u, hx i]
  have hq (i j) : q (u i j) = quartic (dot (x i) (x j)) := rfl
  have hAll : (∑ i, ∑ j, u i j) = (441:ℝ)/5 + M := by
    have hm (i j) : u i j = dot (moment (x i)) (moment (x j)) + 1/5 := by
      rw [dot_moment _ _ (hx i) (hx j)]
      dsimp [u]
      ring
    simp_rw [hm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [M]
    ring
  have hsum : 2*(∑ a ∈ upper, u a.1 a.2) = 336/5 + M := by
    rw [← double_upper u hu, sum_minus_diag u 1 hd, hAll]
    ring
  have he := quartic_energy x hx
  simp only [Fintype.card_fin, Nat.cast_ofNat, ← hq] at he
  have hOff : 2*(∑ a ∈ upper, q (u a.1 a.2)) ≥ (3/20)*M := by
    rw [← double_upper (fun i j => q (u i j)) (fun i j => congrArg q (hu i j)),
      sum_minus_diag _ (3/4) (fun i => by rw [hd]; norm_num [q])]
    dsimp [M]
    linarith only [he]
  have hpn (v : ℝ) : q v = pos v - neg v := by
    unfold pos neg
    rcases le_total (q v) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  simp_rw [hpn, Finset.sum_sub_distrib] at hOff
  have hb := parity_core upper (fun a => u a.1 a.2) M (fun _ _ => sq_nonneg _)
    (sum_moment_nonneg (fun i => moment (x i))) hsum (by linarith only [hOff])
  rw [← double_upper (fun i j => pos (u i j)) (fun i j => congrArg pos (hu i j))] at hb
  exact hb

end KissingNumber.NegativeGraph

open scoped BigOperators

namespace KissingNumber.NegativeGraph

private lemma positive_quartic_bound {t b : ℝ} (hb : 1/2 ≤ b) (ht : |t| ≤ b) :
    max (quartic t) 0 ≤ quartic b := by
  have hsq : t^2 ≤ b^2 := by rw [← sq_abs t]; gcongr
  have hbb : 0 ≤ b^2-1/4 := by
    nlinarith only [mul_nonneg (show 0 ≤ b-1/2 by linarith only [hb])
      (show 0 ≤ b+1/2 by linarith only [hb])]
  have hmon := mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ b^2+t^2-1/4 by linarith only [hsq,hbb,sq_nonneg t])
  unfold quartic
  exact max_le (by nlinarith only [hmon]) (mul_nonneg (sq_nonneg _) hbb)

/-- The aggregate parity bound improves the one-exception threshold to `.5359`. -/
theorem one_exception_gt_5359 (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) (p r : Fin 21) (hpr : p ≠ r)
    (h : ∀ i j, i ≠ j → (i ≠ p ∨ j ≠ r) → (i ≠ r ∨ j ≠ p) →
      |dot (x i) (x j)| ≤ 1/2 + 1/250000) :
    5359/10000 < |dot (x p) (x r)| := by
  classical
  by_contra! he
  let s : ℝ := 1/2 + 1/250000
  let B := quartic (5359/10000)
  let C := quartic s
  have hs : (1:ℝ)/2 ≤ s := by norm_num [s]
  have hdots (i j : Fin 21) : dot (x i) (x j) = dot (x j) (x i) := by simp [dot, mul_comm]
  have hb := projective_parity_energy x hx
  have hbound (i j : Fin 21) : (if i ≠ j then max (quartic (dot (x i) (x j))) 0 else 0) ≤
      (if i ≠ j then C else 0) + (if i=p ∧ j=r then B-C else 0) + (if i=r ∧ j=p then B-C else 0) := by
    by_cases hij : i = j
    · subst j
      have hh : ¬ (i=p ∧ i=r) := fun hh => hpr (hh.1.symm.trans hh.2)
      have hh' : ¬ (i=r ∧ i=p) := fun hh' => hh ⟨hh'.2,hh'.1⟩
      simp [hh,hh']
    · rw [if_pos hij, if_pos hij]
      by_cases hp : i=p ∧ j=r
      · rcases hp with ⟨rfl,rfl⟩
        simpa [hpr,hpr.symm] using positive_quartic_bound (by norm_num) he
      by_cases hr : i=r ∧ j=p
      · rcases hr with ⟨rfl,rfl⟩
        rw [hdots i j]
        simpa [hpr,hpr.symm] using positive_quartic_bound (by norm_num) he
      simp only [if_neg hp, if_neg hr, add_zero]
      exact positive_quartic_bound hs (h i j hij (not_and_or.mp hp) (not_and_or.mp hr))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbound i j))
  have hd (i j : Fin 21) : (if i ≠ j then C else 0) = C - (if i=j then C else 0) := by
    by_cases hij : i=j <;> simp [hij]
  -- Do not rewrite the summand on the left: only transform the upper bound.
  have hsum' : (∑ i, ∑ j, if i ≠ j then max (quartic (dot (x i) (x j))) 0 else 0) ≤
      ∑ i : Fin 21, ∑ j : Fin 21, ((C - (if i=j then C else 0)) +
        (if i=p ∧ j=r then B-C else 0) + (if i=r ∧ j=p then B-C else 0)) := by
    simpa only [hd] using hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ite_and, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum'
  have hone (a b : Fin 21) : (∑ i : Fin 21, ∑ j : Fin 21,
      if i = a then (if j = b then B-C else 0) else 0) = B-C := by
    have hin (i : Fin 21) : (∑ j : Fin 21, if i = a then
        (if j = b then B-C else 0) else 0) = if i = a then B-C else 0 := by
      by_cases hi : i = a <;> simp [hi]
    simp [hin]
  rw [hone p r, hone r p] at hsum'
  have hcut : 21*(21*C-C)+(B-C)+(B-C) < (109:ℝ)/5000 := by norm_num [B,C,s,quartic]
  linarith only [hb,hsum',hcut]

end KissingNumber.NegativeGraph

theorem solution (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, (∑ k, x i k * x i k) = 1) (p r : Fin 21) (hpr : p ≠ r)
    (h : ∀ i j, i ≠ j → (i ≠ p ∨ j ≠ r) → (i ≠ r ∨ j ≠ p) →
      |∑ k, x i k * x j k| ≤ 1/2 + 1/250000) :
    5359/10000 < |∑ k, x p k * x r k| := by
  exact KissingNumber.NegativeGraph.one_exception_gt_5359 x hx p r hpr h

#print axioms solution
