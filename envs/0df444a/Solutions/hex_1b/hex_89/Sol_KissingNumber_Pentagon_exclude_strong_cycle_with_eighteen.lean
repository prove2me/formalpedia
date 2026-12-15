-- Prove2me | solution 1 for KissingNumber.Pentagon.exclude_strong_cycle_with_eighteen
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-15T10:10:27.295422+00:00
-- url     : https://prove2.me/submissions/4addf20e-708c-4fc4-b738-f8cff3c2ee08

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! The quartic moment bound via projection onto trace-free symmetric matrices.
This part uses the same projection calculation as the 21-point one-exception theorem. -/

open scoped BigOperators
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
      simp only [projection]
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
    simp [delta]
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


namespace KissingNumber.Pentagon
noncomputable section

abbrev Column := Fin 5 → ℝ
def mass (x : Column) : ℝ := ∑ i, (x i)^2
def adj (x : Column) : ℝ :=
  x 0*x 1+x 1*x 2+x 2*x 3+x 3*x 4+x 4*x 0
def energy (x : Column) : ℝ := 1.61804 * mass x + 2 * adj x
def cap : ℝ := 0.500004
def quartic (s : ℝ) := s^4 - s^2/4

lemma mass_nonneg (x : Column) : 0 ≤ mass x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_upper (x : Column) : energy x ≤ 3.62 * mass x := by
  have h := mass_nonneg x
  unfold energy adj mass at *
  simp only [Fin.sum_univ_five] at *
  linarith only [h, sq_nonneg (x 0-x 1), sq_nonneg (x 1-x 2),
    sq_nonneg (x 2-x 3), sq_nonneg (x 3-x 4), sq_nonneg (x 4-x 0)]

set_option maxHeartbeats 1000000 in
lemma energy_nonneg (x : Column) : 0 ≤ energy x := by
  have h := mass_nonneg x
  let z := x 0+x 1+x 2+x 3+x 4
  let r (a b c : ℝ) := (b+0.618*(a+c)-0.4472*z)^2
  have hr (a b c : ℝ) : 0 ≤ r a b c := sq_nonneg _
  have g := add_nonneg (add_nonneg (hr (x 4) (x 0) (x 1)) (hr (x 0) (x 1) (x 2)))
    (add_nonneg (hr (x 1) (x 2) (x 3)) (add_nonneg (hr (x 2) (x 3) (x 4)) (hr (x 3) (x 4) (x 0))))
  have j := sq_nonneg z
  unfold r at g
  unfold z at g j
  unfold energy adj mass at *
  simp only [Fin.sum_univ_five] at *
  linarith only [g,j,h]

def digit (i : Fin 3) : ℤ := (i.val : ℤ) - 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem grid : ∀ a b c d e : Fin 3,
    0 ≤ 3*((digit a)^2+(digit b)^2+(digit c)^2+(digit d)^2+(digit e)^2) +
        4*(digit a*digit b+digit b*digit c+digit c*digit d+digit d*digit e+digit e*digit a) := by
  decide

lemma grid_energy (w : Fin 5 → Fin 3) :
    0.118 * mass (fun i => cap * digit (w i)) ≤ energy (fun i => cap * digit (w i)) := by
  have g : (0:ℝ) ≤ 3*((digit (w 0):ℝ)^2+(digit (w 1):ℝ)^2+(digit (w 2):ℝ)^2+
      (digit (w 3):ℝ)^2+(digit (w 4):ℝ)^2) +
      4*((digit (w 0):ℝ)*digit (w 1)+(digit (w 1):ℝ)*digit (w 2)+
      (digit (w 2):ℝ)*digit (w 3)+(digit (w 3):ℝ)*digit (w 4)+(digit (w 4):ℝ)*digit (w 0)) := by
    exact_mod_cast grid (w 0) (w 1) (w 2) (w 3) (w 4)
  have h := mass_nonneg (fun i => cap * digit (w i))
  simp only [energy, adj, mass, Fin.sum_univ_five, cap] at h ⊢
  linarith only [g,h]

private lemma round_positive (s : ℝ) (hs : 1/4 ≤ s) (hc : s ≤ cap) :
    (cap-s)^2 ≤ 5.34*(quartic cap - quartic s) := by
  have h1 : 0 ≤ cap-s := sub_nonneg.mpr hc
  have h2 : (1/16:ℝ) ≤ cap^2+s^2-1/4 := by
    unfold cap
    nlinarith only [hs,sq_nonneg (s-1/4)]
  have h3 : (3/4:ℝ) ≤ cap+s := by unfold cap; linarith
  have h4 := mul_le_mul h3 h2 (by norm_num) (by linarith)
  have h5 : cap-s ≤ 5.34*((cap+s)*(cap^2+s^2-1/4)) := by
    unfold cap at *
    linarith only [h4,hs]
  unfold quartic
  linarith only [mul_le_mul_of_nonneg_left h5 h1]

lemma round_scalar (t : ℝ) (ht : |t| ≤ cap) :
    ∃ i : Fin 3, (cap * digit i - t)^2 ≤ 5.34*(quartic cap - quartic t) := by
  rcases le_or_gt (1/4) t with h|h
  · refine ⟨2, ?_⟩
    have hd : digit 2 = 1 := by decide
    simpa [hd] using round_positive t h (le_trans (le_abs_self _) ht)
  rcases le_or_gt (1/4) (-t) with g|g
  · refine ⟨0, ?_⟩
    have hd : digit 0 = -1 := by decide
    rw [hd]
    push_cast
    have H := round_positive (-t) g (le_trans (neg_le_abs _) ht)
    unfold quartic at *
    linarith only [H]
  refine ⟨1, ?_⟩
  have hd : digit 1 = 0 := by decide
  rw [hd]
  push_cast
  have hq : t^2 ≤ 1/16 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr g.le)]
  unfold quartic cap
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg t), sq_nonneg t]

set_option maxHeartbeats 2000000 in
private lemma transfer (t w : Column) (hw : 0.118 * mass w ≤ energy w) :
    0.118 * mass t ≤ 5 * energy t + 6.9 * mass (fun i => w i - t i) := by
  have g := energy_nonneg (fun i => 50*t i - 13*w i)
  have h := energy_upper (fun i => w i - t i)
  have j := mass_nonneg (fun i => 13*w i - 10*t i)
  have k := mass_nonneg (fun i => w i - t i)
  simp only [energy, mass, adj, Fin.sum_univ_five] at g h j k hw ⊢
  linarith only [g,h,j,k,hw]

/-- A scalar inequality on every capped column. No integrality is required of its entries. -/
theorem column_bound (t : Column) (ht : ∀ i, |t i| ≤ cap) :
    0.118 * mass t ≤ 5 * energy t + 36.846 * ∑ i, (quartic cap - quartic (t i)) := by
  choose w hw using fun i => round_scalar (t i) (ht i)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hw i
  rw [← Finset.mul_sum] at h
  have H := transfer t _ (grid_energy w)
  unfold mass at H ⊢
  linarith only [H,h]

end
end KissingNumber.Pentagon

namespace KissingNumber.Pentagon
open NegativeGraph
noncomputable section

abbrev Family := Fin 5 → Column
def col (y : Family) (i : Fin 5) : Column := fun k => y k i
def dots (y : Family) (v : Column) : Column := fun i => dot (y i) v
def enPair (x y : Column) : ℝ :=
  1.61804 * dot x y +
  (x 0*y 1+x 1*y 2+x 2*y 3+x 3*y 4+x 4*y 0) +
  (x 1*y 0+x 2*y 1+x 3*y 2+x 4*y 3+x 0*y 4)

lemma enPair_self (x : Column) : enPair x x = energy x := by
  simp only [enPair, energy, mass, dot, adj, sq]
  ring

lemma enPair_sq (x y : Column) : enPair x y ^ 2 ≤ energy x * energy y := by
  have h (r : ℝ) : 0 ≤ energy x * (r*r) + 2 * enPair x y * r + energy y := by
    apply (energy_nonneg (fun i => r * x i + y i)).trans_eq
    simp only [enPair, energy, mass, dot, adj, Fin.sum_univ_five]
    ring
  have g := discrim_le_zero h
  unfold discrim at g
  linarith

def outer (x y : Column) : Axes → ℝ := fun a => x a.1*y a.2
def eval (v : Column) (M : Axes → ℝ) := dot (outer v v) M
def tr (M : Axes → ℝ) := ∑ i, M (i,i)

lemma eval_outer (v x y : Column) : eval v (outer x y) = dot x v * dot y v := by
  unfold eval dot outer
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def test (y : Family) : Axes → ℝ := fun a => enPair (col y a.1) (col y a.2)

lemma eval_test (v : Column) (y : Family) : eval v (test y) = energy (dots y v) := by
  have e (i j : Fin 5) : (∑ a : Axes, outer v v a * (y i a.1 * y j a.2)) =
      dot (y i) v * dot (y j) v := eval_outer v (y i) (y j)
  unfold eval
  rw [dot]
  simp only [test, enPair, dot, Fin.sum_univ_five, col, mul_add,
    Finset.sum_add_distrib, mul_left_comm (outer v v _) (1.61804:ℝ), ← Finset.mul_sum]
  simp only [e, energy, mass, adj, dots, Fin.sum_univ_five, sq]
  ring

lemma test_sq (y : Family) : (∑ a, test y a ^ 2) ≤ (tr (test y))^2 := by
  unfold tr
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [test, enPair_self]
  exact enPair_sq _ _

lemma test_nonneg (y : Family) : 0 ≤ tr (test y) := by
  unfold tr
  apply Finset.sum_nonneg
  intro i _
  rw [test, enPair_self]
  apply energy_nonneg

lemma tr_test (y : Family) (hy : ∀ i, dot (y i) (y i) = 1) :
    tr (test y) = 5*1.61804 + 2*(dot (y 0) (y 1)+dot (y 1) (y 2)+
      dot (y 2) (y 3)+dot (y 3) (y 4)+dot (y 4) (y 0)) := by
  unfold tr
  simp only [test, enPair_self, energy, adj, mass, Fin.sum_univ_five, col, dot] at *
  linarith only [hy 0, hy 1, hy 2, hy 3, hy 4]

abbrev Labels := (Fin 18 × Fin 5) ⊕ (Fin 5 × Fin 3)
def copies (x : Fin 18 → Column) (y : Family) : Labels → Column
  | .inl i => x i.1
  | .inr i => y i.1

lemma copies_sum (x : Fin 18 → Column) (y : Family) (f : Column → ℝ) :
    (∑ i, f (copies x y i)) = 5*(∑ i, f (x i)) + 3*(∑ i, f (y i)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [copies, ← Finset.mul_sum]

def dev (v : Labels → Column) (a : Axes) := ∑ i, moment (v i) a
def variance (v : Labels → Column) := ∑ a, dev v a ^ 2

lemma dev_eval (v : Labels → Column) (M : Axes → ℝ) :
    dot (dev v) M = (∑ i, eval (v i) M) - 21*tr M := by
  have h (i : Labels) : dot (moment (v i)) M = eval (v i) M - tr M / 5 := by
    unfold dot moment eval
    rw [dot]
    simp only [sub_mul, Finset.sum_sub_distrib, outer]
    congr 1
    rw [Fintype.sum_prod_type]
    simp [delta, tr, div_mul_eq_mul_div, ← Finset.sum_div]
  have he : dot (dev v) M = ∑ i, dot (moment (v i)) M := by
    simp only [dot, dev, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [he]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Labels]
  ring

lemma frame_eval (v : Labels → Column) (hv : variance v ≤ (2.4:ℝ)^2)
    (M : Axes → ℝ) (hs : (∑ a, M a ^ 2) ≤ (tr M)^2) (ht : 0 ≤ tr M) :
    18.6*tr M ≤ (∑ i, eval (v i) M) ∧ (∑ i, eval (v i) M) ≤ 23.4*tr M := by
  have g : dot (dev v) M ^ 2 ≤ variance v * ∑ a, M a ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (dev v) M
  have j := g.trans (mul_le_mul hv hs (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [dev_eval] at j
  constructor <;> nlinarith only [j, ht]

lemma dot_swap (x y : Column) : dot x y = dot y x := by
  unfold dot
  simp only [mul_comm]

lemma mass_floor (x : Fin 18 → Column) (y : Family) (hy : ∀ i, dot (y i) (y i) = 1)
    (hv : variance (copies x y) ≤ (2.4:ℝ)^2) :
    93 ≤ 5*(∑ j, mass (dots y (x j))) + 3*(∑ i, mass (dots y (y i))) := by
  have g (k : Fin 5) : 18.6 ≤ ∑ i, dot (y k) (copies x y i) ^ 2 := by
    have ht : tr (outer (y k) (y k)) = 1 := hy k
    have hs : (∑ a, outer (y k) (y k) a ^ 2) ≤ tr (outer (y k) (y k)) ^ 2 := by
      rw [ht]
      have h := eval_outer (y k) (y k) (y k)
      rw [hy] at h
      simp only [eval, dot] at h
      simp only [sq]
      exact h.le
    have hh := (frame_eval _ hv _ hs (by rw [ht]; norm_num)).1
    rw [ht, mul_one] at hh
    simpa only [eval_outer, sq] using hh
  have H := Finset.sum_le_sum (s := Finset.univ) fun k _ => g k
  rw [Finset.sum_comm] at H
  rw [← copies_sum x y (fun z => mass (dots y z))]
  norm_num [mass,dots] at H ⊢
  linarith

lemma energy_ceiling (x : Fin 18 → Column) (y : Family)
    (hv : variance (copies x y) ≤ (2.4:ℝ)^2) :
    (∑ j, energy (dots y (x j))) ≤ 4.68 * tr (test y) := by
  have h := (frame_eval _ hv _ (test_sq y) (test_nonneg y)).2
  simp only [eval_test] at h
  rw [copies_sum x y (fun z => energy (dots y z))] at h
  have g : 0 ≤ ∑ i, energy (dots y (y i)) :=
    Finset.sum_nonneg fun i _ => energy_nonneg _
  linarith

lemma quartic_lower (v : Labels → Column) (hv : ∀ i, dot (v i) (v i) = 1) :
    105^2/28 + (3/20)*variance v ≤ ∑ i, ∑ j, quartic (dot (v i) (v j)) := by
  have g := moment_energy v hv
  norm_num [Labels] at g
  have h : (∑ i, ∑ j, dot (moment (v i)) (moment (v j))) = variance v := by
    rw [← Fintype.sum_prod_type (fun i : Labels × Labels => dot (moment (v i.1)) (moment (v i.2)))]
    unfold dot
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, dev, sq, Finset.sum_mul_sum]
  have he (i j : Labels) : quartic (dot (v i) (v j)) =
      (dot (moment (v i)) (moment (v j)))^2 +
        (3/20)*dot (moment (v i)) (moment (v j)) - 1/100 := by
    rw [dot_moment _ _ (hv i) (hv j)]
    unfold quartic
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h]
  norm_num [Labels]
  linarith

end
end KissingNumber.Pentagon

namespace KissingNumber.Pentagon
open NegativeGraph
noncomputable section

def edge (y : Family) (i : Fin 5) := -dot (y i) (y (i+1))
def chord (y : Family) (i : Fin 5) := dot (y i) (y (i+2))

lemma wedge (u v w : Column) (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1)
    (e : dot u v ≤ -0.788) (f : dot v w ≤ -0.788) :
    0.241888 ≤ dot u w := by
  have g (a b c : ℝ) : 0 ≤ a*a+1.576^2*(b*b)+c*c+3.152*(a*b+b*c)+2*(a*c) := by
    linarith only [sq_nonneg (a+1.576*b+c)]
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ => g (u i) (v i) (w i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold dot at *
  linarith

lemma path (u v w z : Column) (hu : dot u u = 1) (hv : dot v v = 1)
    (hw : dot w w = 1) (hz : dot z z = 1)
    (e : dot u v ≤ -0.788) (f : dot v w ≤ -0.788) (g : dot w z ≤ -0.788) :
    dot u z ≤ 0.406784512 := by
  have L (a b c d : ℝ) :
      0 ≤ 1.576*(a*a+d*d)+(0.576^2+0.576*(1.576^2+1))*(b*b+c*c)
          +0.576*5.152*(a*b+b*c+c*d)-2*(a*d) := by
    linarith only [sq_nonneg (a-d+0.576*(b-c)), sq_nonneg (a+1.576*b+c),
      sq_nonneg (b+1.576*c+d)]
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ => L (u i) (v i) (w i) (z i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  unfold dot at *
  linarith

lemma chord_range (y : Family) (hy : ∀ i, dot (y i) (y i) = 1)
    (he : ∀ i, 0.788 ≤ edge y i) (i : Fin 5) :
    0.241888 ≤ chord y i ∧ chord y i ≤ 0.406784512 := by
  have h (k : Fin 5) : dot (y k) (y (k+1)) ≤ -0.788 := by
    have g := he k
    unfold edge at g
    linarith
  have a1 : ∀ k : Fin 5, k+1+1=k+2 := by decide
  have a2 : ∀ k : Fin 5, k+2+1=k+3 := by decide
  have a3 : ∀ k : Fin 5, k+2+3=k := by decide
  have h' (k : Fin 5) := path _ _ _ _ (hy k) (hy (k+1)) (hy (k+2)) (hy (k+3))
    (h k) (by simpa only [a1,a2] using h (k+1)) (by simpa only [a1,a2] using h (k+2))
  constructor
  · exact wedge _ _ _ (hy i) (hy (i+1)) (hy (i+2)) (h i) (by simpa only [a1,a2] using h (i+1))
  · unfold chord
    rw [dot_swap]
    have g := h' (i+2)
    rw [a3] at g
    exact g

lemma trace_edges (y : Family) (hy : ∀ i, dot (y i) (y i) = 1) :
    tr (test y) = 5*1.61804-2*∑ i, edge y i := by
  rw [tr_test y hy, Fin.sum_univ_five]
  change _ = 5*1.61804-2*(-dot (y 0) (y 1) + -dot (y 1) (y 2) + -dot (y 2) (y 3)
    + -dot (y 3) (y 4) + -dot (y 4) (y 0))
  ring

lemma edge_upper (y : Family) (hy : ∀ i, dot (y i) (y i) = 1)
    (he : ∀ i, 0.788 ≤ edge y i) (i : Fin 5) : edge y i ≤ 0.8931 := by
  have h := test_nonneg y
  rw [trace_edges y hy] at h
  have H := Finset.single_le_sum (f := fun j => edge y j - 0.788)
    (fun j _ => sub_nonneg.mpr (he j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  norm_num at H
  linarith

lemma split_pairs (y : Family) (hy : ∀ i, dot (y i) (y i) = 1) (f : ℝ → ℝ) :
    (∑ i, ∑ j, f (dot (y i) (y j))) =
      5*f 1 + 2*((∑ i, f (-edge y i)) + ∑ i, f (chord y i)) := by
  have he : (∑ i, f (-edge y i)) = f (dot (y 0) (y 1))+f (dot (y 1) (y 2))+
      f (dot (y 2) (y 3))+f (dot (y 3) (y 4))+f (dot (y 4) (y 0)) := by
    simp only [Fin.sum_univ_five, edge, neg_neg]
    rfl
  have hc : (∑ i, f (chord y i)) = f (dot (y 0) (y 2))+f (dot (y 1) (y 3))+
      f (dot (y 2) (y 4))+f (dot (y 3) (y 0))+f (dot (y 4) (y 1)) := by
    rw [Fin.sum_univ_five]
    rfl
  rw [he,hc]
  simp only [Fin.sum_univ_five, hy, dot_swap (y 0) (y 1), dot_swap (y 0) (y 2),
    dot_swap (y 0) (y 3), dot_swap (y 0) (y 4), dot_swap (y 1) (y 2),
    dot_swap (y 1) (y 3), dot_swap (y 1) (y 4), dot_swap (y 2) (y 3),
    dot_swap (y 2) (y 4), dot_swap (y 3) (y 4)]
  ring

lemma chord_sum (y : Family) (hy : ∀ i, dot (y i) (y i) = 1) :
    (∑ i, edge y i) - 2.5 ≤ ∑ i, chord y i := by
  have h : 0 ≤ ∑ i, ∑ j, dot (y i) (y j) := by
    rw [← Fintype.sum_prod_type (fun p : Fin 5 × Fin 5 => dot (y p.1) (y p.2))]
    unfold dot
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro k _
    rw [Fintype.sum_prod_type]
    change 0 ≤ ∑ i, ∑ j, y i k * y j k
    rw [← Finset.sum_mul_sum]
    exact mul_self_nonneg _
  rw [split_pairs y hy (fun t => t)] at h
  simp only [Finset.sum_neg_distrib] at h
  linarith

end
end KissingNumber.Pentagon

namespace KissingNumber.Pentagon
open NegativeGraph
noncomputable section

def total {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Column) (y : κ → Column) :=
  ∑ i, ∑ j, quartic (dot (x i) (y j))

def loss (x : Fin 18 → Column) (y : Family) :=
  ∑ j, ∑ i, (quartic cap - quartic (dots y (x j) i))

lemma cap_bound (t : ℝ) (ht : |t| ≤ cap) : quartic t ≤ quartic cap := by
  obtain ⟨i,h⟩ := round_scalar t ht
  linarith only [h, sq_nonneg (cap * digit i - t)]

lemma outside (x : Fin 18 → Column) (hx : ∀ i, dot (x i) (x i) = 1)
    (hh : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ cap) :
    total x x ≤ 18*(3/4) + 306 * quartic cap := by
  classical
  have h (i j : Fin 18) : quartic (dot (x i) (x j)) ≤
      quartic cap + (if i = j then 3/4 - quartic cap else 0) := by
    by_cases hij : i = j
    · subst j
      rw [hx]
      norm_num [quartic]
    · rw [if_neg hij, add_zero]
      exact cap_bound _ (hh i j hij)
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  unfold total
  norm_num at H
  linarith

def slope (l r : ℝ) := (r+l)*(r^2+l^2-1/4)
lemma secant (l t r : ℝ) (hl : 0.24 ≤ l) (h : l ≤ t) (g : t ≤ r) :
    quartic t ≤ quartic l + slope l r * (t-l) := by
  have hp : 0 ≤ t^2+(l+r)*t+l^2+l*r+r^2-1/4 := by
    have ht : 0.24 ≤ t := hl.trans h
    have hr : 0.24 ≤ r := ht.trans g
    nlinarith only [mul_le_mul ht ht (by norm_num) (by linarith),
      mul_le_mul hl ht (by norm_num) (by linarith),
      mul_le_mul hr ht (by norm_num) (by linarith),
      mul_le_mul hl hl (by norm_num) (by linarith),
      mul_le_mul hl hr (by norm_num) (by linarith),
      mul_le_mul hr hr (by norm_num) (by linarith)]
  unfold quartic slope
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)) hp]

lemma cycle_budget (y : Family) (hy : ∀ i, dot (y i) (y i) = 1)
    (he : ∀ i, 0.788 ≤ edge y i) :
    0.36 * total y y + 0.69 * tr (test y) + 414 * quartic cap ≤ 2.284 := by
  have E := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    secant _ _ _ (by norm_num : (0.24:ℝ) ≤ 0.788) (he i) (edge_upper y hy he i)
  have G := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    secant _ _ _ (by norm_num : (0.24:ℝ) ≤ 0.241888)
      (chord_range y hy he i).1 (chord_range y hy he i).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at E G
  have N := test_nonneg y
  rw [trace_edges y hy] at N
  unfold total
  rw [split_pairs y hy quartic, trace_edges y hy]
  have hn (t : ℝ) : quartic (-t) = quartic t := by unfold quartic; ring
  simp only [hn]
  have C := chord_sum y hy
  norm_num [slope, cap, quartic] at E G ⊢
  linarith only [N,C,E,G]

lemma cycle_mass (y : Family) (hy : ∀ i, dot (y i) (y i) = 1)
    (he : ∀ i, 0.788 ≤ edge y i) :
    (∑ i, mass (dots y (y i))) ≤ 13.3 := by
  have E := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    mul_nonneg (sub_nonneg.mpr (he i)) (sub_nonneg.mpr (edge_upper y hy he i))
  have G := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (show 0 ≤ chord y i from le_trans (by norm_num) (chord_range y hy he i).1)
      (chord_range y hy he i).2 2
  have N := test_nonneg y
  rw [trace_edges y hy] at N
  have A (t : ℝ) : (t-0.788)*(0.8931-t) = 1.6811*t - t^2 - 0.788*0.8931 := by ring
  simp only [A, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at E G
  unfold mass dots
  rw [Finset.sum_comm, split_pairs y hy (fun t => t^2)]
  simp only [neg_sq]
  norm_num at E G ⊢
  linarith only [E,G,N]

lemma expansion (x : Fin 18 → Column) (y : Family) :
    total (copies x y) (copies x y) = 25*total x x + 30*(90*quartic cap-loss x y)
      +9*total y y := by
  have h (v : Column) : (∑ i, quartic (dot v (copies x y i))) =
      5*(∑ i, quartic (dot v (x i))) + 3*(∑ i, quartic (dot v (y i))) :=
    copies_sum x y (fun u => quartic (dot v u))
  have A : (∑ i, ∑ j, quartic (dot (x j) (y i))) =
      ∑ j, ∑ i, quartic (dot (x j) (y i)) := by
    rw [Finset.sum_comm]

  unfold total loss dots
  rw [copies_sum x y (fun v => ∑ j, quartic (dot v (copies x y j)))]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A,
    dot_swap (y _) (x _)]
  norm_num
  ring

/-- A five-cycle with all edge products at most −0.788 cannot have
18 further mutually projectively separated points that are also projectively
separated from the cycle, even with tolerance 0.000004. -/
theorem exclude_pentagon_frame (x : Fin 18 → Column) (y : Family)
    (hx : ∀ i, dot (x i) (x i) = 1) (hy : ∀ i, dot (y i) (y i) = 1)
    (he : ∀ i, 0.788 ≤ edge y i)
    (hh : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ cap)
    (hm : ∀ j i, |dot (y i) (x j)| ≤ cap) : False := by
  have hc (i : Labels) : dot (copies x y i) (copies x y i) = 1 := by
    cases i with
    | inl k => exact hx k.1
    | inr k => exact hy k.1
  have hl := quartic_lower _ hc
  change _ ≤ total (copies x y) (copies x y) at hl
  rw [expansion] at hl
  have bound : 0.15*variance (copies x y) + 30*loss x y + 17.25*tr (test y) ≤ 0.85 := by
    linarith only [hl, outside x hx hh, cycle_budget y hy he]
  have hp : 0 ≤ loss x y := Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (cap_bound _ (hm j i))
  have hn := test_nonneg y
  have hd : 0 ≤ variance (copies x y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : variance (copies x y) ≤ (2.4:ℝ)^2 := by linarith only [bound,hp,hn]
  have g := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    column_bound (dots y (x j)) (hm j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at g
  have H : 0.118 * (∑ j, mass (dots y (x j))) ≤
      5*(∑ j, energy (dots y (x j))) + 36.846 * loss x y := g
  linarith only [bound, hp, hn, hd, H, mass_floor x y hy hv, cycle_mass y hy he,
    energy_ceiling x y hv]

end
end KissingNumber.Pentagon

theorem solution (x : Fin 18 → Fin 5 → ℝ) (y : Fin 5 → Fin 5 → ℝ)
    (hx : ∀ j, (∑ k, x j k * x j k) = 1)
    (hy : ∀ i, (∑ k, y i k * y i k) = 1)
    (he : ∀ i, (∑ k, y i k * y (i+1) k) ≤ -0.788)
    (hh : ∀ i j, i ≠ j → |∑ k, x i k * x j k| ≤ 0.500004)
    (hm : ∀ j i, |∑ k, y i k * x j k| ≤ 0.500004) : False := by
  apply KissingNumber.Pentagon.exclude_pentagon_frame x y hx hy _ hh hm
  intro i
  unfold KissingNumber.Pentagon.edge KissingNumber.NegativeGraph.dot
  linarith only [he i]

#print axioms solution
