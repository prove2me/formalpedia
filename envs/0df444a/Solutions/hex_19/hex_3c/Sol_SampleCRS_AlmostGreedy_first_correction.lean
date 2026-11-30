-- Prove2me | solution 1 for SampleCRS.AlmostGreedy.first_correction
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:21:21.279828+00:00
-- url     : https://prove2.me/submissions/c8cb7ca6-ebf9-44eb-9d58-94e5a7c4c4cd

import Mathlib
import Definitions.hex_fb.hex_92.Def_SampleCRS_AlmostGreedy_experiment
import Definitions.hex_06.hex_3c.Def_SampleCRS_AlmostGreedy_h
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Definitions.hex_b2.hex_ea.Def_StaticProphetSec_poisE
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma

namespace Sol_SCRS_first_correction
open SampleCRS.AlmostGreedy

lemma AR_eq_one {k d : ℕ} (h : d + 1 ≤ k) : StaticProphetSec.AR k d = 1 := by
  unfold StaticProphetSec.AR
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have : (d : ℝ) + 1 ≤ k := by exact_mod_cast h
  exact min_eq_left ((one_le_div hd).mpr this)

lemma AR_eq_div {k d : ℕ} (h : k ≤ d + 1) :
    StaticProphetSec.AR k d = (k : ℝ) / ((d : ℝ) + 1) := by
  unfold StaticProphetSec.AR
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast h
  exact min_eq_right ((div_le_one hd).mpr this)

/-- Pointwise identity behind the first equality. -/
lemma pointwise1 (k d : ℕ) (hk : 1 ≤ k) (b : Bool) :
    (k : ℝ) * ((if b = true ∧ k ≤ d then 1 else 0) / ((d : ℝ) * ((d : ℝ) + 1))) =
      StaticProphetSec.AR k (d - (if b = true then 1 else 0)) - StaticProphetSec.AR k d := by
  cases b with
  | false => simp
  | true =>
    simp only [true_and, if_true]
    by_cases h : k ≤ d
    · rw [if_pos h, AR_eq_div (by omega : k ≤ d - 1 + 1), AR_eq_div (by omega : k ≤ d + 1)]
      have hd1 : 1 ≤ d := le_trans hk h
      have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd1]; simp
      rw [hc]
      have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have h0 : (d : ℝ) ≠ 0 := by linarith
      have h1 : (d : ℝ) + 1 ≠ 0 := by linarith
      have e : (d : ℝ) - 1 + 1 = d := by ring
      rw [e, div_sub_div _ _ h0 h1, mul_div_assoc', mul_one]
      congr 1; ring
    · rw [if_neg h, AR_eq_one (by omega : d - 1 + 1 ≤ k), AR_eq_one (by omega : d + 1 ≤ k)]
      simp

lemma activationE_smul {n : ℕ} (p : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    activationE p (fun X => c * f X) = c * activationE p f := by
  unfold activationE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  ring

lemma activationE_sub {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    activationE p (fun X => f X - g X) = activationE p f - activationE p g := by
  unfold activationE
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  ring

lemma activationE_sum {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n))
    (f : Fin n → (Fin n → Bool) → ℝ) :
    activationE p (fun X => ∑ j ∈ s, f j X) = ∑ j ∈ s, activationE p (f j) := by
  unfold activationE
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [Finset.mul_sum]

/-- Coordinate factor of the product weight. -/
noncomputable def cf {n : ℕ} (p : Fin n → ℝ) (X : Fin n → Bool) (m : Fin n) : ℝ :=
  if X m = true then p m else 1 - p m

lemma weight_prod {n : ℕ} (p : Fin n → ℝ) (X : Fin n → Bool) :
    activationWeight p X = ∏ m, cf p X m := by
  unfold activationWeight CommitteeVoting.SingleVoter.pbWeight cf
  rw [Finset.prod_ite]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext m; simp

/-- Flip coordinate `j`. -/
def flip {n : ℕ} (j : Fin n) (X : Fin n → Bool) : Fin n → Bool :=
  Function.update X j (!X j)

lemma flip_flip {n : ℕ} (j : Fin n) (X : Fin n → Bool) : flip j (flip j X) = X := by
  unfold flip
  funext m
  by_cases h : m = j
  · subst h; simp
  · simp [Function.update_of_ne h]

def flipEquiv {n : ℕ} (j : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flip j
  invFun := flip j
  left_inv := flip_flip j
  right_inv := flip_flip j

lemma flip_apply_self {n : ℕ} (j : Fin n) (X : Fin n → Bool) : flip j X j = !X j := by
  simp [flip]

lemma flip_apply_ne {n : ℕ} (j : Fin n) (X : Fin n → Bool) {m : Fin n} (h : m ≠ j) :
    flip j X m = X m := by
  simp [flip, Function.update_of_ne h]

/-- Rest-of-product, independent of coordinate `j`. -/
noncomputable def rest {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (X : Fin n → Bool) : ℝ :=
  ∏ m ∈ Finset.univ.erase j, cf p X m

lemma rest_flip {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (X : Fin n → Bool) :
    rest p j (flip j X) = rest p j X := by
  unfold rest
  refine Finset.prod_congr rfl (fun m hm => ?_)
  unfold cf
  rw [flip_apply_ne j X (Finset.ne_of_mem_erase hm)]

lemma weight_split {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (X : Fin n → Bool) :
    activationWeight p X = cf p X j * rest p j X := by
  rw [weight_prod, rest, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

/-- Key independence identity: if `g` does not depend on coordinate `j`, then
`p_j E[g] = E[1[X_j] g]`. -/
lemma indep {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ X, g (flip j X) = g X) :
    p j * activationE p g = activationE p (fun X => (if X j = true then 1 else 0) * g X) := by
  unfold activationE
  -- sums over X_j = false transfer to X_j = true via the flip
  have hswap : ∑ X : Fin n → Bool, (if X j = true then 0 else 1) * (rest p j X * g X) =
      ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [← (flipEquiv j).sum_comp]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    simp only [flipEquiv, Equiv.coe_fn_mk, rest_flip, hg, flip_apply_self]
    cases X j <;> simp
  have hL : ∑ X : Fin n → Bool, activationWeight p X * g X =
      ∑ X : Fin n → Bool, (if X j = true then p j else 0) * (rest p j X * g X) +
      ∑ X : Fin n → Bool, (if X j = true then 0 else 1 - p j) * (rest p j X * g X) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [weight_split p j X]; unfold cf
    split_ifs <;> ring
  have hL2 : ∑ X : Fin n → Bool, (if X j = true then 0 else 1 - p j) * (rest p j X * g X) =
      (1 - p j) * ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [← hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    split_ifs <;> ring
  have hL1 : ∑ X : Fin n → Bool, (if X j = true then p j else 0) * (rest p j X * g X) =
      p j * ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    split_ifs <;> ring
  have hR : ∑ X : Fin n → Bool, activationWeight p X * ((if X j = true then 1 else 0) * g X) =
      p j * ∑ X : Fin n → Bool, (if X j = true then 1 else 0) * (rest p j X * g X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [weight_split p j X]; unfold cf
    split_ifs <;> ring
  rw [hL, hL1, hL2, hR]
  ring

/-- `otherCount X i - [X_j]` counts active elements outside `{i, j}`. -/
lemma otherCount_sub {n : ℕ} (X : Fin n → Bool) {i j : Fin n} (hji : j ≠ i) :
    otherCount X i - (if X j = true then 1 else 0) =
      (((Finset.univ.erase i).erase j).filter (fun m => X m = true)).card := by
  unfold otherCount
  rw [Finset.filter_erase _ j (Finset.univ.erase i)]
  by_cases hj : X j = true
  · rw [if_pos hj]
    have hmem : j ∈ (Finset.univ.erase i).filter (fun m => X m = true) := by
      simp [hji, hj]
    rw [Finset.card_erase_of_mem hmem]
  · rw [if_neg hj]
    have : j ∉ (Finset.univ.erase i).filter (fun m => X m = true) := by simp [hj]
    rw [Finset.erase_eq_of_notMem this]
    simp


lemma G_flip {n : ℕ} (k : ℕ) (X : Fin n → Bool) {i j : Fin n} (hji : j ≠ i) :
    StaticProphetSec.AR k (otherCount (flip j X) i - (if flip j X j = true then 1 else 0)) =
      StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) := by
  rw [otherCount_sub _ hji, otherCount_sub _ hji]
  have e : ((Finset.univ.erase i).erase j).filter (fun m => flip j X m = true) =
      ((Finset.univ.erase i).erase j).filter (fun m => X m = true) := by
    refine Finset.filter_congr (fun m hm => ?_)
    rw [flip_apply_ne j X (Finset.ne_of_mem_erase hm)]
  rw [e]

lemma mul_AR_pred (k d : ℕ) :
    (d : ℝ) * StaticProphetSec.AR k (d - 1) = min (k : ℝ) (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp
  · unfold StaticProphetSec.AR
    have hc : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      rw [Nat.cast_sub h]; simp
    rw [hc, mul_min_of_nonneg _ _ (Nat.cast_nonneg d), min_comm, mul_one]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [mul_div_cancel₀ _ this]

lemma sum_pointwise {n : ℕ} (k : ℕ) (X : Fin n → Bool) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, (if X j = true then 1 else 0) *
      StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) =
      min (k : ℝ) (otherCount X i : ℝ) := by
  rw [← mul_AR_pred]
  have : ∀ j ∈ Finset.univ.erase i, (if X j = true then (1 : ℝ) else 0) *
      StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) =
      (if X j = true then (1 : ℝ) else 0) * StaticProphetSec.AR k (otherCount X i - 1) := by
    intro j _; by_cases h : X j = true <;> simp [h]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
  congr 1
  unfold otherCount
  rw [Finset.natCast_card_filter]

end Sol_SCRS_first_correction

open SampleCRS.AlmostGreedy in
theorem solution (n k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ j, p j = (k : ℝ))
    (i : Fin n) (hi : 0 < p i) :
    (k : ℝ) * (∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
      (if X j = true ∧ k ≤ otherCount X i then 1 else 0) /
        ((otherCount X i : ℝ) * ((otherCount X i : ℝ) + 1)))) =
      (∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
        StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) -
          StaticProphetSec.AR k (otherCount X i))) ∧
    (∑ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
      StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) -
        StaticProphetSec.AR k (otherCount X i))) =
      activationE p (fun X => min (k : ℝ) (otherCount X i : ℝ)) -
        ((k : ℝ) - p i) * activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) := by
  open Sol_SCRS_first_correction in
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_left_comm, ← activationE_smul]
    congr 2
    funext X
    exact pointwise1 k _ hk (X j)
  · have hS : ∑ j ∈ Finset.univ.erase i, p j = (k : ℝ) - p i := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hsum]
    have h1 : ∀ j ∈ Finset.univ.erase i, p j * activationE p (fun X =>
        StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0)) -
          StaticProphetSec.AR k (otherCount X i)) =
        activationE p (fun X => (if X j = true then 1 else 0) *
          StaticProphetSec.AR k (otherCount X i - (if X j = true then 1 else 0))) -
        p j * activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) := by
      intro j hj
      rw [activationE_sub, mul_sub, indep p j _ (fun X => G_flip k X (Finset.ne_of_mem_erase hj))]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hS,
      ← activationE_sum]
    congr 2
    funext X
    exact sum_pointwise k X i
