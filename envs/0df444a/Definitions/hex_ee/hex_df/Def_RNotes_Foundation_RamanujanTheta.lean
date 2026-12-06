-- Prove2me | Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
-- name    : RNotes_Foundation_RamanujanTheta
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:57:46.54047+00:00
-- url     : https://prove2.me/theorems/eedfe005-c72c-5180-b810-ad5e5a6336a5
-- title:
--   Lost Notebook formalization support module Foundation.RamanujanTheta
-- statement:
--   Support module `RNotes.Foundation.RamanujanTheta` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 38 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.RamanujanTheta of the rnote repository at 163a232e.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib.Algebra.Field.NegOnePow

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Ramanujan's direct two-parameter theta function

The direct exponent convention avoids square-root choices when translating
`f(a,b)` into a `q,z` theta parametrization.
-/

namespace RNotes

open Filter Topology

/-- Exponent of `a` in the `n`th bilateral term of Ramanujan's `f(a,b)`. -/
def thetaForwardExponent (n : ℤ) : ℕ :=
  Int.toNat (n * (n + 1) / 2)

/-- Exponent of `b` in the `n`th bilateral term of Ramanujan's `f(a,b)`. -/
def thetaBackwardExponent (n : ℤ) : ℕ :=
  Int.toNat (n * (n - 1) / 2)

def ramanujanThetaTerm (a b : ℂ) (n : ℤ) : ℂ :=
  a ^ thetaForwardExponent n * b ^ thetaBackwardExponent n

/-- Raw bilateral sum. Public analytic theorems also require `ThetaSummable`. -/
noncomputable def ramanujanTheta (a b : ℂ) : ℂ :=
  ∑' n : ℤ, ramanujanThetaTerm a b n

def ThetaSummable (a b : ℂ) : Prop :=
  Summable (ramanujanThetaTerm a b)

/-! ## Unilateral decomposition and convergence -/

/-- Integer-valued form of the forward triangular exponent. -/
def thetaForwardInteger (n : ℤ) : ℤ :=
  n * (n + 1) / 2

/-- Integer-valued form of the backward triangular exponent. -/
def thetaBackwardInteger (n : ℤ) : ℤ :=
  n * (n - 1) / 2

theorem thetaForwardInteger_nonneg (n : ℤ) : 0 ≤ thetaForwardInteger n := by
  apply Int.ediv_nonneg _ (by norm_num)
  by_cases hn : 0 ≤ n
  · exact mul_nonneg hn (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem thetaBackwardInteger_nonneg (n : ℤ) : 0 ≤ thetaBackwardInteger n := by
  apply Int.ediv_nonneg _ (by norm_num)
  by_cases hn : 0 ≤ n
  · by_cases hz : n = 0
    · simp [hz]
    · exact mul_nonneg hn (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem thetaForwardExponent_cast (n : ℤ) :
    ((thetaForwardExponent n : ℕ) : ℤ) = thetaForwardInteger n :=
  Int.toNat_of_nonneg (thetaForwardInteger_nonneg n)

theorem thetaBackwardExponent_cast (n : ℤ) :
    ((thetaBackwardExponent n : ℕ) : ℤ) = thetaBackwardInteger n :=
  Int.toNat_of_nonneg (thetaBackwardInteger_nonneg n)

@[simp] theorem thetaForwardExponent_natCast (n : ℕ) :
    thetaForwardExponent (n : ℤ) = n * (n + 1) / 2 := by
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 2 :=
    Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaForwardExponent (n : ℤ) : ℕ) : ℤ) =
      (n * ((n : ℤ) + 1) / 2).toNat by rfl]
  rw [Int.toNat_of_nonneg hnonneg]
  simp

@[simp] theorem thetaBackwardExponent_natCast (n : ℕ) :
    thetaBackwardExponent (n : ℤ) = n * (n - 1) / 2 := by
  have hprod : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact mul_nonneg (by omega) (by omega)
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 :=
    Int.ediv_nonneg hprod (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaBackwardExponent (n : ℤ) : ℕ) : ℤ) =
      (n * ((n : ℤ) - 1) / 2).toNat by rfl]
  rw [Int.toNat_of_nonneg hnonneg]
  cases n <;> simp

@[simp] theorem thetaForwardExponent_neg_natCast (n : ℕ) :
    thetaForwardExponent (-(n : ℤ)) = n * (n - 1) / 2 := by
  have hprod : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact mul_nonneg (by omega) (by omega)
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 :=
    Int.ediv_nonneg hprod (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaForwardExponent (-(n : ℤ)) : ℕ) : ℤ) =
      ((-(n : ℤ)) * (-(n : ℤ) + 1) / 2).toNat by rfl]
  have heq :
      (-(n : ℤ)) * (-(n : ℤ) + 1) / 2 =
        (n : ℤ) * ((n : ℤ) - 1) / 2 := by
    congr 1
    ring
  rw [heq, Int.toNat_of_nonneg hnonneg]
  cases n <;> simp

@[simp] theorem thetaBackwardExponent_neg_natCast (n : ℕ) :
    thetaBackwardExponent (-(n : ℤ)) = n * (n + 1) / 2 := by
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 2 :=
    Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaBackwardExponent (-(n : ℤ)) : ℕ) : ℤ) =
      ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2).toNat by rfl]
  have heq :
      (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 =
        (n : ℤ) * ((n : ℤ) + 1) / 2 := by
    congr 1
    ring
  rw [heq, Int.toNat_of_nonneg hnonneg]
  simp

/-- One unilateral tail of a direct Ramanujan theta series. -/
def thetaNatTerm (c q : ℂ) (n : ℕ) : ℂ :=
  c ^ n * q ^ Nat.choose n 2

theorem choose_two_succ (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

theorem forward_triangular_eq_choose_add (n : ℕ) :
    n * (n + 1) / 2 = Nat.choose n 2 + n := by
  calc
    n * (n + 1) / 2 = Nat.choose (n + 1) 2 := by
      rw [Nat.choose_two_right]
      simp [Nat.mul_comm]
    _ = Nat.choose n 2 + n := choose_two_succ n

theorem thetaNatTerm_succ (c q : ℂ) (n : ℕ) :
    thetaNatTerm c q (n + 1) = (c * q ^ n) * thetaNatTerm c q n := by
  rw [thetaNatTerm, thetaNatTerm, choose_two_succ, pow_succ, pow_add]
  ring

/--
The quadratic unilateral tail is summable for `‖q‖ < 1`.

This is the elementary ratio estimate used for both tails of `f(a,b)`.
-/
theorem summable_thetaNatTerm (c q : ℂ) (hq : ‖q‖ < 1) :
    Summable (thetaNatTerm c q) := by
  refine summable_of_ratio_norm_eventually_le (by norm_num : (1 / 2 : ℝ) < 1) ?_
  have hqpow : Tendsto (fun n : ℕ => ‖q‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hscale : Tendsto (fun n : ℕ => ‖c‖ * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hqpow :
      Tendsto (fun n : ℕ => ‖c‖ * ‖q‖ ^ n) atTop (𝓝 (‖c‖ * 0)))
  have hev : ∀ᶠ n : ℕ in atTop, ‖c‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) :=
    hscale.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev] with n hn
  calc
    ‖thetaNatTerm c q (n + 1)‖ =
        (‖c‖ * ‖q‖ ^ n) * ‖thetaNatTerm c q n‖ := by
          simp [thetaNatTerm_succ, norm_pow]
    _ ≤ (1 / 2 : ℝ) * ‖thetaNatTerm c q n‖ :=
      mul_le_mul_of_nonneg_right hn (norm_nonneg _)

theorem ramanujanThetaTerm_natCast (a b : ℂ) (n : ℕ) :
    ramanujanThetaTerm a b (n : ℤ) = thetaNatTerm a (a * b) n := by
  rw [ramanujanThetaTerm, thetaForwardExponent_natCast,
    thetaBackwardExponent_natCast, forward_triangular_eq_choose_add,
    ← Nat.choose_two_right]
  simp only [thetaNatTerm, pow_add, mul_pow]
  ring

theorem ramanujanThetaTerm_neg_natCast (a b : ℂ) (n : ℕ) :
    ramanujanThetaTerm a b (-(n : ℤ)) = thetaNatTerm b (a * b) n := by
  rw [ramanujanThetaTerm, thetaForwardExponent_neg_natCast,
    thetaBackwardExponent_neg_natCast, forward_triangular_eq_choose_add,
    ← Nat.choose_two_right]
  simp only [thetaNatTerm, pow_add, mul_pow]
  ring

/-- The source condition `‖ab‖ < 1` implies absolute summability of `f(a,b)`. -/
theorem thetaSummable_of_norm_mul_lt_one (a b : ℂ) (hab : ‖a * b‖ < 1) :
    ThetaSummable a b := by
  rw [ThetaSummable, summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (summable_thetaNatTerm a (a * b) hab).congr fun n =>
      (ramanujanThetaTerm_natCast a b n).symm
  · exact (summable_thetaNatTerm b (a * b) hab).congr fun n =>
      (ramanujanThetaTerm_neg_natCast a b n).symm

/-! ## Degenerate parameters -/

/--
Away from the indices `0` and `1`, the backward triangular exponent is
strictly positive.  This identifies the two terms that survive when the
second theta parameter is zero.
-/
private theorem thetaBackwardExponent_pos_of_ne_zero_one
    (n : ℤ) (hzero : n ≠ 0) (hone : n ≠ 1) :
    0 < thetaBackwardExponent n := by
  have hprod : 0 < n * (n - 1) := by
    by_cases hn : n < 0
    · nlinarith
    · have hnnonneg : 0 ≤ n := by omega
      have htwo : 2 ≤ n := by omega
      nlinarith
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  have hint : 0 < thetaBackwardInteger n := by
    exact Int.ediv_pos_of_pos_of_dvd hprod (by norm_num) hdiv
  have hcast : (0 : ℤ) < (thetaBackwardExponent n : ℤ) := by
    rw [thetaBackwardExponent_cast]
    exact hint
  exact_mod_cast hcast

/--
At a zero second parameter, only the bilateral indices `0` and `1` survive,
so Ramanujan's theta function specializes to `1 + a`.
-/
theorem ramanujanTheta_right_zero (a : ℂ) :
    ramanujanTheta a 0 = 1 + a := by
  rw [ramanujanTheta, tsum_eq_sum (s := {0, 1})]
  · norm_num [ramanujanThetaTerm, thetaForwardExponent,
      thetaBackwardExponent]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have hbackward : 0 < thetaBackwardExponent n :=
      thetaBackwardExponent_pos_of_ne_zero_one n
        (fun h => hn (Or.inl h))
        (fun h => hn (Or.inr h))
    rw [ramanujanThetaTerm,
      zero_pow (Nat.ne_of_gt hbackward)]
    simp

/-! ## The exceptional specialization `f(-1,b)` -/

theorem neg_one_pow_thetaForwardExponent (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent n =
      ((thetaForwardInteger n).negOnePow : ℂ) := by
  rw [← zpow_natCast, thetaForwardExponent_cast]
  exact (Int.cast_negOnePow ℂ (thetaForwardInteger n)).symm

theorem thetaForwardInteger_one_sub (n : ℤ) :
    thetaForwardInteger (1 - n) = thetaForwardInteger n + (1 - 2 * n) := by
  calc
    thetaForwardInteger (1 - n) =
        (2 * (1 - 2 * n) + n * (n + 1)) / 2 := by
          unfold thetaForwardInteger
          congr 1
          ring
    _ = (1 - 2 * n) + n * (n + 1) / 2 := by
      rw [Int.mul_add_ediv_left _ _ (by norm_num)]
    _ = thetaForwardInteger n + (1 - 2 * n) := by
      unfold thetaForwardInteger
      abel

theorem thetaBackwardInteger_one_sub (n : ℤ) :
    thetaBackwardInteger (1 - n) = thetaBackwardInteger n := by
  unfold thetaBackwardInteger
  congr 1
  ring

theorem thetaForwardInteger_neg (n : ℤ) :
    thetaForwardInteger (-n) = thetaBackwardInteger n := by
  unfold thetaForwardInteger thetaBackwardInteger
  congr 1
  ring

theorem thetaBackwardInteger_neg (n : ℤ) :
    thetaBackwardInteger (-n) = thetaForwardInteger n := by
  unfold thetaForwardInteger thetaBackwardInteger
  congr 1
  ring

theorem thetaForwardExponent_neg (n : ℤ) :
    thetaForwardExponent (-n) = thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardInteger_neg]

theorem thetaBackwardExponent_neg (n : ℤ) :
    thetaBackwardExponent (-n) = thetaForwardExponent n := by
  apply Int.ofNat_inj.mp
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardInteger_neg]

/-- Negating the bilateral index exchanges the two theta parameters. -/
theorem ramanujanThetaTerm_swap_neg (a b : ℂ) (n : ℤ) :
    ramanujanThetaTerm a b (-n) = ramanujanThetaTerm b a n := by
  rw [ramanujanThetaTerm, ramanujanThetaTerm,
    thetaForwardExponent_neg, thetaBackwardExponent_neg]
  ring

theorem neg_one_pow_thetaForwardExponent_one_sub (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (1 - n) =
      -((-1 : ℂ) ^ thetaForwardExponent n) := by
  rw [neg_one_pow_thetaForwardExponent, neg_one_pow_thetaForwardExponent,
    thetaForwardInteger_one_sub, Int.negOnePow_add]
  have hodd : (1 - 2 * n).negOnePow = -1 := by
    rw [show 1 - 2 * n = 2 * (-n) + 1 by ring,
      Int.negOnePow_two_mul_add_one]
  rw [hodd]
  norm_num

/-- The fixed-point-free involution that pairs the terms of `f(-1,b)`. -/
def thetaOneSubEquiv : ℤ ≃ ℤ where
  toFun n := 1 - n
  invFun n := 1 - n
  left_inv n := by
    dsimp
    ring
  right_inv n := by
    dsimp
    ring

theorem ramanujanThetaTerm_neg_one_oneSub (b : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-1) b (thetaOneSubEquiv n) =
      -ramanujanThetaTerm (-1) b n := by
  change (-1 : ℂ) ^ thetaForwardExponent (1 - n) *
      b ^ thetaBackwardExponent (1 - n) =
    -((-1 : ℂ) ^ thetaForwardExponent n * b ^ thetaBackwardExponent n)
  rw [neg_one_pow_thetaForwardExponent_one_sub,
    show thetaBackwardExponent (1 - n) = thetaBackwardExponent n by
      apply Int.ofNat_inj.mp
      rw [thetaBackwardExponent_cast, thetaBackwardExponent_cast,
        thetaBackwardInteger_one_sub]]
  ring

theorem ramanujanTheta_neg_one_of_summable (b : ℂ) (hs : ThetaSummable (-1) b) :
    ramanujanTheta (-1) b = 0 := by
  let f : ℤ → ℂ := ramanujanThetaTerm (-1) b
  have hreindex : (∑' n : ℤ, f (thetaOneSubEquiv n)) = ∑' n : ℤ, f n :=
    thetaOneSubEquiv.tsum_eq f
  have hneg : (∑' n : ℤ, f (thetaOneSubEquiv n)) = -(∑' n : ℤ, f n) := by
    have hsum :
        HasSum (fun n : ℤ => f (thetaOneSubEquiv n)) (-(∑' n : ℤ, f n)) := by
      exact HasSum.congr_fun hs.hasSum.neg fun n =>
        ramanujanThetaTerm_neg_one_oneSub b n
    exact hsum.tsum_eq
  have hself : (∑' n : ℤ, f n) = -(∑' n : ℤ, f n) :=
    hreindex.symm.trans hneg
  have htwo : (2 : ℂ) * (∑' n : ℤ, f n) = 0 := by
    calc
      (2 : ℂ) * (∑' n : ℤ, f n) =
          (∑' n : ℤ, f n) + ∑' n : ℤ, f n := two_mul _
      _ = -(∑' n : ℤ, f n) + ∑' n : ℤ, f n :=
        congrArg (fun z : ℂ => z + ∑' n : ℤ, f n) hself
      _ = 0 := neg_add_cancel _
  unfold ramanujanTheta
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- For `‖b‖ < 1`, the denominator specialization `f(-1,b)` vanishes. -/
theorem ramanujanTheta_neg_one (b : ℂ) (hb : ‖b‖ < 1) :
    ramanujanTheta (-1) b = 0 := by
  apply ramanujanTheta_neg_one_of_summable
  apply thetaSummable_of_norm_mul_lt_one
  simpa using hb

end RNotes


