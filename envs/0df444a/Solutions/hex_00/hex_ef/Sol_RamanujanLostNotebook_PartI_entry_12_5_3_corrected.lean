-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_5_3_corrected
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:58:27.789131+00:00
-- url     : https://prove2.me/submissions/263c45d0-58c7-4ef3-8775-54276c0d7261

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_84.hex_45.Def_RNotes_PartI_Chapter12_Entry_12_5_3
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_5_3_corrected`

Title: Corrected full-parameter identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.5.3, p. 283, eq. (12.5.13).
Follows from: `RNotes.PartI.Chapter12.Entry_12_5_3.entry_12_5_3 (q a r) : RNotes.PartI.Chapter12.entry_12_5_3 q a r`, display (12.5.13) with the same correction (`a ^ 2` in both parameters of the third series), statement def `RNotes.PartI.Chapter12.entry_12_5_3`.
Difference: rnote has an extra parameter `r` with `r ^ 2 = q` and writes the second series as `r * ∑' n, r ^ ((2 * n + 1) ^ 2) / ...`; the node has no `r` and writes `∑' n, q ^ (2 * n ^ 2 + 2 * n + 1) / ...`. Choose any complex square root `r` of `q`; then `r * r ^ ((2 * n + 1) ^ 2) = q ^ (2 * n ^ 2 + 2 * n + 1)`.
Difference: the six rnote factor conditions follow from the node's `hd0`, `hd1`, `hd2`, and its two theta conditions from `hd3`.
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: argument forms `-(q ^ 8 / a ^ 2)`, `-(a * q)` versus `-(q ^ 8) / (a ^ 2)`, `-a * q` and similar.
Difference: the rnote statement uses the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `pinf` is `qPochhammerInfinity`, the same product as platform `qPochInf` (name only).
Difference: statement-layer `RNotes.PartI.Chapter12.phi` sums `q ^ (n ^ 2)` with an integer exponent (zpow); platform `thetaPhi` uses `n.natAbs ^ 2`; termwise equal. `RNotes.PartI.Chapter12.psi` has the same formula as `thetaPsi`.
Difference: statement-layer `RNotes.PartI.Chapter12.theta` uses integer exponents (zpow); platform `ramanujanTheta` uses `Int.toNat` of the same nonnegative exponents; termwise equal.
-/
namespace RamanujanLostNotebook.PartI
private theorem p1253_qPoch (x Q : ℂ) (n : ℕ) :
    qPoch x Q n = RNotes.Upstream.finiteQPoch x Q n :=
  (RNotes.finiteQPoch_eq_prod_range x Q n).symm

private theorem p1253_inf (x Q : ℂ) :
    qPochInf x Q = RNotes.qPochhammerInfinity x Q := rfl

private theorem p1253_theta (x y : ℂ) :
    ramanujanTheta x y = RNotes.PartI.Chapter12.theta x y := by
  unfold ramanujanTheta RNotes.PartI.Chapter12.theta
  apply tsum_congr
  intro n
  change x ^ RNotes.thetaForwardExponent n * y ^ RNotes.thetaBackwardExponent n =
    x ^ RNotes.thetaForwardInteger n * y ^ RNotes.thetaBackwardInteger n
  rw [← RNotes.thetaForwardExponent_cast, ← RNotes.thetaBackwardExponent_cast]
  <;> simp only [zpow_natCast]

private theorem p1253_phi (x : ℂ) :
    thetaPhi x = RNotes.PartI.Chapter12.phi x := by
  unfold thetaPhi RNotes.PartI.Chapter12.phi
  apply tsum_congr
  intro n
  have hn : (n ^ 2 : ℤ) = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    simpa only [pow_two] using (Int.natAbs_mul_self (a := n)).symm
  rw [hn, zpow_natCast]

private theorem p1253_prefix_ne (x Q : ℂ)
    (h : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q (n + 1) ≠ 0) :
    ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0 := by
  intro n
  cases n with
  | zero =>
      rw [RNotes.Upstream.finiteQPoch_zero]
      exact one_ne_zero
  | succ n => exact h n

private theorem p1253_factor_ne (x Q : ℂ)
    (h : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0) (k : ℕ) :
    1 - x * Q ^ k ≠ 0 := by
  intro hz
  apply h (k + 1)
  rw [RNotes.Upstream.finiteQPoch_succ, hz, mul_zero]

private theorem p1253_disk_pow (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ)
    (hm : m ≠ 0) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm

private theorem p1253_square_ge (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
      have h := Nat.mul_le_mul_left (n + 1) (show 1 ≤ n + 1 by omega)
      simpa [pow_two] using h

private theorem p1253_series_summable (q Q x y : ℂ)
    (e i j : ℕ → ℕ) (hq : ‖q‖ < 1) (hQ : ‖Q‖ < 1)
    (hx : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0)
    (hy : ∀ n : ℕ, RNotes.Upstream.finiteQPoch y Q n ≠ 0)
    (he : ∀ n : ℕ, n ≤ e n) :
    Summable (fun n : ℕ =>
      q ^ (e n) /
        (RNotes.Upstream.finiteQPoch x Q (i n) *
          RNotes.Upstream.finiteQPoch y Q (j n))) := by
  have hxinf := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch x Q hQ hx
  have hyinf := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch y Q hQ hy
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound x Q hQ hxinf
  obtain ⟨D, hD⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound y Q hQ hyinf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hs : Summable (fun n : ℕ => (C * D) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  apply hs.of_norm_bounded
  intro n
  have hp : ‖q‖ ^ (e n) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)
  have hprod :
      ‖(RNotes.Upstream.finiteQPoch x Q (i n))⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch y Q (j n))⁻¹‖ ≤ C * D :=
    mul_le_mul (hC (i n)) (hD (j n)) (norm_nonneg _) hC0
  calc
    ‖q ^ (e n) /
        (RNotes.Upstream.finiteQPoch x Q (i n) *
          RNotes.Upstream.finiteQPoch y Q (j n))‖ =
        ‖q‖ ^ (e n) *
          (‖(RNotes.Upstream.finiteQPoch x Q (i n))⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch y Q (j n))⁻¹‖) := by
      simp only [div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    _ ≤ ‖q‖ ^ n * (C * D) :=
      mul_le_mul hp hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (pow_nonneg (norm_nonneg q) n)
    _ = (C * D) * ‖q‖ ^ n := mul_comm _ _

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution
    (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ,
      qPoch (-(a ^ 2)) (q ^ 8) (n + 1) *
        qPoch (-(q ^ 8) / (a ^ 2)) (q ^ 8) n ≠ 0)
    (hd1 : ∀ n : ℕ,
      qPoch (-a * q) (q ^ 2) (n + 1) *
        qPoch (-q / a) (q ^ 2) (n + 1) ≠ 0)
    (hd2 : ∀ n : ℕ,
      qPoch (-(a ^ 2) * (q ^ 4)) (q ^ 8) (n + 1) *
        qPoch (-(q ^ 4) / (a ^ 2)) (q ^ 8) (n + 1) ≠ 0)
    (hd3 : a * ramanujanTheta (a * q) (q / a) *
      ramanujanTheta ((a ^ 2) * (q ^ 4)) (1 / (a ^ 2)) ≠ 0) :
    let s0 : ℕ → ℂ := fun n =>
      q ^ (8 * n ^ 2) /
        (qPoch (-(a ^ 2)) (q ^ 8) (n + 1) *
          qPoch (-(q ^ 8) / (a ^ 2)) (q ^ 8) n)
    let s1 : ℕ → ℂ := fun n =>
      q ^ (2 * n ^ 2 + 2 * n + 1) /
        (qPoch (-a * q) (q ^ 2) (n + 1) *
          qPoch (-q / a) (q ^ 2) (n + 1))
    let s2 : ℕ → ℂ := fun n =>
      q ^ (2 * (2 * n + 1) ^ 2) /
        (qPoch (-(a ^ 2) * (q ^ 4)) (q ^ 8) (n + 1) *
          qPoch (-(q ^ 4) / (a ^ 2)) (q ^ 8) (n + 1))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      a * (∑' n : ℕ, s0 n) =
        (∑' n : ℕ, s1 n) + q * (∑' n : ℕ, s2 n) +
          thetaPhi (-(q ^ 4)) ^ 2 * qPochInf (q ^ 4) (q ^ 4) /
            (a * ramanujanTheta (a * q) (q / a) *
              ramanujanTheta ((a ^ 2) * (q ^ 4)) (1 / (a ^ 2))) := by
  have hneg0 : -(q ^ 8) / (a ^ 2) = -(q ^ 8 / a ^ 2) := by ring
  have hneg1 : -a * q = -(a * q) := by ring
  have hneg2 : -q / a = -(q / a) := by ring
  have hneg3 : -(a ^ 2) * q ^ 4 = -(a ^ 2 * q ^ 4) := by ring
  have hneg4 : -(q ^ 4) / (a ^ 2) = -(q ^ 4 / a ^ 2) := by ring
  simp only [p1253_qPoch, hneg0, hneg1, hneg2, hneg3, hneg4,
    p1253_theta, p1253_phi, p1253_inf] at hd0 hd1 hd2 hd3 ⊢
  have hA : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(a ^ 2)) (q ^ 8) n ≠ 0 := by
    apply p1253_prefix_ne
    intro n hz
    apply hd0 n
    rw [hz, zero_mul]
  have hB : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(q ^ 8 / a ^ 2)) (q ^ 8) n ≠ 0 := by
    intro n hz
    apply hd0 n
    rw [hz, mul_zero]
  have hC : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(a * q)) (q ^ 2) n ≠ 0 := by
    apply p1253_prefix_ne
    intro n hz
    apply hd1 n
    rw [hz, zero_mul]
  have hD : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(q / a)) (q ^ 2) n ≠ 0 := by
    apply p1253_prefix_ne
    intro n hz
    apply hd1 n
    rw [hz, mul_zero]
  have hE : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(a ^ 2 * q ^ 4)) (q ^ 8) n ≠ 0 := by
    apply p1253_prefix_ne
    intro n hz
    apply hd2 n
    rw [hz, zero_mul]
  have hF : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(q ^ 4 / a ^ 2)) (q ^ 8) n ≠ 0 := by
    apply p1253_prefix_ne
    intro n hz
    apply hd2 n
    rw [hz, mul_zero]
  have h2 := p1253_disk_pow q hq 2 (by norm_num)
  have h8 := p1253_disk_pow q hq 8 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact p1253_series_summable q (q ^ 8) (-(a ^ 2)) (-(q ^ 8 / a ^ 2))
      (fun n => 8 * n ^ 2) (fun n => n + 1) id hq h8 hA hB
      (fun n => by have h := p1253_square_ge n; omega)
  · exact p1253_series_summable q (q ^ 2) (-(a * q)) (-(q / a))
      (fun n => 2 * n ^ 2 + 2 * n + 1) (fun n => n + 1) (fun n => n + 1)
      hq h2 hC hD (fun n => by omega)
  · exact p1253_series_summable q (q ^ 8) (-(a ^ 2 * q ^ 4)) (-(q ^ 4 / a ^ 2))
      (fun n => 2 * (2 * n + 1) ^ 2) (fun n => n + 1) (fun n => n + 1)
      hq h8 hE hF (fun n => by
        have h := p1253_square_ge (2 * n + 1)
        omega)
  · have ht1 : RNotes.PartI.Chapter12.theta (a * q) (q / a) ≠ 0 := by
      intro hz
      apply hd3
      rw [hz, mul_zero, zero_mul]
    have ht2 : RNotes.PartI.Chapter12.theta (a ^ 2 * q ^ 4) (1 / a ^ 2) ≠ 0 := by
      intro hz
      apply hd3
      rw [hz, mul_zero]
    have hcond : ∀ k : ℕ, 1 + a ^ 2 * q ^ (8 * k) ≠ 0 ∧
        1 + q ^ (8 * k + 8) / a ^ 2 ≠ 0 ∧
        1 + a * q ^ (2 * k + 1) ≠ 0 ∧
        1 + q ^ (2 * k + 1) / a ≠ 0 ∧
        1 + a ^ 2 * q ^ (8 * k + 4) ≠ 0 ∧
        1 + q ^ (8 * k + 4) / a ^ 2 ≠ 0 := by
      intro k
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show 1 + a ^ 2 * q ^ (8 * k) =
          1 - (-(a ^ 2)) * (q ^ 8) ^ k by
            rw [pow_mul]
            ring]
        exact p1253_factor_ne _ _ hA k
      · rw [show 1 + q ^ (8 * k + 8) / a ^ 2 =
          1 - (-(q ^ 8 / a ^ 2)) * (q ^ 8) ^ k by
            simp only [pow_add, pow_mul]
            ring]
        exact p1253_factor_ne _ _ hB k
      · rw [show 1 + a * q ^ (2 * k + 1) =
          1 - (-(a * q)) * (q ^ 2) ^ k by
            simp only [pow_add, pow_mul, pow_one]
            ring]
        exact p1253_factor_ne _ _ hC k
      · rw [show 1 + q ^ (2 * k + 1) / a =
          1 - (-(q / a)) * (q ^ 2) ^ k by
            simp only [pow_add, pow_mul, pow_one]
            ring]
        exact p1253_factor_ne _ _ hD k
      · rw [show 1 + a ^ 2 * q ^ (8 * k + 4) =
          1 - (-(a ^ 2 * q ^ 4)) * (q ^ 8) ^ k by
            simp only [pow_add, pow_mul]
            ring]
        exact p1253_factor_ne _ _ hE k
      · rw [show 1 + q ^ (8 * k + 4) / a ^ 2 =
          1 - (-(q ^ 4 / a ^ 2)) * (q ^ 8) ^ k by
            simp only [pow_add, pow_mul]
            ring]
        exact p1253_factor_ne _ _ hF k
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2)
    have hi := RNotes.PartI.Chapter12.Entry_12_5_3.entry_12_5_3 q a r
    unfold RNotes.PartI.Chapter12.entry_12_5_3 at hi
    have he := hi ⟨hq, ha, hr, hcond, ht1, ht2⟩
    have hsum1 :
        r * (∑' n : ℕ, r ^ ((2 * n + 1) ^ 2) /
          (RNotes.Upstream.finiteQPoch (-(a * q)) (q ^ 2) (n + 1) *
            RNotes.Upstream.finiteQPoch (-(q / a)) (q ^ 2) (n + 1))) =
        (∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n + 1) /
          (RNotes.Upstream.finiteQPoch (-(a * q)) (q ^ 2) (n + 1) *
            RNotes.Upstream.finiteQPoch (-(q / a)) (q ^ 2) (n + 1))) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      have hpow : r * r ^ ((2 * n + 1) ^ 2) = q ^ (2 * n ^ 2 + 2 * n + 1) := by
        calc
          _ = r ^ ((2 * n + 1) ^ 2 + 1) := (pow_succ' _ _).symm
          _ = r ^ (2 * (2 * n ^ 2 + 2 * n + 1)) :=
            congrArg (fun m : ℕ => r ^ m) (by ring)
          _ = _ := by rw [pow_mul, hr]
      rw [← mul_div_assoc, hpow]
    rw [hsum1] at he
    exact he
