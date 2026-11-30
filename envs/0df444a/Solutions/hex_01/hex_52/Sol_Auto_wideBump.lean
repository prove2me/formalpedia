-- Prove2me | solution 1 for Auto.wideBump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:35.239015+00:00
-- url     : https://prove2.me/submissions/30e3e83a-74bb-4db7-913b-d1911973c722

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (k : ℤ) (hk : k ≤ 2) (t : ℝ)
    (ht : t ∈ Set.Icc ((2 : ℝ) ^ (1 - k)) ((2 : ℝ) ^ (2 - k)))
    (u N : ℝ) (hN : 0 ≤ N) :
    Real.rpow (bracketBump (u - t)) N ≤
      C_wideBump N * Real.rpow 2 (-((k : ℝ) * N)) *
        Real.rpow (bracketBump u) N := by
  have htpos : 0 < t := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).trans_le ht.1
  have hpowone : 1 ≤ (2 : ℝ) ^ (2 - k) := by
    apply one_le_zpow₀
    · norm_num
    · omega
  have hfactor : 1 + t ≤ (2 : ℝ) ^ (3 - k) := by
    calc
      1 + t ≤ 1 + (2 : ℝ) ^ (2 - k) := by gcongr; exact ht.2
      _ ≤ (2 : ℝ) ^ (2 - k) + (2 : ℝ) ^ (2 - k) := by linarith
      _ = (2 : ℝ) ^ (3 - k) := by
        rw [show (3 - k : ℤ) = (2 - k) + 1 by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        ring
  have htri : 1 + |u| ≤ (1 + |u - t|) * (1 + t) := by
    calc
      1 + |u| = 1 + |(u - t) + t| := by congr 2; ring
      _ ≤ 1 + (|u - t| + |t|) := by gcongr; exact abs_add_le _ _
      _ ≤ (1 + |u - t|) * (1 + t) := by
        rw [abs_of_pos htpos]
        nlinarith [abs_nonneg (u - t)]
  have hdenleft : 0 < 1 + |u - t| := by positivity
  have hdenright : 0 < 1 + |u| := by positivity
  have hbase : bracketBump (u - t) ≤ (1 + t) * bracketBump u := by
    rw [bracketBump, bracketBump]
    rw [← div_eq_mul_inv, ← one_div]
    rw [div_le_div_iff₀ hdenleft hdenright]
    simpa [mul_comm] using htri
  have hbrpos (v : ℝ) : 0 < bracketBump v := by
    rw [bracketBump]
    exact inv_pos.mpr (by positivity)
  have hbase' : bracketBump (u - t) ≤ (2 : ℝ) ^ (3 - k) * bracketBump u :=
    hbase.trans (mul_le_mul_of_nonneg_right hfactor (hbrpos u).le)
  have hp : Real.rpow (bracketBump (u - t)) N ≤
      Real.rpow ((2 : ℝ) ^ (3 - k) * bracketBump u) N :=
    Real.rpow_le_rpow (hbrpos _).le hbase' hN
  have hp' : Real.rpow (bracketBump (u - t)) N ≤
      Real.rpow ((2 : ℝ) ^ (3 - k)) N * Real.rpow (bracketBump u) N :=
    hp.trans_eq (Real.mul_rpow (zpow_pos (by norm_num) _).le (hbrpos _).le)
  calc
    Real.rpow (bracketBump (u - t)) N ≤
        Real.rpow ((2 : ℝ) ^ (3 - k)) N * Real.rpow (bracketBump u) N := hp'
    _ = Real.rpow 2 ((3 - (k : ℝ)) * N) * Real.rpow (bracketBump u) N := by
      congr 1
      simpa using
        (Real.rpow_intCast_mul (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2) (3 - k) N).symm
    _ = C_wideBump N * Real.rpow 2 (-((k : ℝ) * N)) *
        Real.rpow (bracketBump u) N := by
      rw [C_wideBump]
      calc
        Real.rpow 2 ((3 - (k : ℝ)) * N) * Real.rpow (bracketBump u) N =
            Real.rpow 2 (3 * N + -((k : ℝ) * N)) * Real.rpow (bracketBump u) N := by
          congr 2
          ring
        _ = (Real.rpow 2 (3 * N) * Real.rpow 2 (-((k : ℝ) * N))) *
            Real.rpow (bracketBump u) N := by
          exact congrArg (fun q : ℝ ↦ q * Real.rpow (bracketBump u) N)
            (Real.rpow_add (x := (2 : ℝ)) (by norm_num : (0 : ℝ) < 2)
              (3 * N) (-((k : ℝ) * N)))
end Auto
