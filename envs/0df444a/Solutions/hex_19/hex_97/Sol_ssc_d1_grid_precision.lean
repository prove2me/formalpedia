-- Prove2me | solution 1 for ssc_d1_grid_precision
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:06.742803+00:00
-- url     : https://prove2.me/submissions/bac20277-e274-4da8-b4b6-26619741fc9f

import Definitions.hex_44.hex_b0.Def_SscDyadic
import Definitions.hex_c4.hex_60.Def_SscHermite
import Theorems.hex_25.hex_ee.Thm_ssc_d1_grid_hermite_weight
import Theorems.hex_49.hex_12.Thm_ssc_d1_hermite_precision
private theorem argumentBound (z : ℤ) (n : ℕ) :
    padicNorm 2 (-(z:ℚ)/(2:ℚ)^n) ≤ (2:ℚ)^n := by
  have den : padicNorm 2 ((2:ℚ)^n) = ((2:ℚ)^n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, padicNorm.mul,ih]
      have base : padicNorm 2 (2:ℚ) = (2:ℚ)⁻¹ := padicNorm.padicNorm_p (by decide : 1 < 2)
      rw [base, mul_inv_rev]
      ring
  rw [padicNorm.div,padicNorm.neg,den,div_inv_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (padicNorm.of_int z)

theorem solution {a : ℕ} (u M p : ℕ) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) (exact approx : Ssc.D1.Grid a → ℕ → ℚ) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    let weight := Ssc.D1.gridWeight rep u h
    let argument := fun t => -(rep t : ℚ)/(2:ℚ)^(a+1)
    (∀ t ∈ nodes, ∀ j < order t, padicNorm 2 (approx t j - exact t j) ≤
      1/(2:ℚ)^(p+8*h*(D t)+8*M*(a+1))) →
    padicNorm 2 (Ssc.D1.combineJets nodes order weight argument approx -
      Ssc.D1.combineJets nodes order weight argument exact) ≤ 1/(2:ℚ)^p := by
  let h := (3*M+u-1)/u
  let order := fun t : Ssc.D1.Grid a => h*(u-Ssc.D1.gridLevel t)
  let D := fun t : Ssc.D1.Grid a => 2^(a-Ssc.D1.gridLevel t)
  let nodes := (Finset.univ.erase (0:Ssc.D1.Grid a)).filter (fun t => 0 < order t)
  intro precision
  apply ssc_d1_hermite_precision nodes order D p h M a
  · intro t _
    have hm : h*u ≤ 3*M+u-1 := Nat.div_mul_le_self _ _
    exact (Nat.mul_le_mul_left h (Nat.sub_le _ _)).trans (by omega)
  · intro t ht
    exact ssc_d1_grid_hermite_weight t (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1 rep lift u h
  · exact fun t _ => argumentBound (rep t) (a+1)
