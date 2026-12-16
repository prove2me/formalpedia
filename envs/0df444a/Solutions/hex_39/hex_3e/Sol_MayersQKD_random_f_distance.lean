-- Prove2me | solution 1 for MayersQKD.random_f_distance
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:28:40.538932+00:00
-- url     : https://prove2.me/submissions/e8db6e8e-e305-47ad-a93e-b2eceb62ca54

import Mathlib
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_11.hex_7b.Def_MayersQKD_Bits

open MayersQKD

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private noncomputable def hit {n : ℕ} (d : ℝ) (x : Word n) : ℝ :=
  if (hammingNorm x : ℝ) ≤ d then 1 else 0

private lemma ball (n : ℕ) (p : ℝ) (hp : 0 < p) (hh : p ≤ 1/2) :
    ∑ x : Word n, hit (p*n) x ≤ (2:ℝ) ^ (WildeQIT.binaryEntropy p * n) := by
  have hq : 0 < 1-p := by linarith
  let f (i : Fin n) (z : ZMod 2) := if z ≠ 0 then p else 1-p
  have hf (i : Fin n) (z : ZMod 2) : 0 < f i z := by unfold f; split <;> assumption
  have hs : ∑ x : Word n, ∏ i, f i (x i) = 1 := by
    rw [← Fintype.prod_sum f]
    apply Finset.prod_eq_one
    intro i _
    rw [← (ZMod.finEquiv 2).toEquiv.sum_comp (f i), Fin.sum_univ_two]
    change f i 0 + f i 1 = 1
    simp [f]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← mul_one ((2:ℝ) ^ (WildeQIT.binaryEntropy p * n)), ← hs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hprod := Finset.prod_pos (s := Finset.univ) (fun i _ => hf i (x i))
  unfold hit
  split
  · rename_i hx
    apply (Real.log_le_log_iff (by norm_num) (by positivity)).mp
    rw [Real.log_one, Real.log_mul (by positivity) hprod.ne', Real.log_rpow (by norm_num),
      Real.log_prod (fun i _ => (hf i (x i)).ne')]
    have he : ∑ i, Real.log (f i (x i)) =
        (hammingNorm x : ℝ) * (Real.log p - Real.log (1-p)) + n * Real.log (1-p) := by
      unfold hammingNorm
      rw [← Finset.sum_boole, Finset.sum_mul]
      have hconst : (n : ℝ) * Real.log (1-p) = ∑ _i : Fin n, Real.log (1-p) := by simp
      rw [hconst, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x i = 0 <;> simp [f, hi]
    have ent : WildeQIT.binaryEntropy p * Real.log 2 =
        -(p * Real.log p) - (1-p)*Real.log (1-p) := by
      unfold WildeQIT.binaryEntropy Real.logb
      field_simp
    rw [he, mul_right_comm (WildeQIT.binaryEntropy p), ent]
    have hle := Real.log_le_log hp (show p ≤ 1-p by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hle)]
  · positivity

private lemma uniform {r m n : ℕ} (w : Fin r ⊕ Fin m → ZMod 2) (hw : w ≠ 0) (a : Word n) (d : ℝ) :
    (∑ K : HashMatrix r m n, hit d (a + Matrix.vecMul w K)) * (2:ℝ)^n =
      (2:ℝ)^((r+m)*n) * ∑ x : Word n, hit d x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  let T (x : Word n) : HashMatrix r m n := Matrix.of fun j k => if j = i then (w i)⁻¹ * x k else 0
  have ht (x : Word n) : Matrix.vecMul w (T x) = x := by
    funext k
    simp [Matrix.vecMul, dotProduct, T, mul_ite, hi]
  have hc : (Fintype.card (HashMatrix r m n) : ℝ) = 2^((r+m)*n) := by
    change (Fintype.card ((Fin r ⊕ Fin m) → Fin n → ZMod 2) : ℝ) = _
    simp [ZMod.card, ← pow_mul, Nat.mul_comm]
  let g := fun K : HashMatrix r m n => hit d (a + Matrix.vecMul w K)
  calc
    _ = ∑ x : Word n, ∑ K : HashMatrix r m n, g (K + T x) := by
      have h (x : Word n) : ∑ K, g (K + T x) = ∑ K, g K := Equiv.sum_comp (Equiv.addRight (T x)) g
      simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [Word, ZMod.card, g, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      have h (K : HashMatrix r m n) : ∑ x, g (K + T x) = ∑ x : Word n, hit d x := by
        simp only [g, Matrix.vecMul_add, ht, ← add_assoc]
        exact Equiv.sum_comp (Equiv.addLeft (a + Matrix.vecMul w K)) (hit d)
      simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]

open Classical in
theorem solution (N r m : ℕ) (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    ((Finset.univ.filter fun f : HashMatrix r m N =>
        ∃ y : Fin r ⊕ Fin m → ZMod 2, y ≠ 0 ∧ (hammingNorm (Matrix.vecMul y f) : ℝ) ≤ d * N).card : ℝ) /
      (2 : ℝ) ^ ((r + m) * N) ≤
    (2 : ℝ) ^ ((r : ℝ) + m + (WildeQIT.binaryEntropy d - 1) * N) := by
  let W := (Finset.univ : Finset (Fin r ⊕ Fin m → ZMod 2)).erase 0
  let b (f : HashMatrix r m N) (y : Fin r ⊕ Fin m → ZMod 2) :=
    hit (d*N) (Matrix.vecMul y f)
  have hb (f y) : 0 ≤ b f y := by unfold b hit; split <;> norm_num
  have cover (f : HashMatrix r m N) :
      (if ∃ y : Fin r ⊕ Fin m → ZMod 2, y ≠ 0 ∧ (hammingNorm (Matrix.vecMul y f) : ℝ) ≤ d*N
        then (1:ℝ) else 0) ≤ ∑ y ∈ W, b f y := by
    split
    · next h =>
      obtain ⟨y,hy,hw⟩ := h
      have hm : y ∈ W := Finset.mem_erase.mpr ⟨hy,Finset.mem_univ _⟩
      exact (show (1:ℝ) = b f y from (if_pos hw).symm).trans_le
        (Finset.single_le_sum (fun z _ => hb f z) hm)
    exact Finset.sum_nonneg fun y _ => hb f y
  let C := (2:ℝ)^((r+m)*N) * (2:ℝ)^(WildeQIT.binaryEntropy d * N)
  have bound (y) (hy : y ∈ W) : (∑ f, b f y) * 2^N ≤ C := by
    have hu := uniform (n := N) y (Finset.mem_erase.mp hy).1 0 (d*N)
    simp only [zero_add] at hu
    exact hu.trans_le (mul_le_mul_of_nonneg_left (ball N d hd0 hd1) (by positivity))
  have hw : (W.card : ℝ) ≤ 2^(r+m) := by
    have h : W.card ≤ 2^(r+m) := by
      apply le_trans (Finset.card_le_univ W)
      simp [ZMod.card]
    exact_mod_cast h
  rw [div_le_iff₀ (by positivity), ← Finset.sum_boole]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^N)
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun f _ => cover f)
    (by positivity : (0:ℝ) ≤ 2^N)).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine (Finset.sum_le_sum bound).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hw (by unfold C; positivity : 0 ≤ C)).trans_eq ?_
  unfold C
  rw [← Real.rpow_natCast (2:ℝ) (r+m), ← Real.rpow_natCast (2:ℝ) ((r+m)*N),
    ← Real.rpow_natCast (2:ℝ) N]
  simp only [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  push_cast
  ring
