-- Prove2me | solution 1 for MayersUSQC.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:41:45.739995+00:00
-- url     : https://prove2.me/submissions/52bb1297-3adc-4f54-89d9-19100ab13b90

import Mathlib
import Definitions.hex_88.hex_0f.Def_MayersUSQC_Codes

open MayersUSQC
open scoped BigOperators

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) (ZMod 2)
private noncomputable def hit {n : ℕ} (d : ℝ) (x : Word n) : ℝ :=
  if (hammingWt x : ℝ) ≤ d then 1 else 0

private lemma ball (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hh : p ≤ 1/2) :
    ∑ x : Word n, hit (p*n) x ≤ (2:ℝ) ^ (H2 p * n) := by
  rcases hp.eq_or_lt with he | hp
  · subst p
    have hz (x : Word n) : hammingWt x = 0 ↔ x = 0 := by
      simp [hammingWt, Finset.filter_eq_empty_iff, funext_iff]
    simp [hit, hz, H2]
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
  rw [← mul_one ((2:ℝ) ^ (H2 p * n)), ← hs, Finset.mul_sum]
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
        (hammingWt x : ℝ) * (Real.log p - Real.log (1-p)) + n * Real.log (1-p) := by
      unfold hammingWt
      rw [← Finset.sum_boole, Finset.sum_mul]
      have hconst : (n : ℝ) * Real.log (1-p) = ∑ _i : Fin n, Real.log (1-p) := by simp
      rw [hconst, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x i = 0 <;> simp [f, hi]
    rw [he, H2, div_mul_eq_mul_div, div_mul_cancel₀ _ hl.ne', Real.binEntropy,
      Real.log_inv, Real.log_inv]
    have hle := Real.log_le_log hp (show p ≤ 1-p by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hle)]
  · positivity

private lemma uniform {m n : ℕ} (w : Word m) (hw : w ≠ 0) (a : Word n) (d : ℝ) :
    (∑ K : Mat m n, hit d (a + Matrix.vecMul w K)) * (2:ℝ)^n =
      (2:ℝ)^(m*n) * ∑ x : Word n, hit d x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  let T (x : Word n) : Mat m n := Matrix.of fun j k => if j = i then (w i)⁻¹ * x k else 0
  have ht (x : Word n) : Matrix.vecMul w (T x) = x := by
    funext k
    simp [Matrix.vecMul, dotProduct, T, mul_ite, hi]
  have hc : (Fintype.card (Mat m n) : ℝ) = 2^(m*n) := by
    change (Fintype.card (Fin m → Fin n → ZMod 2) : ℝ) = _
    simp [ZMod.card, ← pow_mul, Nat.mul_comm]
  let g := fun K : Mat m n => hit d (a + Matrix.vecMul w K)
  calc
    _ = ∑ x : Word n, ∑ K : Mat m n, g (K + T x) := by
      have h (x : Word n) : ∑ K, g (K + T x) = ∑ K, g K := Equiv.sum_comp (Equiv.addRight (T x)) g
      simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [Word, ZMod.card, g, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      have h (K : Mat m n) : ∑ x, g (K + T x) = ∑ x : Word n, hit d x := by
        simp only [g, Matrix.vecMul_add, ht, ← add_assoc]
        exact Equiv.sum_comp (Equiv.addLeft (a + Matrix.vecMul w K)) (hit d)
      simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]

open Classical in
private lemma countBad {m n r : ℕ} (F : Mat r n) (p : ℝ) (hp : 0 ≤ p) (hh : p ≤ 1/2) :
    ((Finset.univ.filter fun K : Mat m n => ¬ dWGt F K (p*n)).card : ℝ) * 2^n <
      (2:ℝ)^r * (2^m * (2^(m*n) * (2:ℝ)^(H2 p * n))) := by
  let W := (Finset.univ : Finset (Word m)).erase 0
  let f (K : Mat m n) (u : Word r) (w : Word m) :=
    hit (p*n) (Matrix.vecMul u F + Matrix.vecMul w K)
  have hf (K : Mat m n) (u : Word r) (w : Word m) : 0 ≤ f K u w := by
    unfold f hit
    split <;> norm_num
  have hb (K : Mat m n) : (if ¬ dWGt F K (p*n) then (1:ℝ) else 0) ≤
      ∑ u : Word r, ∑ w ∈ W, f K u w := by
    split
    · rename_i h
      unfold dWGt at h
      push Not at h
      obtain ⟨x, ⟨u,w,hw,rfl⟩, hx⟩ := h
      have hmem : w ∈ W := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩
      calc
        (1:ℝ) = f K u w := (if_pos hx).symm
        _ ≤ ∑ z ∈ W, f K u z := Finset.single_le_sum (fun z _ => hf K u z) hmem
        _ ≤ _ := Finset.single_le_sum (fun v _ => Finset.sum_nonneg fun z _ => hf K v z)
          (Finset.mem_univ u)
    · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => hf K u w
  have hw : (W.card : ℝ) < 2^m := by
    have h' : W.card < 2^m := by simp [W, Word, ZMod.card]
    exact_mod_cast h'
  let C := (2:ℝ)^(m*n) * (2:ℝ)^(H2 p * n)
  rw [← Finset.sum_boole]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun K _ => hb K))
    (by positivity)) ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  have hu (u : Word r) : (∑ K : Mat m n, ∑ w ∈ W, f K u w) * 2^n ≤ W.card * C := by
    rw [Finset.sum_comm, Finset.sum_mul]
    calc
      _ ≤ ∑ _w ∈ W, C := by
        apply Finset.sum_le_sum
        intro w h
        unfold f
        rw [uniform w (Finset.mem_erase.mp h).1]
        exact mul_le_mul_of_nonneg_left (ball n p hp hh) (by positivity)
      _ = _ := by simp
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun u _ => hu u)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hr : (Fintype.card (Word r) : ℝ) = 2^r := by simp [Word, ZMod.card]
  rw [hr]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hw (by unfold C; positivity))
    (by positivity)

open Classical in
theorem solution {n r m : ℕ} (τ : ℝ) (hτ : 0 < τ) (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (hmr : ((m : ℝ) + r) ≤ (1 - τ) * n) :
    1 - (2 : ℝ) ^ (-(τ * n)) <
      ((Finset.univ.filter fun K : Matrix (Fin m) (Fin n) (ZMod 2) =>
          dWGt F K (H2inv (1 - ((m : ℝ) + r) / n - τ) * n)).card : ℝ) / (2 : ℝ) ^ (m * n) := by
  classical
  by_cases hn : n = 0
  · subst n
    have hm : m = 0 := by
      have h : (m : ℝ) ≤ 0 := by push_cast at hmr; linarith [Nat.cast_nonneg (α := ℝ) r]
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    subst m
    have hall (K : Mat 0 0) : dWGt F K 0 := by
      rintro x ⟨u,w,hw,_⟩
      exact (hw (Subsingleton.elim _ _)).elim
    simp [hall]
    exact Fintype.card_pos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let y := 1 - ((m : ℝ) + r) / n - τ
  have hy : y ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · have h := (div_le_iff₀ hn').mpr hmr
      unfold y
      linarith
    · unfold y
      have hd : 0 ≤ ((m:ℝ) + r) / n := by positivity
      linarith
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hex : ∃ p ∈ Set.Icc (0:ℝ) (1/2), H2 p = y := by
    apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
      (show ContinuousOn H2 _ from (Real.binEntropy_continuous.div_const _).continuousOn)
    simpa [H2, one_div, Real.binEntropy_two_inv, hlog] using hy
  let p := H2inv y
  have hp : p ∈ Set.Icc (0:ℝ) (1/2) := Function.invFunOn_mem hex
  have he : H2 p = y := by
    obtain ⟨a,ha,ha'⟩ := hex
    change H2 (Function.invFunOn H2 _ y) = y
    rw [← ha']
    exact Function.invFunOn_apply_eq ha
  have hb := countBad (m := m) F p hp.1 hp.2
  have hexp : (2:ℝ)^r * (2^m * (2^(m*n) * (2:ℝ)^(H2 p * n))) =
      ((2:ℝ) ^ (-(τ * n)) * 2^(m*n)) * 2^n := by
    rw [he, ← Real.rpow_natCast (2:ℝ) r, ← Real.rpow_natCast (2:ℝ) m,
      ← Real.rpow_natCast (2:ℝ) (m*n), ← Real.rpow_natCast (2:ℝ) n]
    simp only [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    unfold y
    field_simp
    ring
  rw [hexp] at hb
  have hb' := lt_of_mul_lt_mul_right hb (by positivity : (0:ℝ) ≤ 2^n)
  let G := fun K : Mat m n => dWGt F K (p*n)
  have hc : ((Finset.univ.filter G).card : ℝ) +
      ((Finset.univ.filter fun K => ¬ G K).card : ℝ) = 2^(m*n) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    change (Fintype.card (Fin m → Fin n → ZMod 2) : ℝ) = _
    simp [ZMod.card, ← pow_mul, Nat.mul_comm]
  change 1 - (2:ℝ)^(-(τ*n)) < ((Finset.univ.filter G).card : ℝ) / 2^(m*n)
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < 2^(m*n))).mpr
  change ((Finset.univ.filter fun K => ¬ G K).card : ℝ) < _ at hb'
  linarith
