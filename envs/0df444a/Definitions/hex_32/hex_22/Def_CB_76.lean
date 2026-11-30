-- Prove2me | Definitions.hex_32.hex_22.Def_CB_76
-- name    : CB_76
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:32:27.279276+00:00
-- url     : https://prove2.me/theorems/3222de89-ae8e-5ad3-bfeb-c840fbda428b
-- title:
--   Coordinating Boundaries library, part 76
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Prob2` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib

section
open Classical
namespace CoordBoundaries.Throughput.CC
theorem count_injOn (n k : ℕ) (B : Finset (Fin n)) :
    (Finset.univ.filter (fun f : Fin n → Fin k => Set.InjOn f B)).card =
      k.descFactorial B.card * k ^ (n - B.card) := by
  rw [← Fintype.card_subtype]
  let e := Equiv.piEquivPiSubtypeProd (fun x : Fin n => x ∈ B) (fun _ => Fin k)
  have e1 : {f : Fin n → Fin k // Set.InjOn f B} ≃
      {p : ({x // x ∈ B} → Fin k) × ({x // x ∉ B} → Fin k) // Function.Injective p.1 ∧ True} :=
    e.subtypeEquiv (fun f => by
      simp only [and_true]
      rw [Set.injOn_iff_injective]
      rfl)
  rw [Fintype.card_congr (e1.trans (Equiv.subtypeProdEquivProd (p := fun g : {x // x ∈ B} → Fin k => Function.Injective g) (q := fun _ => True)))]
  rw [Fintype.card_prod]
  rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)]
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))]
  rw [Fintype.card_embedding_eq, Fintype.card_fun]
  simp only [Fintype.card_fin, Fintype.card_coe]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
end CoordBoundaries.Throughput.CC
namespace CoordBoundaries.Throughput.CC
theorem pow_le_three_pow_factorial (k : ℕ) : (k : ℝ) ^ k ≤ 3 ^ k * (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg _) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h
  have he : Real.exp (k : ℝ) ≤ 3 ^ k := by
    rw [show (k : ℝ) = k * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k
  calc (k : ℝ) ^ k ≤ Real.exp k * k.factorial := h
    _ ≤ 3 ^ k * k.factorial := mul_le_mul_of_nonneg_right he hf.le
theorem descFact_bound (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    (k : ℝ) ^ s ≤ 3 ^ k * (k.descFactorial s : ℝ) := by
  have h1 := Nat.factorial_mul_descFactorial hs
  have h2 : (k - s).factorial ≤ k ^ (k - s) :=
    le_trans (Nat.factorial_le_pow _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have h3 := pow_le_three_pow_factorial k
  have hpos : (0 : ℝ) < (k : ℝ) ^ (k - s) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have h1' : ((k - s).factorial : ℝ) * (k.descFactorial s : ℝ) = (k.factorial : ℝ) := by exact_mod_cast h1
  have h2' : ((k - s).factorial : ℝ) ≤ (k : ℝ) ^ (k - s) := by exact_mod_cast h2
  have hsplit : (k : ℝ) ^ k = (k : ℝ) ^ s * (k : ℝ) ^ (k - s) := by
    rw [← pow_add]; congr 1; omega
  have hd : (0 : ℝ) ≤ k.descFactorial s := Nat.cast_nonneg _
  by_contra hcon
  push Not at hcon
  have : (k : ℝ) ^ k > 3 ^ k * k.factorial := by
    rw [hsplit, ← h1']
    calc (k : ℝ) ^ s * (k : ℝ) ^ (k - s) > 3 ^ k * (k.descFactorial s : ℝ) * (k : ℝ) ^ (k - s) :=
          mul_lt_mul_of_pos_right hcon hpos
      _ ≥ 3 ^ k * (k.descFactorial s : ℝ) * ((k - s).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = 3 ^ k * (((k - s).factorial : ℝ) * (k.descFactorial s : ℝ)) := by ring
  linarith
def gF {n k : ℕ} (f : Fin n → Fin k) (j : ℕ) : ℕ := if h : j < n then (f ⟨j, h⟩ : ℕ) else 0
theorem count_inj (n k : ℕ) (hk : 1 ≤ k) (A : List ℕ) (hA : A.Nodup) (hAn : ∀ j ∈ A, j < n)
    (hsk : A.length ≤ k) :
    (k : ℝ) ^ n ≤ 3 ^ k *
      ((Finset.univ.filter (fun f : Fin n → Fin k => (A.map (gF f)).Nodup)).card : ℝ) := by
  set B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => (x : ℕ) ∈ A) with hB
  have hBc : B.card = A.length := by
    have : B.map ⟨Fin.val, Fin.val_injective⟩ = A.toFinset := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hB,
        Function.Embedding.coeFn_mk, List.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hj; exact ⟨⟨j, hAn j hj⟩, hj, rfl⟩
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, this, List.toFinset_card_of_nodup hA]
  have hfilt : (Finset.univ.filter (fun f : Fin n → Fin k => (A.map (gF f)).Nodup)) =
      Finset.univ.filter (fun f : Fin n → Fin k => Set.InjOn f B) := by
    apply Finset.filter_congr
    intro f _
    rw [List.nodup_map_iff_inj_on hA]
    constructor
    · intro h x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, hB] at hx hy
      have := h x hx y hy (by simp [gF, x.2, y.2, hxy])
      exact Fin.ext this
    · intro h x hx y hy hxy
      have hxn := hAn x hx; have hyn := hAn y hy
      simp only [gF, hxn, hyn, dif_pos] at hxy
      have := h (x₁ := ⟨x, hxn⟩) (by simp [hB, hx]) (x₂ := ⟨y, hyn⟩) (by simp [hB, hy]) (Fin.ext hxy)
      simpa using congrArg Fin.val this
  rw [hfilt, count_injOn, hBc]
  have hd := descFact_bound k A.length hk hsk
  push_cast
  have hsplit : (k : ℝ) ^ n = (k : ℝ) ^ A.length * (k : ℝ) ^ (n - A.length) := by
    rw [← pow_add]; congr 1
    have : A.length ≤ n := by
      have := (List.Nodup.subperm hA (l₂ := List.range n) (fun j hj => List.mem_range.2 (hAn j hj))).length_le
      simpa using this
    omega
  rw [hsplit]
  have : (0 : ℝ) ≤ (k : ℝ) ^ (n - A.length) := by positivity
  nlinarith
end CoordBoundaries.Throughput.CC
end


