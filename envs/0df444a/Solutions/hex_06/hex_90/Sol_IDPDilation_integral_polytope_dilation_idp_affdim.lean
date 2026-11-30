-- Prove2me | solution 1 for IDPDilation.integral_polytope_dilation_idp_affdim
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:51:58.74015+00:00
-- url     : https://prove2.me/submissions/7bb49e84-102f-4f39-8bfd-857782e04f46

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

open FourBlockIP.FPT

/-- A nonnegative combination of points of a nonempty convex set with total weight `M`
lies in `M • P`. -/
lemma ipda_nonneg_comb_mem {n : ℕ} {ι : Type} [Fintype ι] {P : Set (Fin n → ℝ)}
    (hconv : Convex ℝ P) (hne : P.Nonempty) (b : ι → ℝ) (Z : ι → Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hZ : ∀ i, Z i ∈ P) :
    ∑ i, b i • Z i ∈ (∑ i, b i) • P := by
  classical
  by_cases hM : ∑ i, b i = 0
  · have hb0 : ∀ i, b i = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hb i)).mp hM i (Finset.mem_univ i)
    rw [hM, Set.zero_smul_set hne]
    simp [hb0]
  · refine Set.mem_smul_set.mpr ⟨∑ i, (b i / ∑ j, b j) • Z i, ?_, ?_⟩
    · apply hconv.sum_mem
      · intro i _
        exact div_nonneg (hb i) (Finset.sum_nonneg (fun j _ => hb j))
      · rw [← Finset.sum_div, div_self hM]
      · intro i _; exact hZ i
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul, mul_div_cancel₀ _ hM]

/-- Peeling one lattice vertex: if `x ∈ m • P` with `m ≥ n + 1`, some generator `v` has
`x - v ∈ (m - 1) • P`. -/
lemma ipda_peel {n : ℕ} (V : Finset (Fin n → ℤ)) (m : ℕ)
    (hm : affDim (convexHull ℝ (castVec '' (V : Set (Fin n → ℤ)))) + 1 ≤ m)
    (x : Fin n → ℤ)
    (hx : castVec x ∈ (m : ℝ) • convexHull ℝ (castVec '' (V : Set (Fin n → ℤ)))) :
    ∃ v ∈ V, castVec (x - v) ∈
      ((m - 1 : ℕ) : ℝ) • convexHull ℝ (castVec '' (V : Set (Fin n → ℤ))) := by
  classical
  set P := convexHull ℝ (castVec '' (V : Set (Fin n → ℤ))) with hPdef
  obtain ⟨z, hz, hxz⟩ := Set.mem_smul_set.mp hx
  have hne : P.Nonempty := ⟨z, hz⟩
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  obtain ⟨ι, _, Z, w, hZr, hZai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hz
  have hcard : Fintype.card ι ≤ affDim P + 1 := by
    have h1 := hZai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range Z)) ≤ affDim P := by
      unfold affDim
      apply Submodule.finrank_mono
      apply vectorSpan_mono
      exact hZr.trans (subset_convexHull ℝ _)
    omega
  -- some weight `m * w i` is at least one
  have hex : ∃ i, (1 : ℝ) ≤ (m : ℝ) * w i := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ i, (m : ℝ) * w i < ∑ _i : ι, (1 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hemp
        simp at hw1
      · intro i _; exact hcon i
    rw [← Finset.mul_sum, hw1, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hlt
    have : (Fintype.card ι : ℝ) ≤ (m : ℝ) := by
      have : (Fintype.card ι : ℝ) ≤ (affDim P + 1 : ℕ) := by exact_mod_cast hcard
      have h2 : ((affDim P + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hZV : ∀ i, ∃ v ∈ V, castVec v = Z i := by
    intro i
    obtain ⟨v, hv, hvz⟩ := hZr ⟨i, rfl⟩
    exact ⟨v, hv, hvz⟩
  obtain ⟨v, hvV, hvZ⟩ := hZV i₀
  refine ⟨v, hvV, ?_⟩
  set b : ι → ℝ := fun i => (m : ℝ) * w i - if i = i₀ then 1 else 0 with hbdef
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    simp only [hbdef]
    split_ifs with h
    · subst h; linarith
    · have := hw i
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp only [sub_zero]; positivity
  have hZP : ∀ i, Z i ∈ P := by
    intro i
    exact subset_convexHull ℝ _ (hZr ⟨i, rfl⟩)
  have hmem := ipda_nonneg_comb_mem hconv hne b Z hb hZP
  have hsum : ∑ i, b i = ((m - 1 : ℕ) : ℝ) := by
    simp only [hbdef, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Nat.cast_sub (by omega)]
    simp
  have hcomb : ∑ i, b i • Z i = castVec (x - v) := by
    have hcx : castVec (x - v) = castVec x - castVec v := by
      funext j; simp [castVec]
    rw [hcx, ← hxz, hvZ, ← hwz]
    simp only [hbdef, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.smul_sum, smul_smul]
  rw [hcomb, hsum] at hmem
  exact hmem

/-- Iterated peeling: `x ∈ (m + j) • P` with `m ≥ n` splits as `u + (x - u)` with
`u ∈ j • P` and `x - u ∈ m • P`, both integral. -/
lemma ipda_peel_many {n : ℕ} (V : Finset (Fin n → ℤ)) (m : ℕ)
    (hm : affDim (convexHull ℝ (castVec '' (V : Set (Fin n → ℤ)))) ≤ m) :
    ∀ j : ℕ, ∀ x : Fin n → ℤ,
      castVec x ∈ ((m + j : ℕ) : ℝ) • convexHull ℝ (castVec '' (V : Set (Fin n → ℤ))) →
      ∃ u : Fin n → ℤ,
        castVec u ∈ (j : ℝ) • convexHull ℝ (castVec '' (V : Set (Fin n → ℤ))) ∧
        castVec (x - u) ∈ (m : ℝ) • convexHull ℝ (castVec '' (V : Set (Fin n → ℤ))) := by
  classical
  set P := convexHull ℝ (castVec '' (V : Set (Fin n → ℤ))) with hPdef
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  intro j
  induction j with
  | zero =>
    intro x hx
    obtain ⟨z, hz, _⟩ := Set.mem_smul_set.mp hx
    refine ⟨0, ?_, ?_⟩
    · rw [Nat.cast_zero, Set.zero_smul_set ⟨z, hz⟩]
      have : castVec (0 : Fin n → ℤ) = 0 := by funext j; simp [castVec]
      rw [this]; exact Set.mem_zero.mpr rfl
    · simpa using hx
  | succ j ih =>
    intro x hx
    obtain ⟨v, hvV, hv⟩ := ipda_peel V (m + (j + 1)) (by change affDim P + 1 ≤ _; omega) x hx
    have hv' : castVec (x - v) ∈ ((m + j : ℕ) : ℝ) • P := by
      have : m + (j + 1) - 1 = m + j := by omega
      rw [this] at hv; exact hv
    obtain ⟨u, hu, hxu⟩ := ih (x - v) hv'
    refine ⟨v + u, ?_, ?_⟩
    · have hvP : castVec v ∈ P := subset_convexHull ℝ _ ⟨v, hvV, rfl⟩
      have hsplit : ((j + 1 : ℕ) : ℝ) • P = (1 : ℝ) • P + (j : ℝ) • P := by
        rw [← hconv.add_smul zero_le_one (Nat.cast_nonneg j)]
        congr 1; push_cast; ring
      rw [hsplit]
      have hc : castVec (v + u) = castVec v + castVec u := by funext i; simp [castVec]
      rw [hc]
      exact Set.add_mem_add (Set.mem_smul_set.mpr ⟨castVec v, hvP, one_smul _ _⟩) hu
    · have : x - (v + u) = x - v - u := by abel
      rw [this]; exact hxu

theorem solution {n : ℕ} (P : Set (Fin n → ℝ))
    (hP : IntegralPolytope P) (c : ℕ) (hc : affDim P ≤ c) :
    HasIDP ((c : ℝ) • P) := by
  classical
  obtain ⟨V, rfl⟩ := hP
  set Q := convexHull ℝ (castVec '' (V : Set (Fin n → ℤ))) with hQdef
  have key : ∀ k : ℕ, ∀ x : Fin n → ℤ, castVec x ∈ ((k * c : ℕ) : ℝ) • Q →
      ∃ xs : Fin k → (Fin n → ℤ), (∀ j, castVec (xs j) ∈ (c : ℝ) • Q) ∧ x = ∑ j, xs j := by
    intro k
    induction k with
    | zero =>
      intro x hx
      refine ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩
      obtain ⟨z, hz, hxz⟩ := Set.mem_smul_set.mp hx
      have h0 : castVec x = 0 := by rw [← hxz]; simp
      funext j
      have := congrFun h0 j
      simp only [castVec, Pi.zero_apply, Int.cast_eq_zero] at this
      simp [this]
    | succ k ih =>
      intro x hx
      have hx' : castVec x ∈ ((c + k * c : ℕ) : ℝ) • Q := by
        have : (k + 1) * c = c + k * c := by ring
        rw [this] at hx; exact hx
      obtain ⟨u, hu, hxu⟩ := ipda_peel_many V c hc (k * c) x hx'
      obtain ⟨xs, hxs, hsum⟩ := ih u hu
      refine ⟨Fin.snoc xs (x - u), ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa using hxu
        · simpa using hxs i
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← hsum]; abel
  intro k x hx
  apply key k x
  have : ((k * c : ℕ) : ℝ) • Q = (k : ℝ) • ((c : ℝ) • Q) := by
    rw [smul_smul]; push_cast; rfl
  rw [this]; exact hx
