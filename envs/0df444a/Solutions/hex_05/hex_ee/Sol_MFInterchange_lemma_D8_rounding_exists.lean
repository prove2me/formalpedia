-- Prove2me | solution 1 for MFInterchange.lemma_D8_rounding_exists
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:13:30.176604+00:00
-- url     : https://prove2.me/submissions/12db768c-5121-49a9-a488-a9e76bea5a28

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace D8RoundAux
open MFInterchange

/-- The Young diagram with antitone row lengths `g`. -/
def diagOf {d : ℕ} (g : Fin d → ℕ) (hg : Antitone g) : YoungDiagram where
  cells := Finset.univ.biUnion fun i : Fin d => (Finset.range (g i)).image fun j => ((i : ℕ), j)
  isLowerSet := by
    intro c c' hle hc
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hc ⊢
    obtain ⟨i, j, hj, rfl⟩ := hc
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp (show c' ≤ ((i : ℕ), j) from hle)
    refine ⟨⟨c'.1, lt_of_le_of_lt h1 i.isLt⟩, c'.2, ?_, rfl⟩
    have : g i ≤ g ⟨c'.1, lt_of_le_of_lt h1 i.isLt⟩ := hg (Fin.le_def.mpr h1)
    omega

theorem mem_diagOf {d : ℕ} (g : Fin d → ℕ) (hg : Antitone g) (c : ℕ × ℕ) :
    c ∈ diagOf g hg ↔ ∃ i : Fin d, (i : ℕ) = c.1 ∧ c.2 < g i := by
  change c ∈ (Finset.univ.biUnion fun i : Fin d =>
    (Finset.range (g i)).image fun j => ((i : ℕ), j)) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, j, hj, rfl⟩; exact ⟨i, rfl, hj⟩
  · rintro ⟨i, hi, hj⟩; exact ⟨i, c.2, hj, by rw [hi]⟩

theorem card_diagOf {d : ℕ} (g : Fin d → ℕ) (hg : Antitone g) :
    (diagOf g hg).card = ∑ i, g i := by
  change (Finset.univ.biUnion fun i : Fin d =>
    (Finset.range (g i)).image fun j => ((i : ℕ), j)).card = _
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro i _
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
  · intro i _ i' _ hii'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_image] at hc hc'
    obtain ⟨_, _, rfl⟩ := hc
    obtain ⟨_, _, he⟩ := hc'
    exact hii' (Fin.ext (Prod.mk.inj he).1.symm)

theorem colLen_diagOf {d : ℕ} (g : Fin d → ℕ) (hg : Antitone g) : (diagOf g hg).colLen 0 ≤ d := by
  by_contra h
  push Not at h
  have := YoungDiagram.mem_iff_lt_colLen.mpr h
  obtain ⟨i, hi, _⟩ := (mem_diagOf g hg _).mp this
  have := i.isLt
  simp at hi
  omega

theorem rowLen_diagOf {d : ℕ} (g : Fin d → ℕ) (hg : Antitone g) (i : Fin d) :
    (diagOf g hg).rowLen i = g i := by
  have key : ∀ j, j < (diagOf g hg).rowLen i ↔ j < g i := by
    intro j
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_diagOf]
    constructor
    · rintro ⟨i', hi', hj⟩
      have : i' = i := Fin.ext hi'
      subst this; exact hj
    · intro hj; exact ⟨i, rfl, hj⟩
  rcases lt_trichotomy ((diagOf g hg).rowLen i) (g i) with h | h | h
  · exact absurd ((key _).mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((key _).mp h) (lt_irrefl _)

/-- Every `f : Fin d → ℕ` with sum `n` is the row vector of a diagram up to rearrangement. -/
theorem exists_partition {d n : ℕ} (f : Fin d → ℕ) (hf : ∑ i, f i = n) :
    ∃ lam : Omega d n, Multiset.map (fun i => rows lam i) Finset.univ.val =
      Multiset.map f Finset.univ.val := by
  let e : Equiv.Perm (Fin d) := Fin.revPerm.trans (Tuple.sort f)
  have he : ∀ i, e i = Tuple.sort f (Fin.rev i) := fun i => rfl
  let g : Fin d → ℕ := f ∘ e
  have hg : Antitone g := by
    intro i j hij
    simp only [g, Function.comp, he]
    exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hij)
  have hsum : ∑ i, g i = n := by
    rw [← hf]; exact Equiv.sum_comp e f
  refine ⟨⟨diagOf g hg, (card_diagOf g hg).trans hsum, colLen_diagOf g hg⟩, ?_⟩
  have hr : (fun i => rows (⟨diagOf g hg, (card_diagOf g hg).trans hsum, colLen_diagOf g hg⟩ :
      Omega d n) i) = f ∘ e := by
    funext i; exact rowLen_diagOf g hg i
  rw [hr, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem Rhat_nonneg {d n : ℕ} {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) (i : Fin d) :
    0 ≤ Rhat n x i := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases h : (i : ℕ) + 1 < d
  · simp only [Rhat, h, if_true]
    exact Int.floor_nonneg.mpr (mul_nonneg hn (hx.2.1 i))
  · simp only [Rhat, h, if_false]
    have hk : ∀ k : Fin d, (((if (k : ℕ) + 1 < d then ⌊(n : ℝ) * x k⌋ else 0 : ℤ)) : ℝ) ≤
        n * x k := by
      intro k
      by_cases hk : (k : ℕ) + 1 < d
      · simp only [hk, if_true]; exact Int.floor_le _
      · simp only [hk, if_false, Int.cast_zero]; exact mul_nonneg hn (hx.2.1 k)
    have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
    rw [← Finset.mul_sum, hx.2.2, mul_one] at hs
    have : ((∑ k : Fin d, (if (k : ℕ) + 1 < d then ⌊(n : ℝ) * x k⌋ else 0 : ℤ) : ℤ) : ℝ) ≤ n := by
      rw [Int.cast_sum]; exact hs
    have : (∑ k : Fin d, (if (k : ℕ) + 1 < d then ⌊(n : ℝ) * x k⌋ else 0 : ℤ)) ≤ n := by
      exact_mod_cast this
    omega

theorem Rhat_sum {d n : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ∑ i, Rhat n x i = n := by
  set A : Fin d → ℤ := fun k => if (k : ℕ) + 1 < d then ⌊(n : ℝ) * x k⌋ else 0 with hA
  have hl : ∀ i : Fin d, Rhat n x i = A i +
      (if i = ⟨d - 1, by omega⟩ then ((n : ℤ) - ∑ k, A k) else 0) := by
    intro i
    simp only [Rhat, hA]
    have := i.isLt
    by_cases h : (i : ℕ) + 1 < d
    · have : i ≠ ⟨d - 1, by omega⟩ := fun e => by rw [e] at h; simp at h; omega
      simp [h, this]
    · have : i = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
      have h2 : ¬ d - 1 + 1 < d := by omega
      simp only [this, if_true]
      rw [if_neg h2, if_neg h2, zero_add]
  rw [Finset.sum_congr rfl fun i _ => hl i, Finset.sum_add_distrib]
  simp

end D8RoundAux

open MFInterchange D8RoundAux

theorem solution (d n : ℕ) (x : Fin d → ℝ) (hx : x ∈ orderedSimplex d) :
    ∃ lam : Omega d n, IsRounding n x lam := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; have := hx.2.2; simp at this
    · exact h
  let f : Fin d → ℕ := fun i => (Rhat n x i).toNat
  have hfz : ∀ i, ((f i : ℕ) : ℤ) = Rhat n x i := fun i => Int.toNat_of_nonneg (Rhat_nonneg hx i)
  have hf : ∑ i, f i = n := by
    have : ((∑ i, f i : ℕ) : ℤ) = n := by push_cast; simp only [hfz]; exact Rhat_sum hd x
    exact_mod_cast this
  obtain ⟨lam, hlam⟩ := exists_partition f hf
  refine ⟨lam, ?_⟩
  unfold IsRounding
  have h1 : (fun i => ((rows lam i : ℕ) : ℤ)) = (fun k : ℕ => (k : ℤ)) ∘ (fun i => rows lam i) := rfl
  have h2 : Rhat n x = (fun k : ℕ => (k : ℤ)) ∘ f := by funext i; exact (hfz i).symm
  rw [h1, h2, ← Multiset.map_map, ← Multiset.map_map, hlam]
