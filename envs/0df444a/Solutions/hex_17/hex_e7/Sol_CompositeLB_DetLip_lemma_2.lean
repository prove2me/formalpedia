-- Prove2me | solution 1 for CompositeLB.DetLip.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-02T03:01:00.633959+00:00
-- url     : https://prove2.me/submissions/8bf711da-41dc-4fc2-a482-ffa4118d5162

import Mathlib
import Definitions.hex_fc.hex_0d.Def_CompositeLB_DetLip_Model

open CompositeLB CompositeLB.DetLip

namespace P2MHole01_eabdee8b
/-- The tail of the `hardF` sum, over `r ∈ [t, k]`, is zero: the first term
kills `δ t = 0`, and the rest have both inner products zero by `hx`. -/
theorem p2m_hole_tail_zero {d : ℕ} (b : ℝ) (v : ℕ → E d) (δ : ℕ → ℝ) (t k : ℕ)
    (hδt : δ t = (0 : ℝ)) (x : E d)
    (hx : ∀ (r : ℕ), t ≤ r → r ≤ k → inner ℝ x (v r) = (0 : ℝ)) :
    ∑ r ∈ Finset.Ico t (k + 1), δ r * |inner ℝ x (v (r - 1)) - inner ℝ x (v r)| = 0 := by
  refine Finset.sum_eq_zero fun r hr => ?_
  have htr : t ≤ r := (Finset.mem_Ico.mp hr).1
  have hrt : r < k + 1 := (Finset.mem_Ico.mp hr).2
  have hrtk : r ≤ k := by omega
  by_cases h : r = t
  · rw [h, hδt, zero_mul]
  · have htr' : t < r := Nat.lt_of_le_of_ne htr (Ne.symm h)
    have h1 : inner ℝ x (v (r - 1)) = 0 := hx (r - 1) (by omega) (by omega)
    have h2 : inner ℝ x (v r) = 0 := hx r htr hrtk
    rw [h1, h2, sub_zero, abs_zero, mul_zero]

theorem solution {d k : ℕ} (b : ℝ) (v : ℕ → E d) (δ : ℕ → ℝ) (t : ℕ) (ht : (1 : ℕ) ≤ t) (htk : t ≤ k)
  (hδt : δ t = (0 : ℝ)) (x : E d) (hx : ∀ (r : ℕ), t ≤ r → r ≤ k → inner ℝ x (v r) = (0 : ℝ)) :
  hardF b k v δ x = hardFt b k v δ t x := by
  unfold hardF hardFt
  have hsplit : Finset.Icc 1 k = Finset.Ico 1 t ∪ Finset.Ico t (k + 1) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_union]
    constructor
    · intro h
      by_cases h' : r < t
      · exact Or.inl ⟨h.1, h'⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · intro h
      cases h with
      | inl h => exact ⟨h.1, by omega⟩
      | inr h => exact ⟨by omega, by omega⟩
  have hdisj : Disjoint (Finset.Ico 1 t) (Finset.Ico t (k + 1)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1 := Finset.mem_Ico.mp hr1
    have h2 := Finset.mem_Ico.mp hr2
    omega
  have hsum : ∑ r ∈ Finset.Icc 1 k, δ r * |inner ℝ x (v (r - 1)) - inner ℝ x (v r)|
      = ∑ r ∈ Finset.Ico 1 t, δ r * |inner ℝ x (v (r - 1)) - inner ℝ x (v r)| := by
    rw [Finset.sum_congr hsplit (fun _ _ => rfl)]
    rw [Finset.sum_union hdisj]
    rw [p2m_hole_tail_zero b v δ t k hδt x hx]
    rw [add_zero]
  rw [hsum]
end P2MHole01_eabdee8b

/-- Under the span condition (components of `x` in `v t, …, v k` vanish) and
-- `δ t = 0`, the extra sum of `hardF` beyond `hardFt` vanishes at `x`, so the
-- completed and truncated hard components coincide there. -/
-- riskiest
theorem hardF_eq_hardFt_at_x {d k : ℕ} (b : ℝ) (v : ℕ → E d) (δ : ℕ → ℝ)
    (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) (hδt : δ t = 0)
    (x : E d) (hx : ∀ r, t ≤ r → r ≤ k → inner ℝ x (v r) = 0) :
    hardF b k v δ x = hardFt b k v δ t x := by
  (first | exact P2MHole01_eabdee8b.solution b v δ t ht htk hδt x hx | (apply P2MHole01_eabdee8b.solution <;> assumption))

namespace P2MHole02_5fc1ee76
theorem solution {d k : ℕ} (b : ℝ) (v : ℕ → E d) (δ : ℕ → ℝ) (t : ℕ) (ht : (1 : ℕ) ≤ t) (htk : t ≤ k)
  (hδ : ∀ (r : ℕ), δ r = (0 : ℝ) ∨ δ r = (1 : ℝ)) (y : E d) : hardF b k v δ y - hardFt b k v δ t y ≥ (0 : ℝ) := by
  let f : ℕ → ℝ := fun r => δ r * |inner ℝ y (v (r - 1)) - inner ℝ y (v r)|
  have hinc : Finset.Ico 1 t ⊆ Finset.Icc 1 k := by
    intro r hr
    have ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  have hsdiff : ∑ r ∈ Finset.Icc 1 k, f r - ∑ r ∈ Finset.Ico 1 t, f r =
      ∑ r ∈ (Finset.Icc 1 k) \ (Finset.Ico 1 t), f r := by
    rw [← Finset.sum_sdiff hinc]
    ring
  have hnonneg : 0 ≤ ∑ r ∈ (Finset.Icc 1 k) \ (Finset.Ico 1 t), f r :=
    Finset.sum_nonneg fun r _ => by
      cases hδ r with
      | inl h => dsimp [f]; rw [h, zero_mul]
      | inr h => dsimp [f]; rw [h, one_mul]; exact abs_nonneg _
  calc
    hardF b k v δ y - hardFt b k v δ t y
      = 1 / (2 * Real.sqrt (k : ℝ)) * ∑ r ∈ Finset.Icc 1 k, f r -
        1 / (2 * Real.sqrt (k : ℝ)) * ∑ r ∈ Finset.Ico 1 t, f r := by
        unfold hardF hardFt
        ring
    _ = 1 / (2 * Real.sqrt (k : ℝ)) * (∑ r ∈ Finset.Icc 1 k, f r -
        ∑ r ∈ Finset.Ico 1 t, f r) := by ring
    _ = 1 / (2 * Real.sqrt (k : ℝ)) * ∑ r ∈ (Finset.Icc 1 k) \ (Finset.Ico 1 t), f r := by
        rw [hsdiff]
    _ ≥ 0 := by
        apply mul_nonneg
        · apply div_nonneg
          · norm_num
          · apply mul_nonneg
            · norm_num
            · exact Real.sqrt_nonneg _
        · exact hnonneg
end P2MHole02_5fc1ee76

/-- The completed hard component dominates the truncated one everywhere:
-- `hardF y − hardFt y` is the average of terms `δ r |…|`, each a 0/1 indicator
-- times an absolute value. -/
theorem hardF_ge_hardFt {d k : ℕ} (b : ℝ) (v : ℕ → E d) (δ : ℕ → ℝ)
    (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k)
    (hδ : ∀ r, δ r = 0 ∨ δ r = 1) (y : E d) :
    hardF b k v δ y - hardFt b k v δ t y ≥ 0 := by
  (first | exact P2MHole02_5fc1ee76.solution b v δ t ht htk hδ y | (apply P2MHole02_5fc1ee76.solution <;> assumption))

/-- Lemma 2, p. 12: a truncated subgradient is a subgradient of the completed function. -/
theorem solution {d k : ℕ} (hk : 1 ≤ k)
    (b : ℝ) (v : ℕ → E d) (δ : ℕ → ℝ)
    (hv : Orthonormal ℝ (fun r : Fin (k + 1) => v r))
    (hδ : ∀ r, δ r = 0 ∨ δ r = 1)
    (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) (hδt : δ t = 0)
    (x : E d)
    (hx : ∀ r, t ≤ r → r ≤ k → inner ℝ x (v r) = 0) :
    ∀ g : E d,
      ShorNonsmooth.AlmostDiff.IsSubgradient (hardFt b k v δ t) x g →
        ShorNonsmooth.AlmostDiff.IsSubgradient (hardF b k v δ) x g := by
  intro g hg
  intro y
  have hx0 : hardF b k v δ x = hardFt b k v δ t x :=
    hardF_eq_hardFt_at_x b v δ t ht htk hδt x hx
  have hnn : hardF b k v δ y - hardFt b k v δ t y ≥ 0 :=
    hardF_ge_hardFt b v δ t ht htk hδ y
  have hdiff : hardF b k v δ y - hardF b k v δ x ≥ hardFt b k v δ t y - hardFt b k v δ t x := by
    calc
      hardF b k v δ y - hardF b k v δ x
          = (hardF b k v δ y - hardFt b k v δ t y) + (hardFt b k v δ t y - hardF b k v δ x) := by ring
      _ = (hardF b k v δ y - hardFt b k v δ t y) + (hardFt b k v δ t y - hardFt b k v δ t x)
          := by rw [hx0]
      _ ≥ hardFt b k v δ t y - hardFt b k v δ t x := le_add_of_nonneg_left hnn
  exact ge_trans hdiff (hg y)
