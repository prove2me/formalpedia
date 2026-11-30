-- Prove2me | solution 1 for IDPDilation.dual_treedepth_periodic_convexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:35:55.25241+00:00
-- url     : https://prove2.me/submissions/8cd8f53f-478c-4112-ad8e-40e9e6118636

import Theorems.hex_b7.hex_10.Thm_IDPDilation_lemma_17
import Theorems.hex_ab.hex_00.Thm_IDPDilation_corollary_13
import Theorems.hex_f9.hex_19.Thm_IDPDilation_dual_treedepth_graver_bound

namespace IDPDilation.DTPCAux
open FourBlockIP.FPT IDPDilation

theorem invert_td {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j0 : Fin n) {d : ℕ} {S : Finset (Fin m)}
    (h : DualTDLe A d S) : DualTDLe (invertColumn A j0) d S := by
  induction h with
  | empty d => exact DualTDLe.empty _
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    refine DualTDLe.split _ S T hd hS hT ?_ ih1 ih2
    intro i hi i' hi' j
    unfold invertColumn
    rcases hsep i hi i' hi' j with h | h <;> [left; right] <;> split_ifs <;> simp [h]
  | remove d S i hi _ ih => exact DualTDLe.remove _ S i hi ih

/-- Transfer along a row embedding, allowing extra columns that are nonzero in at most one row. -/
theorem td_extend {ρ ρ' τ τ' : Type} [DecidableEq ρ] [DecidableEq ρ'] (A : Matrix ρ τ ℤ)
    (B : Matrix ρ' τ' ℤ) (e : ρ ↪ ρ')
    (H : ∀ j', (∃ j, ∀ i, B (e i) j' = A i j) ∨ (∀ i i', i ≠ i' → B i j' = 0 ∨ B i' j' = 0))
    {d : ℕ} {S : Finset ρ} (h : DualTDLe A d S) : DualTDLe B d (S.map e) := by
  induction h with
  | empty d => simpa using DualTDLe.empty (A := B) d
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    rw [Finset.map_union]
    refine DualTDLe.split _ _ _ ?_ (hS.map) (hT.map) ?_ ih1 ih2
    · exact Finset.disjoint_map e |>.2 hd
    · intro i hi i' hi' j'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 hi'
      rcases H j' with ⟨j, hj⟩ | h1
      · rw [hj, hj]; exact hsep a ha a' ha' j
      · apply h1
        intro heq
        have := e.injective heq
        subst this
        exact Finset.disjoint_left.1 hd ha ha'
  | remove d S i hi _ ih =>
    rw [Finset.map_insert]
    exact DualTDLe.remove _ _ _ (by simpa using hi) ih

end IDPDilation.DTPCAux

open FourBlockIP.FPT IDPDilation Matrix in
theorem solution (d e Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      DualTDLe A e Finset.univ → ∀ (r : Fin (d + m') → ℤ) (f : SepConvexExt n),
        ConvexExtensibleOnExt (fun z : Fin d → ℤ => valueFn A f r M
          (fun a => Sum.elim z (0 : Fin m' → ℤ) (finSumFinEquiv.symm a))) Set.univ := by
  obtain ⟨N, hN0, hidp⟩ := IDPDilation.corollary_13 e Δ
  let G : ℕ := (2 * max Δ 1 + 1) ^ (2 ^ e - 1)
  let ℓ : ℕ := (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d
  have hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ := (Nat.lt_two_pow_self).le
  refine ⟨2 ^ ℓ * N, by positivity, fun {m' n} A hA htd r f => ?_⟩
  let cls : MatrixClass := {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      IDPDilation.DualTDLe S.2.2 e Finset.univ}
  have hcls : ClosedUnderInvertingColumns cls := by
    intro m'' n'' A'' hA'' j
    obtain ⟨hb, ht⟩ := hA''
    refine ⟨fun a c => ?_, IDPDilation.DTPCAux.invert_td A'' j ht⟩
    simp only [invertColumn]
    split_ifs
    · rw [abs_neg]; exact hb a c
    · exact hb a c
  have hmem : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls := ⟨hA, htd⟩
  set A' : Matrix (Fin d ⊕ Fin m') (Fin n ⊕ Fin d) ℤ := Matrix.fromCols (A.submatrix finSumFinEquiv id)
    (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) with hA'def
  have hA'b : ∀ i j, |A' i j| ≤ ((max Δ 1 : ℕ) : ℤ) := by
    intro i j
    rcases j with j | k
    · simp only [A', Matrix.fromCols_apply_inl, Matrix.submatrix_apply, id]
      exact (hA _ _).trans (by exact_mod_cast le_max_left Δ 1)
    · rcases i with a | b
      · simp only [A', Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.one_apply]
        split_ifs <;> simp
      · simp [A']
  have htd' : DualTDLe A' e Finset.univ := by
    have := IDPDilation.DTPCAux.td_extend A A' finSumFinEquiv.symm.toEmbedding ?_ htd
    · have hu : (Finset.univ : Finset (Fin (d + m'))).map finSumFinEquiv.symm.toEmbedding
          = Finset.univ := by
        ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
        exact ⟨finSumFinEquiv x, by simp⟩
      rwa [hu] at this
    · intro j'
      rcases j' with j | k
      · left; exact ⟨j, fun i => by simp [A']⟩
      · right
        intro i i' hii'
        rcases i with a | b
        · rcases i' with a' | b'
          · simp only [A', Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.one_apply]
            by_cases h1 : a = k
            · subst h1; right; rw [if_neg]; intro h; exact hii' (by rw [h])
            · left; rw [if_neg h1]
          · right; simp [A']
        · left; simp [A']
  have hG : ∀ y : Fin n ⊕ Fin d → ℤ, A' *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, A' *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y := by
    intro y hy
    obtain ⟨gs, hgs, hsum⟩ := IDPDilation.dual_treedepth_graver_bound A' (max Δ 1) hA'b e
      Finset.univ htd' y (fun i _ => by rw [hy]; rfl)
    refine ⟨gs, fun g hg => ?_, hsum⟩
    obtain ⟨h1, h2, h3⟩ := hgs g hg
    refine ⟨funext fun i => h1 i (Finset.mem_univ _), h2, fun j => ?_⟩
    refine le_trans ?_ h3
    exact Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  exact IDPDilation.lemma_17 cls N hN0 hidp hcls A hmem G hG ℓ hℓ r f
