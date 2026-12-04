-- Prove2me | solution 1 for QTolTest1673.Unified.display_2_3_classes
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:56:22.885664+00:00
-- url     : https://prove2.me/submissions/c226bf08-2a11-4d6d-aaad-83f7aa905fb3

import Definitions.hex_5f.hex_36.Def_QTolTest1673_Unified_Classes

open FourierDimTesting102.Quantum QTolTest1673.Unified

theorem qtd23_perp_coord {n : ℕ} (T : Finset (Fin n)) (z : V n) :
    z ∈ perp (coordSubspace T) ↔ ∀ i ∈ T, z i = 0 := by
  constructor
  · intro hz i hi
    have hmem : (Pi.single i (1 : ZMod 2) : V n) ∈ coordSubspace T := by
      intro j hj
      by_cases h : j = i
      · exact h ▸ hi
      · exact absurd (by simp [h]) hj
    have := hz _ hmem
    simpa [single_dotProduct] using this
  · intro hz u hu
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : u j = 0
    · simp [h]
    · simp [hz j (hu j h)]

theorem qtd23_junta_iff {n : ℕ} (T : Finset (Fin n)) (f : BoolFn n) :
    (∀ x y : V n, (∀ i ∈ T, x i = y i) → f x = f y) ↔ f ∈ blockConst (coordSubspace T) := by
  constructor
  · intro hf x z hz
    rw [qtd23_perp_coord] at hz
    exact hf _ _ fun i hi => by simp [hz i hi]
  · intro hf x y hxy
    have hz : y - x ∈ perp (coordSubspace T) := by
      rw [qtd23_perp_coord]
      intro i hi
      simp [hxy i hi]
    have := hf x (y - x) hz
    rw [add_sub_cancel] at this
    exact this.symm

theorem qtd23_lin_sub {n k : ℕ} (f : BoolFn n) (hf : f ∈ linJunta n k) :
    f ∈ ⋃ W ∈ famDim n k, blockConst W := by
  obtain ⟨A, h, hfA⟩ := hf
  let W : Submodule (ZMod 2) (V n) := Submodule.span (ZMod 2) (Set.range fun i => A i)
  refine Set.mem_iUnion₂.mpr ⟨W, ?_, ?_⟩
  · have := finrank_range_le_card (R := ZMod 2) (b := fun i => A i)
    rw [Fintype.card_fin] at this
    exact this
  · intro x z hz
    have hAz : A.mulVec z = 0 := by
      ext i
      exact hz (A i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [hfA, hfA, Matrix.mulVec_add, hAz, add_zero]

theorem qtd23_sub_lin {n k : ℕ} (W : Submodule (ZMod 2) (V n)) (hW : W ∈ famDim n k)
    (f : BoolFn n) (hf : f ∈ blockConst W) : f ∈ linJunta n k := by
  classical
  let b := Module.finBasis (ZMod 2) W
  let d := Module.finrank (ZMod 2) W
  have hd : d ≤ k := hW
  let A : Matrix (Fin k) (Fin n) (ZMod 2) := fun i =>
    if h : i.val < d then (b ⟨i.val, h⟩ : V n) else 0
  have hker : ∀ z : V n, A.mulVec z = 0 → z ∈ perp W := by
    intro z hz u hu
    have hb : ∀ j, (b j : V n) ⬝ᵥ z = 0 := by
      intro j
      have := congrFun hz ⟨j.val, lt_of_lt_of_le j.isLt hd⟩
      change A ⟨j.val, _⟩ ⬝ᵥ z = 0 at this
      have hAi : A ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ = (b j : V n) := by
        show (if h : j.val < d then (b ⟨j.val, h⟩ : V n) else 0) = b j
        rw [dif_pos j.isLt]
      rwa [hAi] at this
    have hsum := b.sum_repr ⟨u, hu⟩
    have hu' : u = ∑ j, (b.repr ⟨u, hu⟩ j) • (b j : V n) := by
      have := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [hu', sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, hb j, smul_zero]
  refine ⟨A, fun y => if hy : ∃ x, A.mulVec x = y then f hy.choose else false, fun x => ?_⟩
  have hex : ∃ x', A.mulVec x' = A.mulVec x := ⟨x, rfl⟩
  dsimp only
  rw [dif_pos hex]
  have hspec := hex.choose_spec
  have hz : x - hex.choose ∈ perp W := by
    apply hker
    rw [Matrix.mulVec_sub, hspec, sub_self]
  have := hf hex.choose (x - hex.choose) hz
  rw [add_sub_cancel] at this
  exact this

theorem solution (n k : ℕ) :
    linJunta n k = ⋃ W ∈ famDim n k, blockConst W ∧
      junta n k = ⋃ W ∈ famJunta n k, blockConst W := by
  constructor
  · ext f
    constructor
    · exact qtd23_lin_sub f
    · intro hf
      obtain ⟨W, hW, hfW⟩ := Set.mem_iUnion₂.mp hf
      exact qtd23_sub_lin W hW f hfW
  · ext f
    constructor
    · rintro ⟨T, hT, hf⟩
      exact Set.mem_iUnion₂.mpr ⟨coordSubspace T, ⟨T, hT, rfl⟩, (qtd23_junta_iff T f).mp hf⟩
    · intro hf
      obtain ⟨W, ⟨T, hT, rfl⟩, hfW⟩ := Set.mem_iUnion₂.mp hf
      exact ⟨T, hT, (qtd23_junta_iff T f).mpr hfW⟩
