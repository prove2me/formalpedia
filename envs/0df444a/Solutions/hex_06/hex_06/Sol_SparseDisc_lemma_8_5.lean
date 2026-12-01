-- Prove2me | solution 1 for SparseDisc.lemma_8_5
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T02:57:01.511617+00:00
-- url     : https://prove2.me/submissions/582ad6c3-6e4c-41a1-bb9b-940150987e35

import Definitions.hex_0a.hex_ec.Def_SparseDisc_IsCGood
import Definitions.hex_cf.hex_4b.Def_SparseDisc_IsInstance
import Definitions.hex_fd.hex_86.Def_SparseDisc_InstDiscLE

open SparseDisc

private def extendSign {ι : Type} [DecidableEq ι] (U : Finset ι) (z : Cube U) : Cube ι :=
  fun j => if h : j ∈ U then z ⟨j, h⟩ else 1

private theorem restrict_hamming_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Finset ι) (x y : Cube ι) :
    hammingDist (restrictTo U x) (restrictTo U y) ≤ hammingDist x y := by
  unfold hammingDist
  apply Finset.card_le_card_of_injOn (fun j : ↥U => j.val)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · exact Subtype.val_injective.injOn

private theorem extend_hamming {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Finset ι) (x y : Cube U) :
    hammingDist (extendSign U x) (extendSign U y) = hammingDist x y := by
  unfold hammingDist
  have he : Finset.univ.filter (fun j => extendSign U x j ≠ extendSign U y j) =
      (Finset.univ.filter (fun j : ↥U => x j ≠ y j)).image Subtype.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    by_cases hj : j ∈ U
    · constructor
      · intro h
        exact ⟨⟨j, hj⟩, by simpa only [extendSign, dif_pos hj] using h, rfl⟩
      · rintro ⟨⟨i, hi⟩, h, rfl⟩
        simpa only [extendSign, dif_pos hi] using h
    · simp only [extendSign, dif_neg hj, ne_eq, not_true_eq_false, false_iff]
      rintro ⟨⟨i, hi⟩, _, rfl⟩
      exact hj hi
  rw [he, Finset.card_image_of_injective _ Subtype.val_injective]

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V) (c : ℝ) (_hc : 1 ≤ c) :
    (IsCGood G c ↔
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : V → Cube ι → ℝ) (U : V → Finset ι),
        IsInstance g U → IsTwoSparseSupp U → instGraph U ≤ G → InstDiscLE g c) ∧
    ∀ c' : ℝ, c ≤ c' → IsCGood G c → IsCGood G c' := by
  constructor
  · constructor
    · intro hGood ι _ _ g U hg hTwo hGraph
      let φ (v : V) (z : Cube (U v)) : ℝ := g v (extendSign (U v) z)
      have hOdd (v : V) : IsOdd (φ v) := by
        intro z
        change g v (extendSign (U v) (-z)) = -g v (extendSign (U v) z)
        rw [← (hg v).1]
        apply (hg v).2.2
        intro j hj
        simp [extendSign, hj]
      have hLip (v : V) : IsLip 2 (φ v) := by
        intro x y
        simpa only [φ, extend_hamming] using
          (hg v).2.1 (extendSign (U v) x) (extendSign (U v) y)
      let Z (v : V) : Set (Cube (U v)) := {z | |φ v z| ≤ c}
      have hCoarse (v : V) : IsCoarse c (Z v) := by
        refine ⟨?_, φ v, hOdd v, hLip v, Set.Subset.rfl⟩
        intro z
        change |φ v z| ≤ c ↔ |φ v (-z)| ≤ c
        rw [hOdd v z, abs_neg]
      obtain ⟨x, hx⟩ := hGood ι U Z hTwo hGraph hCoarse
      refine ⟨x, fun v => ?_⟩
      have he : g v (extendSign (U v) (restrictTo (U v) x)) = g v x :=
        (hg v).2.2 _ _ (fun j hj => by simp [extendSign, restrictTo, hj])
      have hv := hx v
      change |g v (extendSign (U v) (restrictTo (U v) x))| ≤ c at hv
      exact he ▸ hv
    · intro hInst ι _ _ U Z hTwo hGraph hCoarse
      classical
      choose φ hOdd hLip hSub using fun v => (hCoarse v).2
      let g (v : V) (x : Cube ι) := φ v (restrictTo (U v) x)
      have hg : IsInstance g U := by
        intro v
        refine ⟨fun z => hOdd v (restrictTo (U v) z), ?_, ?_⟩
        · intro x y
          apply (hLip v _ _).trans
          have h := restrict_hamming_le (U v) x y
          gcongr
        · intro x y hxy
          exact congrArg (φ v) (funext fun j => hxy j j.2)
      obtain ⟨x, hx⟩ := hInst ι g U hg hTwo hGraph
      exact ⟨x, fun v => hSub v (hx v)⟩
  · intro c' hcc hGood ι _ _ U Z hTwo hGraph hCoarse
    apply hGood ι U Z hTwo hGraph
    intro v
    obtain ⟨hSymm, φ, hOdd, hLip, hSub⟩ := hCoarse v
    exact ⟨hSymm, φ, hOdd, hLip, fun _ hz => hSub (hz.trans hcc)⟩
