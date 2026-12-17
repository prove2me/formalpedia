-- Prove2me | solution 1 for DownstreamSwap.grid_net
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:14:50.229485+00:00
-- url     : https://prove2.me/submissions/5a68da44-ea53-4e9d-a502-81cd9c432594

import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
open DownstreamSwap

private lemma unitBin (n : ℕ) (hn : 1 ≤ n) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ n) :
    ∃ i : Fin n, (i.val : ℝ) ≤ v ∧ v ≤ i.val + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 1 ≤ n ∧ v ≤ n
    · obtain ⟨i, hi⟩ := ih h.1 h.2
      exact ⟨i.castSucc, hi⟩
    · refine ⟨Fin.last n, ?_, ?_⟩
      · change (n : ℝ) ≤ v
        by_cases hn' : n = 0
        · simpa [hn'] using hv
        · exact le_of_not_ge fun h' => h ⟨by omega, h'⟩
      · simpa using hv'

theorem solution (d n : ℕ) (hn : 1 ≤ n) (C : Set (Fin d → ℝ))
    (hC : C.Nonempty) (hcube : C ⊆ cube d) :
    ∃ P : Finset (Fin d → ℝ), IsLinftyNet C P (1 / n) ∧ P.card ≤ n ^ d := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have bins (x : C) (j : Fin d) := unitBin n hn ((n : ℝ) * x.val j)
    (mul_nonneg hn'.le (hcube x.property j).1)
    (by simpa using mul_le_mul_of_nonneg_left (hcube x.property j).2 hn'.le)
  let code (x : C) (j : Fin d) := (bins x j).choose
  let rep (i : Fin d → Fin n) : C := if h : ∃ x, code x = i then h.choose else Classical.choice hC.to_subtype
  have hrep (x : C) : code (rep (code x)) = code x := by
    simp only [rep, dif_pos (show ∃ y, code y = code x from ⟨x,rfl⟩)]
    exact (show ∃ y, code y = code x from ⟨x,rfl⟩).choose_spec
  let P := Finset.univ.image (fun i => (rep i).val)
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact (rep i).property
  · intro y hy
    let x : C := ⟨y,hy⟩
    let z := rep (code x)
    refine ⟨z.val, Finset.mem_image.mpr ⟨code x, Finset.mem_univ _, rfl⟩,
      (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_⟩
    intro j
    have hi : code z j = code x j := congrFun (hrep x) j
    have h1 := (bins x j).choose_spec
    have h2 := (bins z j).choose_spec
    change (code x j).val ≤ (n : ℝ) * y j ∧ _ at h1
    change ((code z j).val : ℝ) ≤ n * z.val j ∧ n * z.val j ≤ (code z j).val + 1 at h2
    rw [hi] at h2
    change |y j - z.val j| ≤ 1 / n
    rw [le_div_iff₀ hn', ← abs_of_pos hn', ← abs_mul, abs_le]
    change _ ∧ (n : ℝ) * y j ≤ (code x j).val + 1 at h1
    constructor <;> nlinarith [h1.1,h1.2,h2.1,h2.2]
  · simpa [P] using (Finset.card_image_le (s := Finset.univ) (f := fun i => (rep i).val))
