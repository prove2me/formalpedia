-- Prove2me | solution 1 for ProperEqExtensive.Sec3.properBRVert_subopt_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:05:15.821754+00:00
-- url     : https://prove2.me/submissions/a71cffa5-8710-4bdb-95d7-b1e63a49cba6

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem properBRVert_subopt_mass' {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) :
    ∃ w : (κ → ℝ) → ℝ, (∀ s ∈ V, 0 < w s) ∧ ∑ s ∈ V, w s = 1 ∧ x = ∑ s ∈ V, w s • s ∧
      ∑ s ∈ V.filter (fun s => ∃ s' ∈ V, ip u s < ip u s'), w s ≤ ε * V.card := by
  obtain ⟨w, hpos, hsum, hxw, hord⟩ := hx
  refine ⟨w, hpos, hsum, hxw, ?_⟩
  have hle1 : ∀ s ∈ V, w s ≤ 1 := fun s hs => by
    rw [← hsum]; exact Finset.single_le_sum (fun t ht => (hpos t ht).le) hs
  have hterm : ∀ s ∈ V.filter (fun s => ∃ s' ∈ V, ip u s < ip u s'), w s ≤ ε := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨hsV, s', hs', hlt⟩ := hs
    have h1 := hord s hsV s' hs' hlt
    have h2 := hle1 s' hs'
    nlinarith
  calc ∑ s ∈ V.filter (fun s => ∃ s' ∈ V, ip u s < ip u s'), w s
      ≤ ∑ s ∈ V.filter (fun s => ∃ s' ∈ V, ip u s < ip u s'), ε := Finset.sum_le_sum hterm
    _ = (V.filter (fun s => ∃ s' ∈ V, ip u s < ip u s')).card * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V.card * ε := by
        gcongr
        exact Finset.filter_subset _ _
    _ = ε * V.card := mul_comm _ _

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) :
    ∃ w : (κ → ℝ) → ℝ, (∀ s ∈ V, 0 < w s) ∧ ∑ s ∈ V, w s = 1 ∧ x = ∑ s ∈ V, w s • s ∧
      ∑ s ∈ V.filter (fun s => ∃ s' ∈ V, ip u s < ip u s'), w s ≤ ε * V.card :=
  ProperEqExtensive.Sec3.properBRVert_subopt_mass' V u ε hε x hx
