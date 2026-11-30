-- Prove2me | solution 1 for GirthBethe.Sharp.inverse_information_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:06:35.963865+00:00
-- url     : https://prove2.me/submissions/b37d0157-2317-46a5-8132-fbffc1e60583

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals
import Definitions.hex_ed.hex_bf.Def_GirthBethe_Sharp_FiniteInfo
import Definitions.hex_e3.hex_c5.Def_GirthBethe_Sharp_BipartiteGraph
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw

open Finset
namespace GBx_PERM
open Finset GirthBethe.Sharp

theorem law_congr_iff {Ω β β' : Type*} [Fintype Ω] (P : Ω → ℝ) (Y : Ω → β) (Y' : Ω → β')
    (y : β) (y' : β') (h : ∀ ω, Y ω = y ↔ Y' ω = y') : law P Y y = law P Y' y' := by
  classical
  unfold law
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω; simp [h ω]

theorem condLaw_congr_iff {Ω α β β' : Type*} [Fintype Ω] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β)
    (Y' : Ω → β') (y : β) (y' : β') (h : ∀ ω, Y ω = y ↔ Y' ω = y') :
    condLaw P U Y y = condLaw P U Y' y' := by
  classical
  unfold condLaw
  rw [law_congr_iff P Y Y' y y' h]
  split_ifs
  · rfl
  · funext a
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω; simp [h ω]

end GBx_PERM
open GBx_PERM GirthBethe.Sharp in
theorem solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R))
    (μ : PerfMatching E → ℝ) (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (w : R) :
    ∑ u, infoGain gammaFun μ (matchXinv w) (matchX u) =
      ∑ y, infoGain gammaFun μ (matchXinv w) (matchXinv y) := by
  have hne : Nonempty (PerfMatching E) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have := hμ.2
    simp at this
  obtain ⟨σ⟩ := hne
  have hcard : Fintype.card L = Fintype.card R := Fintype.card_congr σ.1
  have hiff : ∀ (u : L) (y : R) (τ : PerfMatching E), matchX u τ = y ↔ matchXinv y τ = u := by
    intro u y τ
    simp only [matchX, matchXinv]
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [← h]; simp
  unfold infoGain
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, hcard, Finset.sum_comm (s := (Finset.univ : Finset L))]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun u _ => ?_))
  rw [law_congr_iff μ (matchX u) (matchXinv y) y u (hiff u y),
    condLaw_congr_iff μ (matchXinv w) (matchX u) (matchXinv y) y u (hiff u y)]
