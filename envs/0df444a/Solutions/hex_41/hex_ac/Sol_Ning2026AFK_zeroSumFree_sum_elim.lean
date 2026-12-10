-- Prove2me | solution 1 for Ning2026AFK.zeroSumFree_sum_elim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:41:27.557538+00:00
-- url     : https://prove2.me/submissions/403314f8-a38f-4a38-9d03-dd047de5c1b8

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib
open Ning2026AFK
theorem solution {ι ι' G G' : Type*} [AddCommMonoid G] [AddCommMonoid G']
    {s : ι → G} {t : ι' → G'} (hs : ZeroSumFree s) (ht : ZeroSumFree t) :
    ZeroSumFree (Sum.elim (fun i => (s i, (0 : G'))) (fun j => ((0 : G), t j))) := by
  classical
  intro T hT h
  have hsplit : T = T.toLeft.disjSum T.toRight := (Finset.toLeft_disjSum_toRight).symm
  rw [hsplit, Finset.sum_disjSum] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i ∈ T.toLeft, s i = 0 := by
    have := congrArg Prod.fst h
    simpa [Prod.fst_sum] using this
  have h2 : ∑ j ∈ T.toRight, t j = 0 := by
    have := congrArg Prod.snd h
    simpa [Prod.snd_sum] using this
  rcases hT with ⟨x, hx⟩
  rcases x with x | x
  · exact hs _ ⟨x, by simpa using hx⟩ h1
  · exact ht _ ⟨x, by simpa using hx⟩ h2
