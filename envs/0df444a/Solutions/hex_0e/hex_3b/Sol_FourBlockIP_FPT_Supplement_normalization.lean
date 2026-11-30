-- Prove2me | solution 1 for FourBlockIP.FPT.Supplement.normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:12:00.038941+00:00
-- url     : https://prove2.me/submissions/200c9e77-2580-4c0d-a28d-40508b821f3b

import Mathlib
import Definitions.hex_fa.hex_ac.Def_FourBlockIP_FPT_Supplement_FairMatching

namespace FourBlockIP.FPT.Supplement.NRMAux

open FairMatchingInstance

theorem load_le (I : FairMatchingInstance) (m : Fin I.nU → Fin I.k) (v : Fin I.k) :
    I.load m v ≤ I.nU := by
  unfold load
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem colorCount_le (I : FairMatchingInstance) (m : Fin I.nU → Fin I.k) (v : Fin I.k)
    (c : Fin I.nC) : I.colorCount m v c ≤ I.nU := by
  unfold colorCount
  exact (Finset.card_filter_le _ _).trans (by simp)

end FourBlockIP.FPT.Supplement.NRMAux

open FourBlockIP.FPT.Supplement FourBlockIP.FPT.Supplement.FairMatchingInstance in
theorem solution (I : FairMatchingInstance) :
    ({ I with
        qMinus := max I.qMinus 0
        qPlus := min I.qPlus (I.nU : ℤ)
        ell := min I.ell I.nU } : FairMatchingInstance).IsYes ↔ I.IsYes := by
  simp only [IsYes, IsLeftPerfect, IsFair, load, colorCount]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, h1, fun v c c' => (h2 v c c').trans (by exact_mod_cast min_le_left _ _),
      fun v => ⟨(le_max_left _ _).trans (h3 v).1, (h3 v).2.trans (min_le_left _ _)⟩⟩
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, h1, fun v c c' => ?_, fun v => ⟨max_le (h3 v).1 (by positivity),
      le_min (h3 v).2 (by exact_mod_cast NRMAux.load_le I m v)⟩⟩
    have hc := NRMAux.colorCount_le I m v c
    have := h2 v c c'
    unfold colorCount at hc
    push_cast
    rw [le_min_iff]
    refine ⟨this, ?_⟩
    have h0 : (0 : ℤ) ≤ ((Finset.univ.filter fun u => m u = v ∧ I.col u = c').card : ℤ) := by positivity
    have : ((Finset.univ.filter fun u => m u = v ∧ I.col u = c).card : ℤ) ≤ I.nU := by exact_mod_cast hc
    linarith
