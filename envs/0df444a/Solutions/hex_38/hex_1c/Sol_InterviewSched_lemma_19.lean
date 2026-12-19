-- Prove2me | solution 1 for InterviewSched.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:14.599731+00:00
-- url     : https://prove2.me/submissions/b5e3dfb6-1cc5-4c87-abed-efabbed794fe

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

open Classical MeasureTheory InterviewSched
open scoped ENNReal

variable {n m : ℕ} {I : Instance n m} {ω : ValueTable n m}

private theorem rejectStep (hI : I.PositionsExAnteEquiv) {s s' : State n m}
    {e : StepInfo n m} {a : Fin n} (hs : step I ω s = some (e, s'))
    (hz : (e.app, e.pos) ∉ s.Z) (hm : partner s.μ e.pos = some a)
    (hl : LikeEachOther I ω s.Z a e.pos) : e.act = Act.rejectNoInterview := by
  obtain ⟨u, hu⟩ := hI
  have hlt : (uZ I ω s.Z e.pos e.app : WithBot ℝ) < posVal I ω s.Z s.μ e.pos := by
    have ha := hl.2.2
    rw [hu] at ha
    simp [posVal, hm, uZ, hz, hl.2.1, hu, ha]
  unfold step at hs
  split at hs <;> try contradiction
  split at hs <;> try contradiction
  split at hs
  · rename_i h
    cases hs
    exact (hlt.asymm h.2).elim
  · split at hs
    · cases hs
      exact if_neg hz
    · rename_i h
      cases hs
      exact (h hlt.le).elim

private theorem getStep {t : ℕ} {e : StepInfo n m} (he : alg1Info I ω t = some e) :
    step I ω (alg1Trace I ω (t - 1)) = some (e, alg1Trace I ω t) := by
  cases t with
  | zero => simp [alg1Info, iterInfo] at he
  | succ t =>
    simp only [alg1Info, iterInfo, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Option.map_eq_some_iff] at he
    obtain ⟨⟨a, s⟩, hs, h⟩ := he
    change a = e at h
    subst a
    simp [alg1Trace, stateAt, hs]

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.PositionsExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (e : StepInfo n m) (a : Fin n) (he : alg1Info I ω t = some e)
    (hZ : (e.app, e.pos) ∉ (alg1Trace I ω (t - 1)).Z)
    (hmatch : partner (alg1Trace I ω (t - 1)).μ e.pos = some a)
    (hlike : LikeEachOther I ω (alg1Trace I ω (t - 1)).Z a e.pos) :
    e.act = Act.rejectNoInterview := by
  exact rejectStep hI (getStep he) hZ hmatch hlike
