-- Prove2me | solution 1 for InterviewSched.corollary_39_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:13.376816+00:00
-- url     : https://prove2.me/submissions/f022ca58-71e2-47de-8b3f-bd6f989bd9e5

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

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

private theorem interviewsOne (t : ℕ) (l : List (Fin n × Fin m)) (s : State n m) :
    ∀ e ∈ (interviewEntries 1 t l s).1, e.phase = 1 := by
  induction l generalizing s with
  | nil => simp [interviewEntries]
  | cons p l ih =>
    simp only [interviewEntries, List.mem_cons]
    rintro e (rfl | h)
    · rfl
    · exact ih _ _ h

private theorem daOne (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (t f : ℕ) (s : State n m) : ∀ e ∈ (daEntries I ω L 1 t f s).1, e.phase = 1 := by
  induction f generalizing s with
  | zero => simp [daEntries]
  | succ f ih =>
    rw [daEntries]
    split
    · simp
    · simp only [List.mem_cons]
      rintro e (rfl | h)
      · rfl
      · exact ih _ _ h

private theorem phaseOne (I : Instance n m) (ω : ValueTable n m) {sel : Selector n m}
    (hsel : IsMaxMatchingSelector sel) (f t : ℕ) (s : State n m) :
    (∀ e ∈ (phase1Loop I ω sel f t s).log, e.phase = 1) ∧
    (∀ it ∈ (phase1Loop I ω sel f t s).iters, ∀ p ∈ it.M, partner it.start.μ p.2 = none) := by
  induction f generalizing s t with
  | zero => simp [phase1Loop]
  | succ f ih =>
    have hm : ∀ p ∈ sel s (interviewGraph I ω s (pendingApplicants s)),
        partner s.μ p.2 = none := by
      intro p hp
      exact (Finset.mem_filter.mp ((hsel s _).1.1 hp)).2.2.1
    rw [phase1Loop]
    dsimp only
    split
    · simp
    · split
      · constructor
        · intro e he
          rcases List.mem_append.mp he with h | h
          · rcases List.mem_append.mp h with h | h
            · exact interviewsOne _ _ _ _ h
            · exact daOne _ _ _ _ _ _ _ h
          · exact (ih _ _).1 _ h
        · intro it hit
          rcases List.mem_cons.mp hit with rfl | h
          · exact hm
          · exact (ih _ _).2 _ h
      · simp only [List.not_mem_nil, false_implies, implies_true, List.mem_singleton,
          forall_eq, true_and]
        exact hm

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hgood : ¬ Alg2KBad I ω sel (alg2K n m)) :
    (∀ (t : ℕ) (e : Entry n m) (a : Fin n), (alg2 I ω sel).entry t = some e → e.phase = 2 →
      (e.info.app, e.info.pos) ∉ e.before.Z → partner e.before.μ e.info.pos = some a →
      LikeEachOther I ω e.before.Z a e.info.pos → e.info.act = Act.rejectNoInterview) ∧
    (∀ it ∈ (alg2 I ω sel).phase1.iters, ∀ p ∈ it.M, partner it.start.μ p.2 = none) := by
  unfold Alg2KBad IsKBad at hgood
  obtain ⟨_, t₀, ht, _⟩ := not_not.mp hgood
  have hn : (alg2 I ω sel).phase1.fellBack ≠ true := by
    intro h
    simp [Alg2Run.t0, h] at ht
  unfold alg2 at hn ⊢
  dsimp only at hn ⊢
  split
  · rename_i h
    rw [if_pos h] at hn
    exact (hn h).elim
  · dsimp only
    refine ⟨?_, (phaseOne I ω hsel _ _ _).2⟩
    intro t e a he hp hz hm hl
    unfold Alg2Run.entry at he
    split at he <;> try contradiction
    have hmem := List.mem_of_getElem? he
    rcases List.mem_append.mp hmem with h | h
    · exact (by have := (phaseOne I ω hsel _ _ _).1 _ h; omega)
    · obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp h
      obtain ⟨⟨a', s'⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact rejectStep hI.2 hs hz hm hl
