-- Prove2me | solution 1 for SmallClassesNeighbourhood.Linear.profile_defect_distinct
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:56.350398+00:00
-- url     : https://prove2.me/submissions/3723de66-2f75-47b3-8ec8-ed7ca4b7ed3e

import Definitions.hex_14.hex_c1.Def_SmallClassesNeighbourhood_Linear_canonical

set_option autoImplicit false

open SmallClassesNeighbourhood.Linear

private theorem a179_trace_eq_iff {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (A : Finset V) (b c : V) :
    trace F A b = trace F A c ↔ ∀ a ∈ A, F.Adj b a ↔ F.Adj c a := by
  classical
  constructor
  · intro h a ha
    simpa only [trace, Finset.mem_filter, ha, true_and] using (Finset.ext_iff.mp h a)
  · intro h
    ext a
    simp only [trace, Finset.mem_filter]
    exact and_congr_right (h a)

theorem solution :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ C0 : ℕ, L ≤ C0 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : SimpleGraph V) (s : CanonicalData C0 F)
    (u v : V) (hu : u ∈ s.Bgood) (hv : v ∈ s.Bgood) (hne : u ≠ v),
    (s.P u, s.D u) ≠ (s.P v, s.D v) := by
  classical
  refine ⟨1, le_rfl, ?_⟩
  intro C0 _ V _ _ F s u v hu hv hne heq
  have hp := congrArg Prod.fst heq
  have hd := congrArg Prod.snd heq
  change trace F s.Q u = trace F s.Q v at hp
  have hsigma : sigmaSet F s.A s.R s.Q u = sigmaSet F s.A s.R s.Q v := by
    ext a
    simp only [sigmaSet, Finset.mem_filter]
    apply and_congr_right
    intro ha
    have hex : ∃ q, q ∈ s.Q ∧ trace F s.R q = trace F s.R a :=
      (s.good.1.2 a ha).exists
    have hq : rep F s.R s.Q a ∈ s.Q := by
      simp only [rep, dif_pos hex]
      exact (Classical.choose_spec hex).1
    have hr := (a179_trace_eq_iff F s.Q u v).mp hp (rep F s.R s.Q a) hq
    exact ⟨fun h => (hr.mp h.symm).symm, fun h => (hr.mpr h.symm).symm⟩
  change symmDiff (trace F s.A u) (sigmaSet F s.A s.R s.Q u) =
    symmDiff (trace F s.A v) (sigmaSet F s.A s.R s.Q v) at hd
  rw [hsigma] at hd
  have htrace : trace F s.A u = trace F s.A v := symmDiff_left_inj.mp hd
  exact hne (s.pair.2.2.2.1 (Finset.mem_sdiff.mp (s.good.2.1 hu)).1
    (Finset.mem_sdiff.mp (s.good.2.1 hv)).1 htrace)

