-- Prove2me | solution 1 for LinearSAT.dpll_sound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:06:18.709031+00:00
-- url     : https://prove2.me/submissions/938ee52a-c59b-4b62-a85c-837a69b5cb0f

import Definitions.hex_48.hex_69.Def_LinearSAT_DPLL

open LinearSAT

theorem solution (G : Clause) (D : CNF) (h : Refutes G D) :
    ¬ Compatible G D := by
  induction h with
  | @conflict G D hmem =>
    rintro ⟨v, _, hvD⟩
    rcases hvD ∅ hmem with ⟨l, hl, _⟩
    exact (Finset.notMem_empty l) hl
  | @unit G D l hmem _ ih =>
    rintro ⟨v, hvG, hvD⟩
    rcases hvD {l} hmem with ⟨l', hl', hv'⟩
    rw [Finset.mem_singleton] at hl'
    subst hl'
    apply ih
    refine ⟨v, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxG
      · exact hv'
      · exact hvG x hxG
    · intro c hc
      exact hvD c (Finset.mem_of_mem_erase hc)
  | @elim G D c l _ _ _ _ ih =>
    rintro ⟨v, hvG, hvD⟩
    apply ih
    exact ⟨v, hvG, fun c' hc' => hvD c' (Finset.mem_of_mem_erase hc')⟩
  | @reduce G D c l hlG _ hcD _ ih =>
    rintro ⟨v, hvG, hvD⟩
    apply ih
    refine ⟨v, hvG, ?_⟩
    intro c' hc'
    rcases Finset.mem_insert.mp hc' with rfl | hc'D
    · rcases hvD c hcD with ⟨l', hl'c, hvl'⟩
      refine ⟨l', Finset.mem_erase.mpr ⟨?_, hl'c⟩, hvl'⟩
      intro heq
      have hvl : v l.1 = l.2 := hvG l hlG
      rw [heq] at hvl'
      simp only [opposite] at hvl'
      rw [hvl] at hvl'
      cases hb : l.2 <;> simp [hb] at hvl'
    · exact hvD c' (Finset.mem_of_mem_erase hc'D)
  | @split G D l _ _ ih1 ih2 =>
    rintro ⟨v, hvG, hvD⟩
    by_cases hvl : v l.1 = l.2
    · apply ih1
      refine ⟨v, ?_, hvD⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxG
      · exact hvl
      · exact hvG x hxG
    · apply ih2
      refine ⟨v, ?_, hvD⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxG
      · simp only [opposite]
        cases h1 : v l.1 <;> cases h2 : l.2 <;> simp_all
      · exact hvG x hxG
