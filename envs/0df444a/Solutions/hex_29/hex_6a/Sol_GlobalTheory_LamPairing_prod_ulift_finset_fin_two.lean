-- Prove2me | solution 1 for GlobalTheory.LamPairing.prod_ulift_finset_fin_two
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:36:57.961188+00:00
-- url     : https://prove2.me/submissions/1b1b236c-c541-4312-8b03-d15210d23ca2

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {M : Type} [CommMonoid M] (f : ULift.{0} (Finset (Fin 2)) → M) :
    ∏ I, f I = f ⟨∅⟩ * f ⟨{0}⟩ * f ⟨{1}⟩ * f ⟨{0, 1}⟩ := by
  rw [show (Finset.univ : Finset (ULift.{0} (Finset (Fin 2)))) = {⟨∅⟩, ⟨{0}⟩, ⟨{1}⟩, ⟨{0, 1}⟩} by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_assoc]
