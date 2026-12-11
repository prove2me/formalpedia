-- Prove2me | solution 1 for GlobalTheory.DblLagrNondeg.eq_zero_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T18:56:20.584763+00:00
-- url     : https://prove2.me/submissions/ba17cf50-bcea-4f06-8b80-560c86762fde

import Mathlib

theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (e : E) (h : ∀ t : E, Algebra.trace F E (t * e) = 0) : e = 0 := by
  have : Algebra.IsSeparable F E := Algebra.IsSeparable.of_integral F E
  have hnd := traceForm_nondegenerate F E
  exact hnd.2 e (fun t => by simpa [Algebra.traceForm_apply] using h t)
