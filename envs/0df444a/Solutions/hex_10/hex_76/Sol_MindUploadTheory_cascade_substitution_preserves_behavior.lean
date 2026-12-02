-- Prove2me | solution 1 for MindUploadTheory.cascade_substitution_preserves_behavior
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:39:24.984809+00:00
-- url     : https://prove2.me/submissions/f5d682b2-7f62-4ace-bc54-0b09f573df1f

import Mathlib.Logic.Basic

theorem solution {I M O SA SA' SB : Type*}
    (stepA : SA → I → SA) (outA : SA → M) (stepA' : SA' → I → SA') (outA' : SA' → M)
    (stepB : SB → M → SB) (outB : SB → O) (a : SA) (a' : SA')
    (hA : ∀ w : List I, outA (w.foldl stepA a) = outA' (w.foldl stepA' a')) (s : SB) :
    ∀ w : List I,
      outB (w.foldl (fun (p : SA × SB) (i : I) => (stepA p.1 i, stepB p.2 (outA p.1))) (a, s)).2 =
      outB (w.foldl (fun (p : SA' × SB) (i : I) => (stepA' p.1 i, stepB p.2 (outA' p.1))) (a', s)).2 := by
  -- Induction on the input word, generalising the states of `A`, `A'` and `B`.
  -- Invariant: `A` and `A'` agree on every future word, and `B` holds the same state.
  have key : ∀ (w : List I) (a : SA) (a' : SA') (s : SB),
      (∀ v : List I, outA (v.foldl stepA a) = outA' (v.foldl stepA' a')) →
      (w.foldl (fun (p : SA × SB) (i : I) => (stepA p.1 i, stepB p.2 (outA p.1))) (a, s)).2 =
      (w.foldl (fun (p : SA' × SB) (i : I) => (stepA' p.1 i, stepB p.2 (outA' p.1))) (a', s)).2 := by
    intro w
    induction w with
    | nil => intro a a' s _; rfl
    | cons i w ih =>
      intro a a' s h
      simp only [List.foldl_cons]
      have h0 : outA a = outA' a' := by simpa using h []
      rw [h0]
      apply ih
      intro v
      simpa using h (i :: v)
  intro w
  exact congrArg outB (key w a a' s hA)
