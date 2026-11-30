-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.encQuadratic_injective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:12:53.20094+00:00
-- url     : https://prove2.me/submissions/1c580247-d2a2-4498-9b62-758d17ac69f5

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec

open NetworkEquilibriumCLS.LinearNash

theorem solution : ∀ {m m' : ℕ} (p : Quadratic m) (p' : Quadratic m'),
    encQuadratic p = encQuadratic p' → m = m' ∧ HEq p p' := by
  intro m m' p p' e
  have hm : m = m' := by
    have h1 := congrArg LinearChoresCLS.Codec.natVal e
    simp only [encQuadratic, List.append_assoc, LinearChoresCLS.Codec.natVal_spec] at h1
    exact h1
  subst hm
  refine ⟨rfl, heq_of_eq ?_⟩
  have h2 := congrArg (fun w => LinearChoresCLS.Codec.rowsOf (LinearChoresCLS.Codec.natRest w)) e
  simp only [encQuadratic, encVector, List.append_assoc, LinearChoresCLS.Codec.natRest_spec,
    LinearChoresCLS.Codec.rowsOf_spec, Prod.mk.injEq] at h2
  obtain ⟨hrows, hc⟩ := h2
  have hc' := congrArg (fun w => (LinearChoresCLS.Codec.ratsOf (w ++ [])).1) hc
  simp only [LinearChoresCLS.Codec.ratsOf_spec] at hc'
  have hQ : p.Q = p'.Q := by
    funext i j
    have := congrArg (fun l => (l.getD i.val []).getD j.val 0) hrows
    simpa using this
  have hcc : p.c = p'.c := by
    funext i
    have := congrArg (fun l => l.getD i.val 0) hc'
    simpa using this
  cases p; cases p'
  simp only at hQ hcc
  subst hQ; subst hcc; rfl
