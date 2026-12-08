-- Prove2me | solution 1 for GlobalTheory.Mem.R3.MetBase.exists_nonreal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:45:42.297487+00:00
-- url     : https://prove2.me/submissions/1e64bbda-ed03-4168-b643-ab0b1ca33c60

import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

set_option autoImplicit false

open NumberField

theorem solution {K : Type} [Field K] (v : InfinitePlace K) (hv : v.IsComplex) :
    ∃ a : K, star (v.embedding a) ≠ v.embedding a := by
  classical
  by_contra h
  apply (InfinitePlace.isComplex_iff.mp hv)
  apply ComplexEmbedding.isReal_iff.mpr
  ext a
  exact Classical.byContradiction (fun ha => h ⟨a, ha⟩)
