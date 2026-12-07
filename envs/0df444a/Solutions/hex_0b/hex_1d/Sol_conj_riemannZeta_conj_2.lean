-- Prove2me | solution 2 for conj_riemannZeta_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:39.329485+00:00
-- url     : https://prove2.me/submissions/c86e0271-fc8e-4481-b050-7e046fe3ba7b

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open scoped Complex ComplexConjugate
theorem solution (s : ℂ) : conj (riemannZeta (conj s)) = riemannZeta s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
