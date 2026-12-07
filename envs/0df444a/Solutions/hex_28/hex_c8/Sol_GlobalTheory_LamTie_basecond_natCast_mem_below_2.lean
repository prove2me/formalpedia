-- Prove2me | solution 2 for GlobalTheory.LamTie.basecond_natCast_mem_below
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:34:42.493307+00:00
-- url     : https://prove2.me/submissions/e8772ce4-204c-40c5-abf4-e0f6bfe0de23

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlacesStatement
import Definitions.hex_1f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseCondOfSplitPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
open GlobalTheory GlobalTheory.LamTie
theorem solution {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    (n : OF E) ∈ (below P).asIdeal ↔ (n : 𝓞 E) ∈ P.asIdeal := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
