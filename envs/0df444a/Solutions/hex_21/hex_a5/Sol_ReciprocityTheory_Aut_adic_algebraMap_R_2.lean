-- Prove2me | solution 2 for ReciprocityTheory.Aut.adic_algebraMap_R
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:18.273818+00:00
-- url     : https://prove2.me/submissions/333246fb-02db-4171-bbcf-364a82163e80

import Mathlib
import Definitions.hex_0a.hex_fb.Def_ReciprocityTheory_Automorphisms_PlaceA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.Aut
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)
theorem solution (a : R) :
    algebraMap R (v.adicCompletion K) a = algebraMap K (v.adicCompletion K) (algebraMap R K a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
