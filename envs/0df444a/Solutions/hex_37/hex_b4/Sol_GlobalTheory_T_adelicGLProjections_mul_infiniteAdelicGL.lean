-- Prove2me | solution 1 for GlobalTheory.T.adelicGLProjections_mul_infiniteAdelicGL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:05:23.607738+00:00
-- url     : https://prove2.me/submissions/616daa72-d9c3-46d4-a298-9cb4f03ade19

import Mathlib
import Definitions.hex_47.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsMulInfiniteAdelicGL
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_5b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsMulInfiniteAdelicGLStatement
import Theorems.hex_d1.hex_5d.Thm_GlobalTheory_SchurExt_prS_prO_mul_infGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))) (g : GA E a) (y : GL (Fin a) (Cinf E)), prS S a (g * infGL E a y) = prS S a g * infGL E a y ∧ prO S a (g * infGL E a y) = prO S a g := by
  first | exact @GlobalTheory.SchurExt.prS_prO_mul_infGL | (intros; apply GlobalTheory.SchurExt.prS_prO_mul_infGL <;> all_goals assumption)
