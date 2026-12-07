-- Prove2me | solution 2 for GroundTheory.Automorphic.HermitianForm.adjointEquiv_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:21:31.35135+00:00
-- url     : https://prove2.me/submissions/1d75ae32-270b-4b57-832b-c1537f35dd94

import Mathlib
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_01.hex_86.Def_GroundTheory_AutomorphicForms_StableConjCyclic
import Definitions.hex_fd.hex_7b.Def_GroundTheory_AutomorphicForms_StableConjTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {V : Type*} [AddCommGroup V] [Module E V]
open GroundTheory.Automorphic.HermitianForm
variable (h : HermitianForm F E V)
theorem solution (a : V ≃ₗ[E] V) : h.adjointEquiv a⁻¹ = (h.adjointEquiv a)⁻¹ := by 
  first | rfl | exact map_inv₀ _ _ | exact map_inv _ _ | exact map_div₀ _ _ _ | exact map_div _ _ _ | (ext; simp) | simp | simp_all | ring | omega
