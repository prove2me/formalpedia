-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_projPoint_conj_12ff8c9bed04
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:50.063447+00:00
-- url     : https://prove2.me/submissions/d7f7718f-87b8-4225-8be4-318e322e024e

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Theorems.hex_11.hex_70.Thm_P2M_GroundTheory_Heights__Heights_CP_conj_mk_28057e60e1b0
import Theorems.hex_7b.hex_29.Thm_P2M_GroundTheory_Heights__Heights_evalAt_conj_0a36b689fa81
import Theorems.hex_5f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_projPoint_ext_b66146dd91c6
import Theorems.hex_4c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_mem_projPoint_c1b647c5ed52

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
variable {A : Type*} [CommRing A]
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (ρ : A →+* ℂ) (v : CP N) :
    projPoint ((starRingEnd ℂ).comp ρ) (CP.conj v) = projPoint ρ v := by
  induction v using Projectivization.ind with
  | h w hw =>
    rw [CP.conj_mk]
    refine projPoint_ext fun d f hf => ?_
    rw [mem_projPoint _ _ _ hf, mem_projPoint _ _ _ hf, evalAt_conj, map_eq_zero]
end GroundTheory.Heights₂.Heights
