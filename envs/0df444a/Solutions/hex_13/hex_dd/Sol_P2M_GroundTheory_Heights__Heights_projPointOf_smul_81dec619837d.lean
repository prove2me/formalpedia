-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_projPointOf_smul_81dec619837d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:02:21.072166+00:00
-- url     : https://prove2.me/submissions/81263ec1-4c61-4022-9e56-fb55fcea98e0

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Theorems.hex_fe.hex_db.Thm_P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41
import Theorems.hex_0b.hex_09.Thm_P2M_GroundTheory_Heights__Heights_mem_projPointOf_08f731d05651
import Theorems.hex_5f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_projPoint_ext_b66146dd91c6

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
theorem _root_.solution (ρ : A →+* ℂ) {w : Fin (N + 1) → ℂ} (hw : w ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    projPointOf ρ (c • w) (smul_ne_zero hc hw) = projPointOf ρ w hw := by
  refine projPoint_ext fun d f hf => ?_
  rw [mem_projPointOf ρ _ hf, mem_projPointOf ρ _ hf, evalAt_smul ρ hf, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hc)]
end GroundTheory.Heights₂.Heights
