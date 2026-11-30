-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_conj_mk_28057e60e1b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:06:38.554068+00:00
-- url     : https://prove2.me/submissions/2991245f-69f7-4e1a-8865-e2c73ace7eaa

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective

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
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (w : Fin (N + 1) → ℂ) (hw : w ≠ 0) :
    conj (Projectivization.mk ℂ w hw) = Projectivization.mk ℂ (conjVec w) (conjVec_ne_zero hw) :=
  Projectivization.map_mk _ _ _ _
end GroundTheory.Heights₂.Heights.CP
