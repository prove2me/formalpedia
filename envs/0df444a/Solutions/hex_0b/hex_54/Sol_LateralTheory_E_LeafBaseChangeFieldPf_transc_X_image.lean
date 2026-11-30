-- Prove2me | solution 1 for LateralTheory.E.LeafBaseChangeFieldPf.transc_X_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:50:16.868079+00:00
-- url     : https://prove2.me/submissions/62e85d17-8eb4-46f6-8589-d10d6fe50128

import Definitions.hex_55.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveVCut
import Definitions.hex_bf.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafBaseChangeFieldPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
open LateralTheory LateralTheory.E LateralTheory.E.LeafBaseChangeFieldPf
namespace LateralTheory.E.LeafBaseChangeFieldPf
theorem _root_.solution {G L : Type} [Field G] [Field L] [Algebra (RatFunc G) L] [Algebra G L]
    [IsScalarTower G (RatFunc G) L] : Transcendental G (algebraMap (RatFunc G) L RatFunc.X) := by
  rw [transcendental_iff_injective]
  intro p q h
  rw [aeval_algebraMap_apply, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    RatFunc.aeval_X_left_eq_algebraMap] at h
  exact RatFunc.algebraMap_injective G ((algebraMap (RatFunc G) L).injective h)
end LateralTheory.E.LeafBaseChangeFieldPf
