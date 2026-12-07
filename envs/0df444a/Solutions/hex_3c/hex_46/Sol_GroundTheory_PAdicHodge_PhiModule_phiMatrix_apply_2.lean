-- Prove2me | solution 2 for GroundTheory.PAdicHodge.PhiModule.phiMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:14.797956+00:00
-- url     : https://prove2.me/submissions/0c745247-691b-4a72-82c9-8fb03f386da9

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution (b : Basis ι R M) (Φ : M →ₛₗ[φ] M) (i j : ι) :
    phiMatrix b Φ i j = b.repr (Φ (b j)) i := by 
  rfl
