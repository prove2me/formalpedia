-- Prove2me | solution 2 for GroundTheory.PAdicHodge.PhiModule.quotBasis_repr_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:38.139806+00:00
-- url     : https://prove2.me/submissions/c862e6c5-fe9c-4168-a6a3-9d24ea4f950b

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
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
variable {N N' : Submodule R M} (hc : IsCompl N N') {κ κ' : Type*} [Fintype κ] [Fintype κ']
  [DecidableEq κ] [DecidableEq κ'] (bN : Basis κ R N) (bN' : Basis κ' R N')
theorem solution (x : M) (i : κ') :
    (quotBasis hc bN').repr (Submodule.Quotient.mk x) i = bN'.repr (N'.projectionOnto N hc.symm x) i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
