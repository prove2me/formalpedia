-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.exists_det_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:39:14.855209+00:00
-- url     : https://prove2.me/submissions/e76cf875-a766-44ac-896b-b01123967898

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_a5.hex_03.Thm_GroundTheory_PAdicHodge_PhiModule_det_phiMatrix_adapted
import Theorems.hex_57.hex_18.Thm_GroundTheory_PAdicHodge_exists_isCompl_of_isTorsionFree_quotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk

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
variable [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (Φ : M →ₛₗ[φ] M) (N : Submodule R M) (h : IsStable Φ N)
    [Module.IsTorsionFree R (M ⧸ N)] [Module.Free R N] [Module.Finite R N]
    [Module.Free R (M ⧸ N)] :
    ∃ b : Basis (Module.Free.ChooseBasisIndex R N ⊕ Module.Free.ChooseBasisIndex R (M ⧸ N)) R M,
      (phiMatrix b Φ).det = (phiMatrix (Module.Free.chooseBasis R N) (restrict Φ N h)).det *
        (phiMatrix (Module.Free.chooseBasis R (M ⧸ N)) (quot Φ N h)).det := by
  classical
  obtain ⟨N', hc⟩ := exists_isCompl_of_isTorsionFree_quotient N
  let bN := Module.Free.chooseBasis R N
  let bQ := Module.Free.chooseBasis R (M ⧸ N)
  let bN' := bQ.map (N.quotientEquivOfIsCompl N' hc)
  have hq : quotBasis hc bN' = bQ := by
    ext i
    simp [quotBasis, bN']
  refine ⟨adaptedBasis hc bN bN', ?_⟩
  rw [det_phiMatrix_adapted hc bN bN' Φ h, hq]
end GroundTheory.PAdicHodge.PhiModule
