-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalChar.sInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:26.187593+00:00
-- url     : https://prove2.me/submissions/25744eaa-5751-498e-b075-233f5b4e24b6

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_97.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionInvariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalChar
namespace GlobalTheory.CompanionTheory.LocalChar
theorem _root_.solution : Ad3.LFS.SInv := by
  intro F _ _ _ _ _ _ ν hν
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact continuous_inv.comp hν.1
  · intro x
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hν.2 x, inv_one]
  · intro hu x hx
    have h : ν x = 1 := hu hx
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, h, inv_one]
end GlobalTheory.CompanionTheory.LocalChar
