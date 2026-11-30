-- Prove2me | solution 1 for Formalism.MainNotions.AuxiliaryNormPrimes.family_mass_third_of_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:33.12921+00:00
-- url     : https://prove2.me/submissions/530c0686-fadc-410e-ad31-e2a66fbebc12

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Theorems.hex_5f.hex_ee.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_mass_third_of_source
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
variable (Cg cb Cu cT CT C0 A : ℝ)
namespace Formalism.MainNotions
namespace AuxiliaryNormPrimes
theorem _root_.solution (h : VanishingOnXAndXPlusMass.Conclusion1Family Fm Cg cb Cu cT CT C0 A) : AuxiliaryNormPrimes.FamilyRankTwoMassBound Fm Cg cb Cu cT CT C0 A := by
  obtain ⟨C, c, hC⟩ := h
  exact ⟨C, Formalism.MainNotions.S.OwnEv.mono (fun C' Cl x i H u u' => AuxiliaryNormPrimes.mass_third_of_source _ _ u u' _ _ _ _ _ _ _ _ _ C c (H u u')) hC⟩
end AuxiliaryNormPrimes
end Formalism.MainNotions
