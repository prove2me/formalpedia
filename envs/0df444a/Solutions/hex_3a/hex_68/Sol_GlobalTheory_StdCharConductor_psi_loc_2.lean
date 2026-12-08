-- Prove2me | solution 2 for GlobalTheory.StdCharConductor.psi_loc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:57:19.176037+00:00
-- url     : https://prove2.me/submissions/379961a3-ad8f-4a81-864a-944fe441dbf4

import Mathlib
import Definitions.hex_b8.hex_d9.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_RapidDecayFamilies_WhittakerVanishingImpliesZero
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep Formalism.UG
open GlobalTheory GlobalTheory.StdCharConductor
variable (E : Type) [Field E] [NumberField E]
variable {E}
theorem solution (w : HeightOneSpectrum (𝓞 E)) (y : w.adicCompletion E) :
    psi E (sFin E (sLoc E w y)) = (GroundTheory.Global.localAdelicChar E w y : ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
