-- Prove2me | solution 1 for GlobalTheory.StdCharConductor.psi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:30.571835+00:00
-- url     : https://prove2.me/submissions/e04463d8-c2ca-4792-95ef-50aa4dfa607e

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
namespace GlobalTheory.StdCharConductor
theorem _root_.solution (x : Ad E) : psi E x = (GroundTheory.Global.adelicChar E x : ℂ) := rfl
end GlobalTheory.StdCharConductor
