-- Prove2me | Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:10.039831+00:00
-- url     : https://prove2.me/theorems/e4fcc146-82bf-5cb6-a406-62ffb4e3cc73
-- title:
--   Exists Psi Loc Ne One
-- statement:
--   Definitions and structural lemmas for Exists Psi Loc Ne One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPsiLocNeOne.lean

import Mathlib
import Definitions.hex_b8.hex_d9.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_RapidDecayFamilies_WhittakerVanishingImpliesZero
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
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
namespace GlobalTheory.StdCharConductor
variable (E : Type) [Field E] [NumberField E]
def psi : AddChar (Ad E) ℂ := Circle.coeHom.compAddChar (GroundTheory.Global.adelicChar E)
variable {E}
end GlobalTheory.StdCharConductor
end


