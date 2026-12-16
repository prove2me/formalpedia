-- Prove2me | Definitions.hex_86.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingDiagRelAmple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingDiagRelAmple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:24:35.603668+00:00
-- url     : https://prove2.me/theorems/86d53e30-53b3-5872-bf99-34fe63784816
-- title:
--   Factor Pairing Diag Rel Ample
-- statement:
--   Definitions and structural lemmas for Factor Pairing Diag Rel Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPairingDiagRelAmple.lean

import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommGroupSixTermRelationToZpowForm
import Definitions.hex_ec.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPolAVHypSRetract
import Definitions.hex_6d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfGenericPrincipal
import Definitions.hex_b0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingAdd
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.FactorAmple
open GlobalTheory.CechPic
end GlobalTheory.Mum.FactorAmple
namespace GlobalTheory.Mum
open GlobalTheory.CechPic GlobalTheory.Mum.FactorAmple
end GlobalTheory.Mum


