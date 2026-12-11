-- Prove2me | Definitions.hex_1e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoTorsionRigidTranslateSameMumfordBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoTorsionRigidTranslateSameMumfordBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:52:19.512603+00:00
-- url     : https://prove2.me/theorems/1e047fc9-a579-5879-bf85-eafaea48c49d
-- title:
--   Exists Two Torsion Rigid Translate Same Mumford Bundle
-- statement:
--   Definitions and structural lemmas for Exists Two Torsion Rigid Translate Same Mumford Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwoTorsionRigidTranslateSameMumfordBundle.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Definitions.hex_fc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullEqZeroOfChart
import Definitions.hex_58.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RigidifiedSymDescendToSubring
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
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
noncomputable section
namespace GlobalTheory.SymPrincipalTranslate
open GlobalTheory.CechPic
end GlobalTheory.SymPrincipalTranslate


