-- Prove2me | Definitions.hex_9f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCompletionOfQuasiFiniteGaloisRigid
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCompletionOfQuasiFiniteGaloisRigid
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:27:53.037623+00:00
-- url     : https://prove2.me/theorems/9fa244c7-8ed0-58f7-a55b-1754b13453a5
-- title:
--   Is Etale Completion Of Quasi Finite Galois Rigid
-- statement:
--   Definitions and structural lemmas for Is Etale Completion Of Quasi Finite Galois Rigid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtaleCompletionOfQuasiFiniteGaloisRigid.lean

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Definitions.hex_e4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCompletionResidueEquivStatement
import Definitions.hex_c0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomFiniteOfQuasiFiniteCompleteLocalStatement
import Definitions.hex_1c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimLeOfIsEtaleCompletionStatement
import Definitions.hex_2e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimLeStatement
import Definitions.hex_7b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteNormalGaloisCoverOfFiniteStatement
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivSubMemMaximalIdealOfPurelyInsepResidueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.QFEtale
end GlobalTheory.QFEtale


