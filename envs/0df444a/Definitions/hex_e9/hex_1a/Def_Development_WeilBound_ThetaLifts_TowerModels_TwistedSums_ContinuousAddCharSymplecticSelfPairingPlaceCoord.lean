-- Prove2me | Definitions.hex_e9.hex_1a.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ContinuousAddCharSymplecticSelfPairingPlaceCoord
-- name    : Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ContinuousAddCharSymplecticSelfPairingPlaceCoord
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:13:55.093483+00:00
-- url     : https://prove2.me/theorems/e91aa8db-74c0-521b-9dfd-0399d60c62eb
-- title:
--   Continuous Add Char Symplectic Self Pairing Place Coord
-- statement:
--   Definitions and structural lemmas for Continuous Add Char Symplectic Self Pairing Place Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/ContinuousAddCharSymplecticSelfPairingPlaceCoord.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
namespace Tw.ContSymp
open _root_.GlobalTheory
end Tw.ContSymp


