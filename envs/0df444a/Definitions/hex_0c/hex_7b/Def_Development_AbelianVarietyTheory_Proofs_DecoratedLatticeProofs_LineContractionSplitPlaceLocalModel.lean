-- Prove2me | Definitions.hex_0c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineContractionSplitPlaceLocalModel
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineContractionSplitPlaceLocalModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T01:43:25.542485+00:00
-- url     : https://prove2.me/theorems/0c7b5708-affc-5d74-b34b-a110070641c6
-- title:
--   Line Contraction Split Place Local Model
-- statement:
--   Definitions and structural lemmas for Line Contraction Split Place Local Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LineContractionSplitPlaceLocalModel.lean

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_7d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousKappa
import Definitions.hex_06.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontriviaStatement
import Definitions.hex_27.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineContractionHeisenbergInvariantStatement
import Definitions.hex_14.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineRowTranslationHeisenbergSplitPlaceStatement
import Definitions.hex_2f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLineColumnTranslationHeisenbergStatement
import Definitions.hex_ec.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineContractionThetaFunctionIsLocalModelStatement
import Definitions.hex_55.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionIsLocalModelSecondVariableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ContrLocProof
open GlobalTheory.ContractionLocal
end GlobalTheory.ContrLocProof
end


