-- Prove2me | Definitions.hex_18.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPlaneTowerIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPlaneTowerIdentity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T05:20:07.075755+00:00
-- url     : https://prove2.me/theorems/18b1b185-dd57-5198-9b75-40c745a00815
-- title:
--   Matched Plane Tower Identity
-- statement:
--   Definitions and structural lemmas for Matched Plane Tower Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPlaneTowerIdentity.lean

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_01.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroupStatement
import Definitions.hex_54.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducibleStatement
import Definitions.hex_5a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTowerAdaptedPlanesFirstStatement
import Definitions.hex_92.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTowerAdaptedPlanesSecond
import Definitions.hex_0c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTowerAdaptedPlanesThirdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.LiftConst
open GlobalTheory.ThK.SplitInv
noncomputable section
namespace GlobalTheory.ThK.SplitInv
end GlobalTheory.ThK.SplitInv
end


