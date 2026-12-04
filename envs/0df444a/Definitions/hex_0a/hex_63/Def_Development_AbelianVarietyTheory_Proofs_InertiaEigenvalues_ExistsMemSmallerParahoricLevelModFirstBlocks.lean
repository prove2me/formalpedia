-- Prove2me | Definitions.hex_0a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSmallerParahoricLevelModFirstBlocks
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSmallerParahoricLevelModFirstBlocks
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:28:35.259579+00:00
-- url     : https://prove2.me/theorems/0a6342e3-aee3-5120-ac77-8abfbd327bd1
-- title:
--   Exists Mem Smaller Parahoric Level Mod First Blocks
-- statement:
--   Definitions and structural lemmas for Exists Mem Smaller Parahoric Level Mod First Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemSmallerParahoricLevelModFirstBlocks.lean

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SmallerParahoric
open GlobalTheory.LevelProduct
end GlobalTheory.SmallerParahoric
end


