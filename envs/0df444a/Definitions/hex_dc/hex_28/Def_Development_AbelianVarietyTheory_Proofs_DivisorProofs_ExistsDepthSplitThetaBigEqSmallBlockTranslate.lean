-- Prove2me | Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDepthSplitThetaBigEqSmallBlockTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDepthSplitThetaBigEqSmallBlockTranslate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:28:32.780739+00:00
-- url     : https://prove2.me/theorems/dc28e1e8-5855-5d42-b972-3c15a0b2d8ff
-- title:
--   Exists Depth Split Theta Big Eq Small Block Translate
-- statement:
--   Definitions and structural lemmas for Exists Depth Split Theta Big Eq Small Block Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDepthSplitThetaBigEqSmallBlockTranslate.lean

import Mathlib
import Definitions.hex_2c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockV
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_94.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralTwoSidedMovedDatumEqSmallZetaStatement
import Definitions.hex_9f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroPrimitiveFrameDatumRenumberStatement
import Definitions.hex_3c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBlockScaledHasLatticeDepthStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA skewGram blkU conjU UB)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple UAt ratU mat Acts SInf)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory.PureMatch GlobalTheory.SquareFlipReach ValuativeRel
namespace GlobalTheory.PureMatch
end GlobalTheory.PureMatch


