-- Prove2me | Definitions.hex_af.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralBlockTranslateOfFlipDatum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralBlockTranslateOfFlipDatum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T17:39:49.127962+00:00
-- url     : https://prove2.me/theorems/afedd9f4-5297-5ca5-a119-7bc7b66b377f
-- title:
--   Zeta Integral Block Translate Of Flip Datum
-- statement:
--   Definitions and structural lemmas for Zeta Integral Block Translate Of Flip Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaIntegralBlockTranslateOfFlipDatum.lean

import Mathlib
import Definitions.hex_e4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlipAtEq
import Definitions.hex_2c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockV
import Definitions.hex_9d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDepthSplitThetaBigEqSmallBlockTranslateStatement
import Definitions.hex_f6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumPhiASplitPlaceTransportEqStatement
import Definitions.hex_06.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleSquareSplitPlaceCharacterEqLocalGridStatement
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_0f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMatLatSmulBlockLat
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


