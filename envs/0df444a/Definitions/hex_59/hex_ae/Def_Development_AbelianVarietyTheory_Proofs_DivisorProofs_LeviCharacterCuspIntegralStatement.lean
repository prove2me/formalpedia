-- Prove2me | Definitions.hex_59.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:36:16.121087+00:00
-- url     : https://prove2.me/theorems/59ae4cf0-0ce4-5811-9ba8-68a4cfe83c1d
-- title:
--   Levi Character Cusp Integral Statement
-- statement:
--   Definitions and structural lemmas for Levi Character Cusp Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCharacterCuspIntegralStatement.lean

import Mathlib
import Definitions.hex_9d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegral
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_38.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBis
import Definitions.hex_ed.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExists
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB


