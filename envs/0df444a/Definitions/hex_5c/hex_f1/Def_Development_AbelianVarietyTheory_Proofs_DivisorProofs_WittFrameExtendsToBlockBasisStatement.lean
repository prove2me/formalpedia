-- Prove2me | Definitions.hex_5c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameExtendsToBlockBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameExtendsToBlockBasisStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:05:24.451219+00:00
-- url     : https://prove2.me/theorems/5cf1c997-4e89-501a-b838-18176d577900
-- title:
--   Witt Frame Extends To Block Basis Statement
-- statement:
--   Definitions and structural lemmas for Witt Frame Extends To Block Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameExtendsToBlockBasisStatement.lean

import Mathlib
import Definitions.hex_36.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameExtendsToBlockBasis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical


