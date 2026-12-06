-- Prove2me | Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineIsLineOfPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineIsLineOfPlaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:35:19.79162+00:00
-- url     : https://prove2.me/theorems/31b1afdf-6ff1-56fc-85d9-2fdd18231120
-- title:
--   Real Line Is Line Of Place Statement
-- statement:
--   Definitions and structural lemmas for Real Line Is Line Of Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineIsLineOfPlaceStatement.lean

import Mathlib
import Definitions.hex_12.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineIsLineOfPlace
import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC


