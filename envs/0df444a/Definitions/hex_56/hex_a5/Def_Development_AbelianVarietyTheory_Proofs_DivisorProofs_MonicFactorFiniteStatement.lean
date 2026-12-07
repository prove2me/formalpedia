-- Prove2me | Definitions.hex_56.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:51.203818+00:00
-- url     : https://prove2.me/theorems/56a5ce6b-ab5b-5a42-9ee1-cc4c48b47fc2
-- title:
--   Monic Factor Finite Statement
-- statement:
--   Definitions and structural lemmas for Monic Factor Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicFactorFiniteStatement.lean

import Mathlib
import Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFinite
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


