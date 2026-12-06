-- Prove2me | Definitions.hex_bd.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRightStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:04.982608+00:00
-- url     : https://prove2.me/theorems/bd95c23d-77eb-5683-afa9-f55e7b13d6ba
-- title:
--   Tame Part Right Statement
-- statement:
--   Definitions and structural lemmas for Tame Part Right Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TamePartRightStatement.lean

import Mathlib
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DoublingEv


