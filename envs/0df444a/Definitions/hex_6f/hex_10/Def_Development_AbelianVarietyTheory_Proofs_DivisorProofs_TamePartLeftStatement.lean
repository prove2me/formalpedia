-- Prove2me | Definitions.hex_6f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartLeftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartLeftStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:38:28.52633+00:00
-- url     : https://prove2.me/theorems/6f103644-6f3a-583e-836a-1cec238cc06c
-- title:
--   Tame Part Left Statement
-- statement:
--   Definitions and structural lemmas for Tame Part Left Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TamePartLeftStatement.lean

import Mathlib
import Definitions.hex_f4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartLeft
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


