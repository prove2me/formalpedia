-- Prove2me | Definitions.hex_e2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartzStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartzStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:20:22.116+00:00
-- url     : https://prove2.me/theorems/e20b61ac-4ad4-5362-9847-d5add7cd8993
-- title:
--   Weil Eigen Bijective Schwartz Statement
-- statement:
--   Definitions and structural lemmas for Weil Eigen Bijective Schwartz Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenBijectiveSchwartzStatement.lean

import Mathlib
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartz
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


