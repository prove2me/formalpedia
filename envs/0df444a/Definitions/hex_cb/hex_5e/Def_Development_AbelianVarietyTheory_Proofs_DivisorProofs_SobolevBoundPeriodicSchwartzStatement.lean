-- Prove2me | Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundPeriodicSchwartzStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundPeriodicSchwartzStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:27:32.007853+00:00
-- url     : https://prove2.me/theorems/cb5e9eb6-65f9-59e1-a316-6fa7cbdaad92
-- title:
--   Sobolev Bound Periodic Schwartz Statement
-- statement:
--   Definitions and structural lemmas for Sobolev Bound Periodic Schwartz Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevBoundPeriodicSchwartzStatement.lean

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundPeriodicSchwartz
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay


