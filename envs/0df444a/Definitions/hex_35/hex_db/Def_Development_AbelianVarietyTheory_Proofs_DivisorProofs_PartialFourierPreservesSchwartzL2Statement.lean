-- Prove2me | Definitions.hex_35.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierPreservesSchwartzL2Statement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierPreservesSchwartzL2Statement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:15:25.987198+00:00
-- url     : https://prove2.me/theorems/35db6d56-738a-5cb1-a801-3ca6ac8b957a
-- title:
--   Partial Fourier Preserves Schwartz L2 Statement
-- statement:
--   Definitions and structural lemmas for Partial Fourier Preserves Schwartz L2 Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFourierPreservesSchwartzL2Statement.lean

import Mathlib
import Definitions.hex_d5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierPreservesSchwartzL2
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval


