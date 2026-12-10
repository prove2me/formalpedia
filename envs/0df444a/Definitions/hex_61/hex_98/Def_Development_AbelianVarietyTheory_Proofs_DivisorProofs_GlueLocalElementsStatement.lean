-- Prove2me | Definitions.hex_61.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueLocalElementsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueLocalElementsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T16:12:27.901623+00:00
-- url     : https://prove2.me/theorems/61987d9b-5a46-5929-ba48-4f341eb913d9
-- title:
--   Glue Local Elements Statement
-- statement:
--   Definitions and structural lemmas for Glue Local Elements Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueLocalElementsStatement.lean

import Mathlib
import Definitions.hex_38.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueLocalElements
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox


