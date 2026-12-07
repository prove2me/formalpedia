-- Prove2me | Definitions.hex_54.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDiagonalVanishingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDiagonalVanishingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:13:34.759519+00:00
-- url     : https://prove2.me/theorems/54cf0440-82d8-5ed6-ae86-c7797fba8fd0
-- title:
--   Darboux Coordinates Diagonal Vanishing Statement
-- statement:
--   Definitions and structural lemmas for Darboux Coordinates Diagonal Vanishing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesDiagonalVanishingStatement.lean

import Mathlib
import Definitions.hex_5f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDiagonalVanishing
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


