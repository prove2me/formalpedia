-- Prove2me | Definitions.hex_4a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedExponentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedExponentStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:55:58.802222+00:00
-- url     : https://prove2.me/theorems/4a4a5bed-78cf-57de-9141-768fd25b9de8
-- title:
--   Hecke Character Unramified Exponent Statement
-- statement:
--   Definitions and structural lemmas for Hecke Character Unramified Exponent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterUnramifiedExponentStatement.lean

import Mathlib
import Definitions.hex_1c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedExponent
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)


