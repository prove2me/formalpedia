-- Prove2me | Definitions.hex_03.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselLevelUnfoldingCharacterAndFlatMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselLevelUnfoldingCharacterAndFlatMapStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T01:01:41.250284+00:00
-- url     : https://prove2.me/theorems/03ab4725-f043-53dc-9f26-fbf29906078c
-- title:
--   Bessel Level Unfolding Character And Flat Map Statement
-- statement:
--   Definitions and structural lemmas for Bessel Level Unfolding Character And Flat Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselLevelUnfoldingCharacterAndFlatMapStatement.lean

import Mathlib
import Definitions.hex_53.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselLevelUnfoldingCharacterAndFlatMap
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc


