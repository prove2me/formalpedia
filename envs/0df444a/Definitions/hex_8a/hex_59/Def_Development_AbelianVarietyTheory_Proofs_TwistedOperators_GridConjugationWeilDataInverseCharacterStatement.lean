-- Prove2me | Definitions.hex_8a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridConjugationWeilDataInverseCharacterStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridConjugationWeilDataInverseCharacterStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T01:27:33.377207+00:00
-- url     : https://prove2.me/theorems/8a593594-931b-55cb-8b78-16ff2a82dab2
-- title:
--   Grid Conjugation Weil Data Inverse Character Statement
-- statement:
--   Definitions and structural lemmas for Grid Conjugation Weil Data Inverse Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridConjugationWeilDataInverseCharacterStatement.lean

import Mathlib
import Definitions.hex_04.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridConjugationWeilDataInverseCharacter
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


