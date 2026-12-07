-- Prove2me | Definitions.hex_cf.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstRowTowerMultiplicitySpacesOfArrowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstRowTowerMultiplicitySpacesOfArrowStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:19:11.628663+00:00
-- url     : https://prove2.me/theorems/cf5c855b-8003-5756-9ae4-b4ddf05b86b5
-- title:
--   First Row Tower Multiplicity Spaces Of Arrow Statement
-- statement:
--   Definitions and structural lemmas for First Row Tower Multiplicity Spaces Of Arrow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstRowTowerMultiplicitySpacesOfArrowStatement.lean

import Mathlib
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstRowTowerMultiplicitySpacesOfArrow
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar


