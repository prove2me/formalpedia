-- Prove2me | Definitions.hex_f0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodTypeFormReadingRightTranslateLiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodTypeFormReadingRightTranslateLiftStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T23:10:36.745481+00:00
-- url     : https://prove2.me/theorems/f08d14b0-2df7-5bd3-af3a-0e66297d4f95
-- title:
--   Good Type Form Reading Right Translate Lift Statement
-- statement:
--   Definitions and structural lemmas for Good Type Form Reading Right Translate Lift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodTypeFormReadingRightTranslateLiftStatement.lean

import Mathlib
import Definitions.hex_a2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodTypeFormReadingRightTranslateLift
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


