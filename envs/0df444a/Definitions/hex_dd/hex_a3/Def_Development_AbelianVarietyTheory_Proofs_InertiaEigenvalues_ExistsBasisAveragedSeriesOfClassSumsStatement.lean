-- Prove2me | Definitions.hex_dd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAveragedSeriesOfClassSumsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAveragedSeriesOfClassSumsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T23:09:29.084602+00:00
-- url     : https://prove2.me/theorems/dda38422-9532-5048-bd92-72de951d6ad5
-- title:
--   Exists Basis Averaged Series Of Class Sums Statement
-- statement:
--   Definitions and structural lemmas for Exists Basis Averaged Series Of Class Sums Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBasisAveragedSeriesOfClassSumsStatement.lean

import Mathlib
import Definitions.hex_ec.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAveragedSeriesOfClassSums
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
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


