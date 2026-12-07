-- Prove2me | Definitions.hex_f5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockReadingTranslatedFormMemComplexFormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockReadingTranslatedFormMemComplexFormsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:35:15.825632+00:00
-- url     : https://prove2.me/theorems/f562c232-cd81-5a8b-af07-c6a2bf874975
-- title:
--   Fock Reading Translated Form Mem Complex Forms Statement
-- statement:
--   Definitions and structural lemmas for Fock Reading Translated Form Mem Complex Forms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FockReadingTranslatedFormMemComplexFormsStatement.lean

import Mathlib
import Definitions.hex_13.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockReadingTranslatedFormMemComplexForms
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThFEqIntegral
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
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
set_option maxHeartbeats 1600000


