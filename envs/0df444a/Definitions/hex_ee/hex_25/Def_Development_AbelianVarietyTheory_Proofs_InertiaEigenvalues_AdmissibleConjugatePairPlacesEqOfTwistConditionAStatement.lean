-- Prove2me | Definitions.hex_ee.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleConjugatePairPlacesEqOfTwistConditionAStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleConjugatePairPlacesEqOfTwistConditionAStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:10:20.737344+00:00
-- url     : https://prove2.me/theorems/ee25eadc-f9dd-59b8-9d51-b7d2e080dbb5
-- title:
--   Admissible Conjugate Pair Places Eq Of Twist Condition AStatement
-- statement:
--   Definitions and structural lemmas for Admissible Conjugate Pair Places Eq Of Twist Condition AStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleConjugatePairPlacesEqOfTwistConditionAStatement.lean

import Mathlib
import Definitions.hex_fd.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleConjugatePairPlacesEqOfTwistConditionA
import Mathlib
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemThPsiOfMemSpan
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SurjConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


