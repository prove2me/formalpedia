-- Prove2me | Definitions.hex_36.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullRankThetaSeriesFormsOfRationalScalarsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullRankThetaSeriesFormsOfRationalScalarsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:14:00.648353+00:00
-- url     : https://prove2.me/theorems/36ce125d-4884-5681-a09f-c54313119a06
-- title:
--   Full Rank Theta Series Forms Of Rational Scalars Statement
-- statement:
--   Definitions and structural lemmas for Full Rank Theta Series Forms Of Rational Scalars Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FullRankThetaSeriesFormsOfRationalScalarsStatement.lean

import Mathlib
import Definitions.hex_53.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullRankThetaSeriesFormsOfRationalScalars
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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


