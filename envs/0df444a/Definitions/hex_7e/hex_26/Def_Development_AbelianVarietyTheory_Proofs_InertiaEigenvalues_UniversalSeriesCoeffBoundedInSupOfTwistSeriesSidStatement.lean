-- Prove2me | Definitions.hex_7e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalSeriesCoeffBoundedInSupOfTwistSeriesSidStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalSeriesCoeffBoundedInSupOfTwistSeriesSidStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:05:25.89453+00:00
-- url     : https://prove2.me/theorems/7e262e16-290c-549d-84b2-2c217aec7c37
-- title:
--   Universal Series Coeff Bounded In Sup Of Twist Series Sid Statement
-- statement:
--   Definitions and structural lemmas for Universal Series Coeff Bounded In Sup Of Twist Series Sid Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UniversalSeriesCoeffBoundedInSupOfTwistSeriesSidStatement.lean

import Mathlib
import Definitions.hex_77.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalSeriesCoeffBoundedInSupOfTwistSeriesSid
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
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


