-- Prove2me | Definitions.hex_19.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactMeetsBesselTopRationalOrbitsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactMeetsBesselTopRationalOrbitsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T17:53:48.613035+00:00
-- url     : https://prove2.me/theorems/19ff1b94-b29e-52e3-bebe-c9f0c293cd30
-- title:
--   Exists Compact Meets Bessel Top Rational Orbits Statement
-- statement:
--   Definitions and structural lemmas for Exists Compact Meets Bessel Top Rational Orbits Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompactMeetsBesselTopRationalOrbitsStatement.lean

import Mathlib
import Definitions.hex_6a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactMeetsBesselTopRationalOrbits
import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
import Definitions.hex_df.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslateSobolevSepContinuous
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Mi.SepPer (contLeft)


