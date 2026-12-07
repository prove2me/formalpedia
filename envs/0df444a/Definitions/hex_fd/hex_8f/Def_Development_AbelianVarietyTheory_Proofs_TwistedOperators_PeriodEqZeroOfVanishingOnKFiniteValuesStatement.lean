-- Prove2me | Definitions.hex_fd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodEqZeroOfVanishingOnKFiniteValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodEqZeroOfVanishingOnKFiniteValuesStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:27:00.646154+00:00
-- url     : https://prove2.me/theorems/fd8f8a49-3dcb-51b1-844c-f8f29871ecf1
-- title:
--   Period Eq Zero Of Vanishing On KFinite Values Statement
-- statement:
--   Definitions and structural lemmas for Period Eq Zero Of Vanishing On KFinite Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodEqZeroOfVanishingOnKFiniteValuesStatement.lean

import Mathlib
import Definitions.hex_59.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodEqZeroOfVanishingOnKFiniteValues
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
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
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


