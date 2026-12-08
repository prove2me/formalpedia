-- Prove2me | Definitions.hex_f9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftPairPositiveDefiniteWittIndexZeroCartanStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftPairPositiveDefiniteWittIndexZeroCartanStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T01:27:14.399031+00:00
-- url     : https://prove2.me/theorems/f9ecdee1-6576-5259-8e88-dda836beccea
-- title:
--   Lift Pair Positive Definite Witt Index Zero Cartan Statement
-- statement:
--   Definitions and structural lemmas for Lift Pair Positive Definite Witt Index Zero Cartan Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftPairPositiveDefiniteWittIndexZeroCartanStatement.lean

import Mathlib
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftPairPositiveDefiniteWittIndexZeroCartan
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.LiftRows GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar


