-- Prove2me | Definitions.hex_6b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilRepOrientedPairRationalSchrodingerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilRepOrientedPairRationalSchrodingerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:41:32.344367+00:00
-- url     : https://prove2.me/theorems/6bb6dce6-1949-5244-b090-448ca089b750
-- title:
--   Exists Weil Rep Oriented Pair Rational Schrodinger Statement
-- statement:
--   Definitions and structural lemmas for Exists Weil Rep Oriented Pair Rational Schrodinger Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsWeilRepOrientedPairRationalSchrodingerStatement.lean

import Mathlib
import Definitions.hex_eb.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilRepOrientedPairRationalSchrodinger
import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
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
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree


