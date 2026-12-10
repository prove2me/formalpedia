-- Prove2me | Definitions.hex_ed.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelSiegelSetLeTorusPowerHeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelSiegelSetLeTorusPowerHeightStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T05:05:41.974946+00:00
-- url     : https://prove2.me/theorems/ed9b1285-c931-5520-83a9-506272f0c159
-- title:
--   Theta Kernel Siegel Set Le Torus Power Height Statement
-- statement:
--   Definitions and structural lemmas for Theta Kernel Siegel Set Le Torus Power Height Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaKernelSiegelSetLeTorusPowerHeightStatement.lean

import Mathlib
import Definitions.hex_49.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelSiegelSetLeTorusPowerHeight
import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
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
open scoped TensorProduct ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm


