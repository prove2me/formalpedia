-- Prove2me | Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLiftConvergesContinuousGrowthDerivStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLiftConvergesContinuousGrowthDerivStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:59:59.364422+00:00
-- url     : https://prove2.me/theorems/bf9cb91c-bc08-53b5-8ba2-0ac57d17e423
-- title:
--   Theta Kernel Lift Converges Continuous Growth Deriv Statement
-- statement:
--   Definitions and structural lemmas for Theta Kernel Lift Converges Continuous Growth Deriv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaKernelLiftConvergesContinuousGrowthDerivStatement.lean

import Mathlib
import Definitions.hex_1b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLiftConvergesContinuousGrowthDeriv
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar


