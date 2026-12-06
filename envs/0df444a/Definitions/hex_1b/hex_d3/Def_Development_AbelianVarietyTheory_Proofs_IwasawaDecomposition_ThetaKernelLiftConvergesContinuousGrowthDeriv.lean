-- Prove2me | Definitions.hex_1b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLiftConvergesContinuousGrowthDeriv
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLiftConvergesContinuousGrowthDeriv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:00:07.648629+00:00
-- url     : https://prove2.me/theorems/1bd37ef1-0f0f-5ff1-865d-053b06926eb0
-- title:
--   Theta Kernel Lift Converges Continuous Growth Deriv
-- statement:
--   Definitions and structural lemmas for Theta Kernel Lift Converges Continuous Growth Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaKernelLiftConvergesContinuousGrowthDeriv.lean

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_d5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuotVolumeNeZeroNeTop
import Definitions.hex_10.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightLocallyBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Lift
end GlobalTheory.Mem.Lift
end


