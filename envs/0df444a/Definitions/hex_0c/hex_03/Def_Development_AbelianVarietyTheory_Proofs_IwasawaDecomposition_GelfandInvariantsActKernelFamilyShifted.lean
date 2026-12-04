-- Prove2me | Definitions.hex_0c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandInvariantsActKernelFamilyShifted
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandInvariantsActKernelFamilyShifted
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:55:17.218647+00:00
-- url     : https://prove2.me/theorems/0c0352fe-4865-5a9b-beed-7771a0356fda
-- title:
--   Gelfand Invariants Act Kernel Family Shifted
-- statement:
--   Definitions and structural lemmas for Gelfand Invariants Act Kernel Family Shifted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandInvariantsActKernelFamilyShifted.lean

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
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
namespace GlobalTheory.Mem.Lift.OneSide
section Abstract
variable {n : ℕ} {Y S M : Type} [AddCommGroup S] [Module ℂ S] [AddCommGroup M] [Module ℂ M]
end Abstract
end GlobalTheory.Mem.Lift.OneSide
end


