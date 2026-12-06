-- Prove2me | Definitions.hex_a5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKernelApprox
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKernelApprox
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:05:51.849748+00:00
-- url     : https://prove2.me/theorems/a5454eeb-9151-5933-9038-10f4863c4790
-- title:
--   Exists Kernel Approx
-- statement:
--   Definitions and structural lemmas for Exists Kernel Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsKernelApprox.lean

import Mathlib
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelIteratedIntegralsSwap
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
namespace GlobalTheory.KernelApprox
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
end GlobalTheory.KernelApprox
end


