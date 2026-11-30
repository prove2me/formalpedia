-- Prove2me | Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:38.789294+00:00
-- url     : https://prove2.me/theorems/ffd3a998-7502-4946-b234-c619c78bd453
-- title:
--   PConductor
-- statement:
--   Definitions and structural lemmas for PConductor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_a4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PFiniteIntegralClosure
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
namespace Conductor
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def invMon (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (δ : K → ℕ) : Ω := ∏ k, (y ⟨k, c k⟩ ^ δ k)⁻¹
end Conductor
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


