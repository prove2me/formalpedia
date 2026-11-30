-- Prove2me | Definitions.hex_40.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFrameChange
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFrameChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:05.672101+00:00
-- url     : https://prove2.me/theorems/40f1ba83-92c7-5c82-bcaa-e19f5a8ecf0f
-- title:
--   PFrame Change
-- statement:
--   Definitions and structural lemmas for PFrame Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFrameChange.lean

import Mathlib
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_12.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFrameChange
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
namespace FrameChange
section Matrices
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
open Classical in

def scaleMat {D : ℕ} (e : Fin (D + 1) → J) (m : ℕ) : Matrix J J ℚ :=
  Matrix.diagonal fun i => if i ∈ Set.range e then 1 else (m : ℚ)
end Matrices
end FrameChange
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


