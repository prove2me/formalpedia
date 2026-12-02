-- Prove2me | Definitions.hex_9b.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoordinateSecondPoint
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoordinateSecondPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T15:47:22.14015+00:00
-- url     : https://prove2.me/theorems/9b0a6f4d-9c25-51d5-9435-7d1aa363c0ab
-- title:
--   Coordinate Second Point
-- statement:
--   Definitions and structural lemmas for Coordinate Second Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CoordinateSecondPoint.lean

import Mathlib
import Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MdifferentiableAtChart
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial Filter
noncomputable section
namespace P1
abbrev Afs : HermLine (GlobalTheory (Fin 2)) := HermLine.ofCone fs
def e2 : Fin 2 → J2 := fun i ↦ ⟨(), i⟩
end P1
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel


