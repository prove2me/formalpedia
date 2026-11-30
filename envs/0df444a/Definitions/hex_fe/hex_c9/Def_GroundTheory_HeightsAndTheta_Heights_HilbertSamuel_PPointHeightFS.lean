-- Prove2me | Definitions.hex_fe.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPointHeightFS
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPointHeightFS
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:04:31.119518+00:00
-- url     : https://prove2.me/theorems/fec96070-a325-5d3f-a33f-80aeb83e22a3
-- title:
--   PPoint Height FS
-- statement:
--   Definitions and structural lemmas for PPoint Height FS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPointHeightFS.lean

import Mathlib
import Definitions.hex_76.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPointHeightFS
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
namespace PointHeightFSAux
abbrev fsOne : HermLine (GlobalTheory (Fin 1)) := HermLine.ofCone (fsMetric (Ix (Fin 1)))
abbrev x0 : MRing (GlobalTheory (Fin 1)) := X ⟨(), 0⟩
end PointHeightFSAux
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


