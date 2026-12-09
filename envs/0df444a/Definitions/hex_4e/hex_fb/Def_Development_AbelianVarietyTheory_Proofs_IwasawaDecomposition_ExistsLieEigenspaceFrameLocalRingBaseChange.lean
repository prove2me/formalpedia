-- Prove2me | Definitions.hex_4e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEigenspaceFrameLocalRingBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEigenspaceFrameLocalRingBaseChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T00:10:06.936137+00:00
-- url     : https://prove2.me/theorems/4efb1418-f70a-550b-a0ca-250aaa8a78e4
-- title:
--   Exists Lie Eigenspace Frame Local Ring Base Change
-- statement:
--   Definitions and structural lemmas for Exists Lie Eigenspace Frame Local Ring Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLieEigenspaceFrameLocalRingBaseChange.lean

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameStableOfIsLocalRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcCM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.CuspFrom
open scoped LaurentSeries


