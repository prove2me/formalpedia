-- Prove2me | Definitions.hex_c1.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingMetric
-- name    : Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingMetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:16:41.58109+00:00
-- url     : https://prove2.me/theorems/c14f4f98-d8af-5d77-a049-79818dcc120e
-- title:
--   Level Unfolding Metric
-- statement:
--   Definitions and structural lemmas for Level Unfolding Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LevelUnfoldingMetric.lean

import Mathlib
import Definitions.hex_cb.hex_91.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagTorusGenericPoint
import Definitions.hex_02.hex_58.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCarriesEigenframe
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo


