-- Prove2me | Definitions.hex_62.hex_e3.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissibleLevelMatch
-- name    : Development_AutomorphicArithmetic_DivisorFrames_AdmissibleLevelMatch
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:47:28.245517+00:00
-- url     : https://prove2.me/theorems/62e37312-e089-569a-9a6a-0cc827dfffdc
-- title:
--   Admissible Level Match
-- statement:
--   Definitions and structural lemmas for Admissible Level Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AdmissibleLevelMatch.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_15.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagCompactPoint
import Definitions.hex_20.hex_c4.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingFlag
import Definitions.hex_c1.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingMetric
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericFibreOpenProjective
import Definitions.hex_75.hex_74.Def_Development_AutomorphicArithmetic_DivisorFrames_PointsGenericFibreComponents
import Definitions.hex_23.hex_8a.Def_Development_AutomorphicArithmetic_DivisorFrames_EqGenericPointOfIntegralDim
import Definitions.hex_87.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.ConsGeo
set_option backward.isDefEq.respectTransparency false


