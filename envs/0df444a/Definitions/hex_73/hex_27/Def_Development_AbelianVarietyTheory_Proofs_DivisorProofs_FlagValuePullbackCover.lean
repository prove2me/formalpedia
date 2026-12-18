-- Prove2me | Definitions.hex_73.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagValuePullbackCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagValuePullbackCover
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T06:44:38.538995+00:00
-- url     : https://prove2.me/theorems/73276a43-6441-515e-93eb-3b8c1b645b72
-- title:
--   Flag Value Pullback Cover
-- statement:
--   Definitions and structural lemmas for Flag Value Pullback Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagValuePullbackCover.lean

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Definitions.hex_8b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingEverywhereOfRegularAlteration
import Definitions.hex_1b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimension
import Definitions.hex_49.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackCoverGenericPoint
import Definitions.hex_11.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricGrLBPullFlag
import Definitions.hex_ea.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackPieceIsoFactor
import Definitions.hex_74.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleUniqueUpToIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.MixDens GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open scoped Classical
namespace GlobalTheory.FlagCoverVal
end GlobalTheory.FlagCoverVal
end


