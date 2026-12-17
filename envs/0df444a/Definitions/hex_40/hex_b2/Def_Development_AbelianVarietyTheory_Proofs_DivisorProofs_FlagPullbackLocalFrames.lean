-- Prove2me | Definitions.hex_40.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackLocalFrames
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackLocalFrames
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:21:32.728326+00:00
-- url     : https://prove2.me/theorems/40b2c964-c619-5e7d-8bd6-2962331e7d67
-- title:
--   Flag Pullback Local Frames
-- statement:
--   Definitions and structural lemmas for Flag Pullback Local Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPullbackLocalFrames.lean

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
noncomputable section
namespace GlobalTheory.FlagQ
open GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagZ GlobalTheory.Cartier
end GlobalTheory.FlagQ


