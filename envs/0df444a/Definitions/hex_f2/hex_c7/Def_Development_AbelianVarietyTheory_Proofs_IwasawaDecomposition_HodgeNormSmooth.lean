-- Prove2me | Definitions.hex_f2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:15:29.269562+00:00
-- url     : https://prove2.me/theorems/f2c789f7-519d-5897-a672-0cc592d061ec
-- title:
--   Hodge Norm Smooth
-- statement:
--   Definitions and structural lemmas for Hodge Norm Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeNormSmooth.lean

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPullbackToFrameDomainStatement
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
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
namespace GlobalTheory.ShFam
end GlobalTheory.ShFam


