-- Prove2me | Definitions.hex_9d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixOfAdaptedCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixOfAdaptedCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:06:49.557771+00:00
-- url     : https://prove2.me/theorems/9d2bff6d-7d02-5508-beb3-f25308a9d99b
-- title:
--   Flag Matrix Of Adapted Coordinates
-- statement:
--   Definitions and structural lemmas for Flag Matrix Of Adapted Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixOfAdaptedCoordinates.lean

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagCls.AdaptMat
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
end GlobalTheory.FlagCls.AdaptMat
end


