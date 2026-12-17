-- Prove2me | Definitions.hex_16.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixGradedQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixGradedQuotient
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:57:03.913378+00:00
-- url     : https://prove2.me/theorems/168b1843-5b09-5626-b7c8-0d4ac975635d
-- title:
--   Flag Matrix Graded Quotient
-- statement:
--   Definitions and structural lemmas for Flag Matrix Graded Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixGradedQuotient.lean

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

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
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.FlagCls.MatGr
open Limits
end GlobalTheory.FlagCls.MatGr
end


