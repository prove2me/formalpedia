-- Prove2me | Definitions.hex_b4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPtTrCoPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPtTrCoPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:23:48.77149+00:00
-- url     : https://prove2.me/theorems/b4fb3ecc-990c-5ebb-9cf3-5a53bf19e4e0
-- title:
--   Eval Pt Tr Co Pullback
-- statement:
--   Definitions and structural lemmas for Eval Pt Tr Co Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalPtTrCoPullback.lean

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_ee.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepOfIsEigBasis
import Definitions.hex_0f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFramesPullbackGeneric
import Definitions.hex_16.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixGradedQuotient
import Definitions.hex_fd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEigenpartsFrameFamilyOverVariety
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
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PairCov
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.TangentOrigin GlobalTheory.FlagSec GlobalTheory.FlagCls
end GlobalTheory.PairCov
end


