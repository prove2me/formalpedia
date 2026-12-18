-- Prove2me | Definitions.hex_a4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithBaseHermitianBundlesFifth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithBaseHermitianBundlesFifth
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T22:39:46.928185+00:00
-- url     : https://prove2.me/theorems/a4c5d889-098b-5c6f-90f9-691d131c9f0a
-- title:
--   Arith Base Hermitian Bundles Fifth
-- statement:
--   Definitions and structural lemmas for Arith Base Hermitian Bundles Fifth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithBaseHermitianBundlesFifth.lean

import Mathlib
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_c5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseAt
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_da.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramePartitionFormulaStatement
import Definitions.hex_6f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionValueCompatibleStatement
import Definitions.hex_28.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricSetupStatement
import Definitions.hex_1f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricBoundStatement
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
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BcReadCx
end GlobalTheory.BcReadCx
end


