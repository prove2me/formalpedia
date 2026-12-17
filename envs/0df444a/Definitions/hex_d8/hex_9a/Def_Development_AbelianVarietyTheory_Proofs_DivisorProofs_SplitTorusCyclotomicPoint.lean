-- Prove2me | Definitions.hex_d8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusCyclotomicPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusCyclotomicPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:03:45.95018+00:00
-- url     : https://prove2.me/theorems/d89a6c6d-5fc2-5700-9997-19d7d53eb6c8
-- title:
--   Split Torus Cyclotomic Point
-- statement:
--   Definitions and structural lemmas for Split Torus Cyclotomic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusCyclotomicPoint.lean

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplit
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTangentPresentationPrime
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniqueIntegralLiftNormPInverse
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
attribute [local instance] Over.cartesianMonoidalCategory
open MonObj
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArLieBase.PresAll
end GlobalTheory.ArLieBase.PresAll
namespace GlobalTheory.ArLieBase.PresAll
end GlobalTheory.ArLieBase.PresAll
namespace GlobalTheory.ArLieBase
end GlobalTheory.ArLieBase


