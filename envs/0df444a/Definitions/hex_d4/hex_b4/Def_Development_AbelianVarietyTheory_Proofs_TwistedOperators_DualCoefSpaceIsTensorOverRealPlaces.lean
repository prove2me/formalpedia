-- Prove2me | Definitions.hex_d4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DualCoefSpaceIsTensorOverRealPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DualCoefSpaceIsTensorOverRealPlaces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:44:31.089673+00:00
-- url     : https://prove2.me/theorems/d4b43f8c-295c-58b2-a9f9-6f60e659d3af
-- title:
--   Dual Coef Space Is Tensor Over Real Places
-- statement:
--   Definitions and structural lemmas for Dual Coef Space Is Tensor Over Real Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DualCoefSpaceIsTensorOverRealPlaces.lean

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlacePointCommuteOfNePlace
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_3f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamiliesStatement
import Definitions.hex_47.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DualIrreducibleCoefficientSpaceRealPlacesStatement
import Definitions.hex_c4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientMatrixCoefficientContinuousOnUnitaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CoefTensorProof
end GlobalTheory.CoefTensorProof


