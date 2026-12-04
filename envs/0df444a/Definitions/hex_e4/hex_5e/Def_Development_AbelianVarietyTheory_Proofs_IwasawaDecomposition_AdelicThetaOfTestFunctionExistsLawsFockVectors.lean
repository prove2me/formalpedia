-- Prove2me | Definitions.hex_e4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicThetaOfTestFunctionExistsLawsFockVectors
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicThetaOfTestFunctionExistsLawsFockVectors
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:39:21.161634+00:00
-- url     : https://prove2.me/theorems/e45e4b89-11f1-526f-ad92-e7e930030562
-- title:
--   Adelic Theta Of Test Function Exists Laws Fock Vectors
-- statement:
--   Definitions and structural lemmas for Adelic Theta Of Test Function Exists Laws Fock Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicThetaOfTestFunctionExistsLawsFockVectors.lean

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctionsStatement
import Definitions.hex_7e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThBijFock
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
namespace GlobalTheory.OneMapRef
end GlobalTheory.OneMapRef


