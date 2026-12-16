-- Prove2me | Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionFlatLocallyQuasiFinite
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionFlatLocallyQuasiFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:32:01.289379+00:00
-- url     : https://prove2.me/theorems/d0614e3a-e1f7-5019-b2f9-25daa83fa185
-- title:
--   Torsion Flat Locally Quasi Finite
-- statement:
--   Definitions and structural lemmas for Torsion Flat Locally Quasi Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionFlatLocallyQuasiFinite.lean

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTensorInjectiveOfFlatBaseChange
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Definitions.hex_3e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsUnitNatCastSections
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteTorsionSemiAbelian
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FibreFlatGen
open FibreFlat FiniteFibreFlat MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj
end GlobalTheory.FibreFlatGen


