-- Prove2me | Definitions.hex_69.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitVacuumEqSmulArrowVacuaProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitVacuumEqSmulArrowVacuaProduct
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T16:32:46.434284+00:00
-- url     : https://prove2.me/theorems/69772402-57a2-56f5-afca-e6992939e8a0
-- title:
--   Unit Vacuum Eq Smul Arrow Vacua Product
-- statement:
--   Definitions and structural lemmas for Unit Vacuum Eq Smul Arrow Vacua Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitVacuumEqSmulArrowVacuaProduct.lean

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_bb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumValueAlgebraicCongruence
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFrames
import Definitions.hex_d9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenberg
import Definitions.hex_26.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorNegHermitianSpaceConjMonomial
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
noncomputable section
namespace GlobalTheory.TopFlip.VacRouteBig
open GlobalTheory.RouteSeesaw (box2 topR botR)
variable {D : D7}
end GlobalTheory.TopFlip.VacRouteBig
end


