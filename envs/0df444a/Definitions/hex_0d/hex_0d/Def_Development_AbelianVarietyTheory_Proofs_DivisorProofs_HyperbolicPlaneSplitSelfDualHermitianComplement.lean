-- Prove2me | Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneSplitSelfDualHermitianComplement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneSplitSelfDualHermitianComplement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T01:11:38.391256+00:00
-- url     : https://prove2.me/theorems/0d0d00db-0643-5352-85c5-f8420f90b43d
-- title:
--   Hyperbolic Plane Split Self Dual Hermitian Complement
-- statement:
--   Definitions and structural lemmas for Hyperbolic Plane Split Self Dual Hermitian Complement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneSplitSelfDualHermitianComplement.lean

import Mathlib
import Definitions.hex_3e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicHermitianSpaceOfNegativeIndexStatement
import Definitions.hex_95.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementNegativeIndexPredStatement
import Definitions.hex_eb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPartnerSplittingSelfDualLatticeStatement
import Definitions.hex_be.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualOrthogonalComplementHyperbolicPlanStatement
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_3d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.PlaneComplement
end GlobalTheory.PlaneComplement
end


