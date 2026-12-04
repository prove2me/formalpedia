-- Prove2me | Definitions.hex_1b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatedThetaCharactersRestrictionRamification
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatedThetaCharactersRestrictionRamification
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:39:48.668484+00:00
-- url     : https://prove2.me/theorems/1bc6c34b-f5e0-50f9-9395-2d3d609b0d32
-- title:
--   Conjugated Theta Characters Restriction Ramification
-- statement:
--   Definitions and structural lemmas for Conjugated Theta Characters Restriction Ramification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugatedThetaCharactersRestrictionRamification.lean

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_6a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnrOffOne
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleCharRestrictLocalUnitsResidueCharStatement
import Definitions.hex_c0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifiStatement
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersUnramifiedOffLevelPlacesStatement
import Definitions.hex_b1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResEtaHasInfExpOfIsEtaConj
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ConjSplitChars
open Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.ConjSplitChars
end


