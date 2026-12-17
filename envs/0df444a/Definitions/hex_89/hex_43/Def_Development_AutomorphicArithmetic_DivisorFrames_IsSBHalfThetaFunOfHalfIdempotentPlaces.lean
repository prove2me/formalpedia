-- Prove2me | Definitions.hex_89.hex_43.Def_Development_AutomorphicArithmetic_DivisorFrames_IsSBHalfThetaFunOfHalfIdempotentPlaces
-- name    : Development_AutomorphicArithmetic_DivisorFrames_IsSBHalfThetaFunOfHalfIdempotentPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:06:11.336152+00:00
-- url     : https://prove2.me/theorems/8943dea4-7365-594f-9620-c62a1945f1ef
-- title:
--   Is SBHalf Theta Fun Of Half Idempotent Places
-- statement:
--   Definitions and structural lemmas for Is SBHalf Theta Fun Of Half Idempotent Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IsSBHalfThetaFunOfHalfIdempotentPlaces.lean

import Mathlib
import Definitions.hex_43.hex_44.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FinMatchDefs
import Definitions.hex_ef.hex_48.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaOperatorIntertwinesHeisenberg
import Definitions.hex_78.hex_5f.Def_Development_AutomorphicArithmetic_DivisorFrames_PtOSgnMemLatAtVIffMemLatO
import Definitions.hex_24.hex_e0.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsNeZeroLinearModelVacuumEqSmul
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergStableRelationOfVacuaStatement
import Definitions.hex_84.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxGraphGraphHeis
import Definitions.hex_73.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelLocal
import Definitions.hex_5b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddCharStatement
import Definitions.hex_0d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaGlobal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_LatVac_at_liftV
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model piW chrW unifAt latAtV At SInf)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.FmPlace
section Generic
open GlobalTheory.LatVac (liftV evFin_liftV at_liftV)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end Generic
section Host
open GlobalTheory.LatVac (liftV evFin_liftV at_liftV)
variable {D : D7}
end Host
end UpperTheory.FmPlace


