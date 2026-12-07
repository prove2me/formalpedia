-- Prove2me | Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEulerFactorOfRamified
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEulerFactorOfRamified
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:17:24.702022+00:00
-- url     : https://prove2.me/theorems/5e409035-f7a9-558e-8b65-664dc86455c9
-- title:
--   Prod Euler Factor Of Ramified
-- statement:
--   Definitions and structural lemmas for Prod Euler Factor Of Ramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdEulerFactorOfRamified.lean

import Mathlib
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsParamVecOne
import Definitions.hex_61.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedDoublingIntegralSplitPlaceAdelic
import Definitions.hex_d4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedDoublingIntegralInertAdelic
import Definitions.hex_04.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalParameterBoundNonsplitPlaces
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingIntegralInertPlace
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_fb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open Formalism.IndefR.Links (ChrEq)
noncomputable section
namespace GlobalTheory.UnrCharZeta
open GlobalTheory.LFun GlobalTheory.PRep GlobalTheory.Core.Rk.TrivCoef
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open Formalism.L2.Host (HChar aboveF)
open GlobalTheory.CMVal (eulerFactor IsHeckeL)
section Seg
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ)
end Seg
variable {D : D7}
section Char
variable {E : Type} [Field E] [NumberField E]
end Char
section Global
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Global
section Bottom
open GlobalTheory.FunObj.SqNum (botBig botSmall)
end Bottom
end GlobalTheory.UnrCharZeta
end


