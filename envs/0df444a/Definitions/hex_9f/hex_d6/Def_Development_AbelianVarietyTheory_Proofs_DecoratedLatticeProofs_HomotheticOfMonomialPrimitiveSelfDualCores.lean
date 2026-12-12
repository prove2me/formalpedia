-- Prove2me | Definitions.hex_9f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomotheticOfMonomialPrimitiveSelfDualCores
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomotheticOfMonomialPrimitiveSelfDualCores
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:40:19.306155+00:00
-- url     : https://prove2.me/theorems/9fd6ebad-6437-5a1a-bd0b-7b23da6d34d7
-- title:
--   Homothetic Of Monomial Primitive Self Dual Cores
-- statement:
--   Definitions and structural lemmas for Homothetic Of Monomial Primitive Self Dual Cores, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HomotheticOfMonomialPrimitiveSelfDualCores.lean

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_71.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastIsotropicLineHomothetyMatchesLatticesStatement
import Definitions.hex_7f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrimitiveCharacterMatchesLinesDownFlagStatement
import Definitions.hex_5c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneMatchesIsotropicYOfMatchesIsotropicXStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
namespace GlobalTheory.Core.Mi.LatMatch
end GlobalTheory.Core.Mi.LatMatch


