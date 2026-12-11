-- Prove2me | Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlaceStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-11T05:11:22.471116+00:00
-- url     : https://prove2.me/theorems/a66d6594-24b7-5b42-bff7-a48d7569c794
-- title:
--   Inverse Different Pow Completion Trivial At Split Place Statement
-- statement:
--   Definitions and structural lemmas for Inverse Different Pow Completion Trivial At Split Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InverseDifferentPowCompletionTrivialAtSplitPlaceStatement.lean

import Mathlib
import Definitions.hex_72.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlace
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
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


