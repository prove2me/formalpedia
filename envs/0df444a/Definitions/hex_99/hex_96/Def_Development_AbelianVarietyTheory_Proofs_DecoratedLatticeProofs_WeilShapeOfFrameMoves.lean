-- Prove2me | Definitions.hex_99.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilShapeOfFrameMoves
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilShapeOfFrameMoves
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:33:28.824253+00:00
-- url     : https://prove2.me/theorems/99966941-6a34-5bd0-a125-1b66ea8ff92d
-- title:
--   Weil Shape Of Frame Moves
-- statement:
--   Definitions and structural lemmas for Weil Shape Of Frame Moves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilShapeOfFrameMoves.lean

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_95.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameVectorLatticeCriterionStatement
import Definitions.hex_4e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameLatticeMembershipCriterionStatement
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


