-- Prove2me | Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiDepthLatticeLineComponentsMem
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiDepthLatticeLineComponentsMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:47:12.578771+00:00
-- url     : https://prove2.me/theorems/956daa51-1575-5d78-bd41-9c74f51fa419
-- title:
--   Fourier Jacobi Depth Lattice Line Components Mem
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Depth Lattice Line Components Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiDepthLatticeLineComponentsMem.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_1d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSelfDualLatticeOfMemAllLatticeCompletionsStatement
import Definitions.hex_48.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittCoreEmbeddingMulVecMemLatticeOfSplitsStatement
import Definitions.hex_4b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittCoreProjectionMemLatticeOfSplitsStatement
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSummandProjectionMemLatticeOfSplitsStatement
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalMatrixSandwichMemCompletedHomLatticeSelfStatement
import Definitions.hex_cb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalMatrixSandwichMemCompletedIdealLatticeHoStatement
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedHomLatticeModulusDepthMemShiftStatement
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
namespace GlobalTheory.LineFB
end GlobalTheory.LineFB
end


