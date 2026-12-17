-- Prove2me | Definitions.hex_5e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselCorePieceNonzeroVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselCorePieceNonzeroVacuum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:52:51.287854+00:00
-- url     : https://prove2.me/theorems/5ebad1aa-f24d-5959-b74b-a6fb06ddc6d8
-- title:
--   Jacobi To Bessel Core Piece Nonzero Vacuum
-- statement:
--   Definitions and structural lemmas for Jacobi To Bessel Core Piece Nonzero Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiToBesselCorePieceNonzeroVacuum.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_02.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroLatticeVacuumSelfDualStatement
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_e4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtZeroIncZeroMemLattice
import Definitions.hex_f0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XZeroColumnLattice
import Definitions.hex_da.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemLatOIdem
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
namespace GlobalTheory.AscFin.PcFBVac
variable {D : D7}
end GlobalTheory.AscFin.PcFBVac
end


