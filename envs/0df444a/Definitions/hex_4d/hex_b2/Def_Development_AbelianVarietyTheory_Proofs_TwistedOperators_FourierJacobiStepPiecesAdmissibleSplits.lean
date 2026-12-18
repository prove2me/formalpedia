-- Prove2me | Definitions.hex_4d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepPiecesAdmissibleSplits
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepPiecesAdmissibleSplits
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:34:09.88615+00:00
-- url     : https://prove2.me/theorems/4db2e20d-5add-54bb-8bec-ef9e90d7c649
-- title:
--   Fourier Jacobi Step Pieces Admissible Splits
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Step Pieces Admissible Splits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiStepPiecesAdmissibleSplits.lean

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesFiniteAdelicLatticesStatement
import Definitions.hex_3a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselPiecesMutualAnnihilatorsStatement
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesMutualAnnihilatorsStatement
import Definitions.hex_9e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterTrivialFourierJacobiStepStatement
import Definitions.hex_42.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselCorePieceNonzeroVacuumStatement
import Definitions.hex_75.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselLatticeSplitsStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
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
namespace GlobalTheory.AscFin
end GlobalTheory.AscFin


