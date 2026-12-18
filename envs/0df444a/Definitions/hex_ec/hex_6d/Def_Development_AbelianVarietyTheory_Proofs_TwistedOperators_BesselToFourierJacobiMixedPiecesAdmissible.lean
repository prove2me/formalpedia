-- Prove2me | Definitions.hex_ec.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiMixedPiecesAdmissible
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiMixedPiecesAdmissible
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:43:04.758578+00:00
-- url     : https://prove2.me/theorems/ec6de439-8189-52f2-8f55-9fe5ffd66818
-- title:
--   Bessel To Fourier Jacobi Mixed Pieces Admissible
-- statement:
--   Definitions and structural lemmas for Bessel To Fourier Jacobi Mixed Pieces Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiMixedPiecesAdmissible.lean

import Mathlib
import Definitions.hex_67.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLatticeStandardParabolicStatement
import Definitions.hex_47.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiAnnihilatorPieceCompactOpenStatement
import Definitions.hex_e6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepPiecesBFiniteAdelicLatticesStatement
import Definitions.hex_42.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BidualityDepthLatticePieceBesselStepStatement
import Definitions.hex_2e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepPiecesBMutualAnnihilatorsStatement
import Definitions.hex_d4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterTrivialBesselStepUnitriangularStatement
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepCorePieceFiniteNonzeroVacuumStatement
import Definitions.hex_28.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiDepthLatticeSplitsStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt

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
namespace GlobalTheory.PcBF
variable {D : D7}
end GlobalTheory.PcBF
namespace GlobalTheory.PcBF
end GlobalTheory.PcBF


