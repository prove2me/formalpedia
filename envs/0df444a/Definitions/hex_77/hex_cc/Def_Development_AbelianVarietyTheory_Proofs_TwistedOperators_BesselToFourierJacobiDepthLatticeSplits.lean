-- Prove2me | Definitions.hex_77.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiDepthLatticeSplits
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiDepthLatticeSplits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:58:21.131549+00:00
-- url     : https://prove2.me/theorems/77cc4c52-2c02-5bc7-afab-ae70ed0c55b8
-- title:
--   Bessel To Fourier Jacobi Depth Lattice Splits
-- statement:
--   Definitions and structural lemmas for Bessel To Fourier Jacobi Depth Lattice Splits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiDepthLatticeSplits.lean

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselDepthLatticeSplitsAlongSourceWittStatement
import Definitions.hex_14.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselDepthLatticeCoreSplitsAlongTargetWittStatement
import Definitions.hex_22.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeCorePartsMemSelfDualLatticeStatement
import Definitions.hex_64.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowDualPartFinitePairsTriviallyStatement
import Definitions.hex_35.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BasePointCharacterTrivialOnDepthLatticeStatement
import Definitions.hex_4e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselSecondBasePointCharacterTrivialDepthLatticStatement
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


