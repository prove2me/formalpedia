-- Prove2me | Definitions.hex_3a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselPiecesMutualAnnihilatorsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselPiecesMutualAnnihilatorsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:58:11.376351+00:00
-- url     : https://prove2.me/theorems/3a8411de-8734-5429-b9a9-55f760bc1b27
-- title:
--   Fourier Jacobi To Bessel Pieces Mutual Annihilators Statement
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi To Bessel Pieces Mutual Annihilators Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiToBesselPiecesMutualAnnihilatorsStatement.lean

import Mathlib
import Definitions.hex_66.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselPiecesMutualAnnihilators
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


