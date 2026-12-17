-- Prove2me | Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodGivesFourierJacobiPeriodOfLift
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodGivesFourierJacobiPeriodOfLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:13:42.924766+00:00
-- url     : https://prove2.me/theorems/7c2d2b9d-50cc-5457-9092-7d4202cbcddc
-- title:
--   Bessel Period Gives Fourier Jacobi Period Of Lift
-- statement:
--   Definitions and structural lemmas for Bessel Period Gives Fourier Jacobi Period Of Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodGivesFourierJacobiPeriodOfLift.lean

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_ea.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalVacuumIrreducibilityStatement
import Definitions.hex_5b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsFourierJacobiToBesselStatement
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodHandedDownIsTameThetaFunctionalStatement
import Definitions.hex_ce.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselHandedFunctionProductEqCoreLiftMulPairingStatement
import Definitions.hex_5f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExist
import Definitions.hex_75.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapIntertwinesCoreHeisenbergOperators
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
namespace GlobalTheory.UpFromBessel
variable {D : D7}
end GlobalTheory.UpFromBessel


