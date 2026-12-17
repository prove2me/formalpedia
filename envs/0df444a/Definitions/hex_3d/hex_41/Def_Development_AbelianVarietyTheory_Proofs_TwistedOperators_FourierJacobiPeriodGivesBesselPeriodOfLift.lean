-- Prove2me | Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPeriodGivesBesselPeriodOfLift
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPeriodGivesBesselPeriodOfLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:19:44.348686+00:00
-- url     : https://prove2.me/theorems/3d414dcb-a7a5-54f5-9c61-30ad450ed5db
-- title:
--   Fourier Jacobi Period Gives Bessel Period Of Lift
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Period Gives Bessel Period Of Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPeriodGivesBesselPeriodOfLift.lean

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_75.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapIntertwinesCoreHeisenbergOperators
import Definitions.hex_ea.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalVacuumIrreducibilityStatement
import Definitions.hex_f4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodAllDataProductsEqFourierJacobiPeriodStatement
import Definitions.hex_74.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPeriodAllDataIsTameThetaFunctionalStatement
import Definitions.hex_37.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsBesselToFourierJacobiStatement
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
namespace GlobalTheory.UpBessel
end GlobalTheory.UpBessel


