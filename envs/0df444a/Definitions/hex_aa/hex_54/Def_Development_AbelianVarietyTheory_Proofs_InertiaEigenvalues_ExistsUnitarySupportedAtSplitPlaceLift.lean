-- Prove2me | Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitarySupportedAtSplitPlaceLift
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitarySupportedAtSplitPlaceLift
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:41:13.807965+00:00
-- url     : https://prove2.me/theorems/aa54b243-2adc-58b2-82e4-4c5a1edada72
-- title:
--   Exists Unitary Supported At Split Place Lift
-- statement:
--   Definitions and structural lemmas for Exists Unitary Supported At Split Place Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnitarySupportedAtSplitPlaceLift.lean

import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
namespace GlobalTheory.DownLift.SplitCoef
open GlobalTheory.ParahoricLift GlobalTheory.LevSplit Formalism.L2.NTheta
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Gen
end GlobalTheory.DownLift.SplitCoef


