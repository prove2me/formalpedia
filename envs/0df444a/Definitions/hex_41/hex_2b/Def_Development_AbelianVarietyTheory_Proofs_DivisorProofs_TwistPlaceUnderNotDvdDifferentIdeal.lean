-- Prove2me | Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlaceUnderNotDvdDifferentIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlaceUnderNotDvdDifferentIdeal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T12:07:18.61458+00:00
-- url     : https://prove2.me/theorems/412b7984-cbbe-50aa-8595-da33dc33b843
-- title:
--   Twist Place Under Not Dvd Different Ideal
-- statement:
--   Definitions and structural lemmas for Twist Place Under Not Dvd Different Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistPlaceUnderNotDvdDifferentIdeal.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwistPlDiff
end GlobalTheory.TwistPlDiff


