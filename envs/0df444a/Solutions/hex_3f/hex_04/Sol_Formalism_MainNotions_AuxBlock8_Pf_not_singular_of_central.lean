-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.not_singular_of_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:13:04.770059+00:00
-- url     : https://prove2.me/submissions/f44639c3-cfa0-4ad8-946b-d5af164535d8

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (p : ℕ) (h : IsResidueClassZero D p) : ¬ IsSg D p := by
  intro hs
  have e : PrimeClass.inertClass = PrimeClass.signal :=
    (show D.host.cls p = PrimeClass.inertClass from h).symm.trans hs
  cases e
end Formalism.MainNotions.AuxBlock8.Pf
