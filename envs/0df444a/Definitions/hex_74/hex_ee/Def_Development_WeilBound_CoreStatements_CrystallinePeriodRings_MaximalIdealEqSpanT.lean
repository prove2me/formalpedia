-- Prove2me | Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
-- name    : Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:06:20.895002+00:00
-- url     : https://prove2.me/theorems/74ee0e43-340a-56b3-b4c2-4bf518c16795
-- title:
--   Maximal Ideal Eq Span T
-- statement:
--   Definitions and structural lemmas for Maximal Ideal Eq Span T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Theorems.hex_89.hex_cb.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_ofCompatible
import Theorems.hex_e8.hex_0f.Thm_PositivityTheory_LocInh_frob_coeff_tiltMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
theorem tiltMap_ε (AI : LocAinf l P) : Per6.tiltMap l AI.ε =
    IsPerfectoidField.ofCompatible l (fun n => Per6.intEquiv l (AI.ζ n))
      (fun n => by rw [← map_pow, AI.ζ_succ]) :=
  Perfection.ext fun n => frob_coeff_tiltMap AI.ε n (AI.ζ n) (AI.ε_coeff n)
theorem untilt_ε (AI : LocAinf l P) : PreTilt.untilt (Per6.tiltMap l AI.ε) = 1 := by
  rw [tiltMap_ε, IsPerfectoidField.untilt_ofCompatible, AI.ζ_zero, map_one]
variable (T : LocTied6 l P AI)
end PositivityTheory.LocInh


