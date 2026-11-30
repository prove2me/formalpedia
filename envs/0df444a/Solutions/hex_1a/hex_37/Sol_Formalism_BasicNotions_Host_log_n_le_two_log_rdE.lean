-- Prove2me | solution 1 for Formalism.BasicNotions.Host.log_n_le_two_log_rdE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:42:02.938976+00:00
-- url     : https://prove2.me/submissions/696749fe-1036-4ac9-88e9-1a257edb2a6d

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Host
theorem _root_.solution : Real.log (R.n : ℝ) ≤ 2 * Real.log H.rdE := by
  have h1 : (4 : ℝ) * (R.n : ℝ) ≤ H.rdE ^ 2 := H.der.rd_sq_ge
  have hn : (0 : ℝ) < R.n := by exact_mod_cast R.toFrame.ord_pos
  have h2 : (R.n : ℝ) ≤ H.rdE ^ 2 := by linarith
  calc Real.log R.n ≤ Real.log (H.rdE ^ 2) := Real.log_le_log hn h2
    _ = 2 * Real.log H.rdE := by
      rw [Real.log_pow]
      push_cast
      ring
end Formalism.BasicNotions.Host
