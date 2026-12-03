-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.normOne_ideal_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:00:12.956619+00:00
-- url     : https://prove2.me/submissions/5bbbee04-c64c-4967-8023-026d9532edd5

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Theorems.hex_e4.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_cS_pow
import Theorems.hex_08.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_normOne_ideal_iff_mul_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
theorem _root_.solution {𝔞 : IdE D} (ha : N1 D 𝔞) (k : ℕ) : N1 D (𝔞 ^ k) := by
  rw [normOne_ideal_iff_mul_conj] at *
  rw [cS_pow, ← mul_pow, ha, one_pow]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
