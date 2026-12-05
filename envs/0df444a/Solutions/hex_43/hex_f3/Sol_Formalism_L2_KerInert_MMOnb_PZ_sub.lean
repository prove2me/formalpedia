-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.PZ_sub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:17:09.917104+00:00
-- url     : https://prove2.me/submissions/5aecfe1f-e37a-41df-866c-593a2fb6ab8f

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_5c.hex_61.Thm_Formalism_L2_KerInert_MMOnb_PZ_add
import Theorems.hex_cb.hex_83.Thm_Formalism_L2_KerInert_MMOnb_PZ_zmul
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
variable (p : ℕ) [hp : Fact p.Prime]
theorem solution {r r' : ℚ} (h : PZ p r) (h' : PZ p r') : PZ p (r - r') := by
  have := PZ_add p h (by simpa using PZ_zmul p (-1) h')
  simpa [sub_eq_add_neg] using this
