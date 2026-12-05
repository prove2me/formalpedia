-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.good_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:56:36.726904+00:00
-- url     : https://prove2.me/submissions/687c47fb-eafa-48cb-9714-1e84da8bf364

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_e8.hex_93.Thm_Formalism_L2_KerInert_ISd_good_of_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.KerInert.ISd
theorem _root_.solution (T : Tor D) (x y : VC D N N') (q : ℚ) (hq : (Formalism.MainNotions.TaylorLogMetric.Hf D T x y).im = q) :
    Good lam (IO.cf T x y) := by
  refine good_of_pow lam _ (2 * q.den) 1 (by have := q.den_pos; omega) (Nat.coprime_one_left p) ?_
  rw [Nat.cast_one, mul_one, IO.cf, hq, ← Complex.exp_nat_mul]
  convert Complex.exp_int_mul_two_pi_mul_I (-q.num) using 2
  have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Complex.ofReal_ratCast, Rat.cast_def]
  push_cast
  field_simp
end Formalism.L2.KerInert.ISd
