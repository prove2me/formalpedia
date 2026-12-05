-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.good_al
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:48:59.36569+00:00
-- url     : https://prove2.me/submissions/e98e5131-6e56-4fb3-b3da-9256a072d37e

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
theorem solution (T : Tor D) (x : VC D N N') : Good lam (al D T x) := by
  refine good_of_pow lam _ 2 1 (by norm_num) (Nat.coprime_one_left p) ?_
  simp only [al, Nat.cast_one, mul_one]
  rw [← zpow_natCast, ← zpow_mul]
  apply Even.neg_one_zpow
  exact Int.even_mul.2 (Or.inr ⟨1, by norm_num⟩)
