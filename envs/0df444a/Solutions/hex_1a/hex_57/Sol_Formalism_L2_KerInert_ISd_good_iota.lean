-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.good_iota
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:39:12.982524+00:00
-- url     : https://prove2.me/submissions/d4f9619a-ea92-4ccb-bef9-c8dd7b8ac379

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_e8.hex_93.Thm_Formalism_L2_KerInert_ISd_good_of_pow
import Theorems.hex_c1.hex_d3.Thm_Formalism_L2_KerInert_ISd_good_zero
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
theorem solution (n : ℕ) (hn : n ≠ 0 → Nat.Coprime n p) : Good lam ((Real.sqrt (n : ℝ))⁻¹ : ℂ) := by
  by_cases h0 : n = 0
  · subst h0
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, inv_zero]
    exact good_zero lam
  · refine good_of_pow lam _ 2 n (by norm_num) (hn h0) ?_
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast h0
    have hs : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; rfl
    rw [inv_pow, hs, inv_mul_cancel₀ hn']
