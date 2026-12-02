-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.trans_taylor_quad
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T03:09:21.159997+00:00
-- url     : https://prove2.me/submissions/f0930ffb-5d76-444f-93e8-e4fa108ea17f

import Definitions.hex_29.hex_06.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnTrans
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1
theorem _root_.solution (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (a b : ℂ) :
    F.taylor0 (fun z => a * (f z * f z) + b) = C a * (F.taylor0 f * F.taylor0 f) + C b  := by
  ext n
  have hf2 : ContDiffAt ℂ (n : WithTop ℕ∞) (fun z => f z * f z) 0 := hf.contDiffAt.mul hf.contDiffAt
  have hmul : iteratedDeriv n (fun z => f z * f z) 0 =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (n - i) f 0 :=
    iteratedDeriv_fun_mul hf.contDiffAt hf.contDiffAt
  have hmain : iteratedDeriv n (fun z => a * (f z * f z)) 0 = a * iteratedDeriv n (fun z => f z * f z) 0 :=
    iteratedDeriv_const_mul a hf2
  have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (n - i) f 0) /
        (n.factorial : ℂ) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (iteratedDeriv p.1 f 0 / (p.1.factorial : ℂ)) *
        (iteratedDeriv p.2 f 0 / (p.2.factorial : ℂ)) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    rw [Nat.cast_choose ℂ hi']
    have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
    have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - i)).ne'
    have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    field_simp
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [Formalism.L2.Th1.F.taylor0]
  · have hadd : iteratedDeriv n (fun z => a * (f z * f z) + b) 0 = iteratedDeriv n (fun z => a * (f z * f z)) 0 := by
      have : (fun z => a * (f z * f z) + b) = (fun z => b + a * (f z * f z)) := by
        funext z; ring
      rw [this, iteratedDeriv_const_add hn]
    simp only [Formalism.L2.Th1.F.taylor0, map_add]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_C]
    simp only [PowerSeries.coeff_mk, Nat.pos_iff_ne_zero.mp hn, if_false, add_zero]
    rw [hadd, hmain, mul_div_assoc, hmul, hsum]

