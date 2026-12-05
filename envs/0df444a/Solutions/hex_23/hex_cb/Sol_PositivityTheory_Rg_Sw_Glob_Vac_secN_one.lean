-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.Vac.secN_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:18:45.495859+00:00
-- url     : https://prove2.me/submissions/b47466e3-bdf1-429f-a653-bd103a6f24cd

import Definitions.hex_4c.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacA
import Definitions.hex_2d.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacD
import Theorems.hex_1c.hex_2e.Thm_PositivityTheory_Rg_Sw_Glob_Vac_row_int
import Theorems.hex_b0.hex_e3.Thm_PositivityTheory_Rg_Sw_Glob_Vac_trace_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {m n : ℕ}
theorem solution (ε : Fin m → Bool) (c t : ℝ) (hc : 0 < c) (b : Matrix (Fin n) (Fin n) ℂ) (hb : b.IsHermitian) :
    secN ε c t (1 : PX m n) b =
      ∏ a : Fin m, (Real.pi : ℂ) ^ n / ((c : ℂ) • 1 - (Complex.I * ((t * sR ε a : ℝ) : ℂ)) • b).det := by
  have hpt : ∀ x : Fin m → Fin n → ℂ,
      evX (1 : PX m n) x * gs c x * Complex.exp (Complex.I * t * (b * gramX ε x).trace)
        = ∏ a, rowF c (t * sR ε a) b (x a) := by
    intro x
    simp only [evX, map_one, one_mul, gs, rowF, trace_eq, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_neg_distrib]
    · congr 1
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
  unfold secN
  simp_rw [hpt]
  rw [integral_fintype_prod_volume_eq_prod (fun a v => rowF c (t * sR ε a) b v)]
  exact Finset.prod_congr rfl fun a _ => row_int c _ hc b hb
