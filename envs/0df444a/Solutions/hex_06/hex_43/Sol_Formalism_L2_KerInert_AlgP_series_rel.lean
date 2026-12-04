-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.series_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:59:41.115436+00:00
-- url     : https://prove2.me/submissions/f0e49b1c-365c-4f4a-89e4-f60a6c20c703

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_21.hex_15.Thm_Formalism_L2_KerInert_AlgP_coeff_mul_low_degrees
import Theorems.hex_d9.hex_96.Thm_Formalism_L2_KerInert_AlgP_coeff_const_add_low_degrees

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (A B W G : PowerSeries ℂ) (c p : ℂ)
    (h : A * B = PowerSeries.C c * ((PowerSeries.C p + PowerSeries.C (-1 : ℂ) * W) * (G * G))) :
    PowerSeries.coeff 0 A * PowerSeries.coeff 0 B =
      c * ((p - PowerSeries.coeff 0 W) * (PowerSeries.coeff 0 G * PowerSeries.coeff 0 G)) ∧
    PowerSeries.coeff 0 A * PowerSeries.coeff 1 B + PowerSeries.coeff 1 A * PowerSeries.coeff 0 B =
      c * ((p - PowerSeries.coeff 0 W) * (2 * PowerSeries.coeff 0 G * PowerSeries.coeff 1 G) -
        PowerSeries.coeff 1 W * (PowerSeries.coeff 0 G * PowerSeries.coeff 0 G)) ∧
    PowerSeries.coeff 0 A * PowerSeries.coeff 2 B + PowerSeries.coeff 1 A * PowerSeries.coeff 1 B +
        PowerSeries.coeff 2 A * PowerSeries.coeff 0 B =
      c * ((p - PowerSeries.coeff 0 W) * (2 * PowerSeries.coeff 0 G * PowerSeries.coeff 2 G +
          PowerSeries.coeff 1 G * PowerSeries.coeff 1 G) -
        PowerSeries.coeff 1 W * (2 * PowerSeries.coeff 0 G * PowerSeries.coeff 1 G) -
        PowerSeries.coeff 2 W * (PowerSeries.coeff 0 G * PowerSeries.coeff 0 G)) := by
  have e0 := congrArg (PowerSeries.coeff 0) h
  have e1 := congrArg (PowerSeries.coeff 1) h
  have e2 := congrArg (PowerSeries.coeff 2) h
  obtain ⟨a0, a1, a2⟩ := coeff_mul_low_degrees A B
  obtain ⟨x0, x1, x2⟩ := coeff_mul_low_degrees (PowerSeries.C p + PowerSeries.C (-1 : ℂ) * W) (G * G)
  obtain ⟨c0, c1, c2⟩ := coeff_const_add_low_degrees p (PowerSeries.C (-1 : ℂ) * W)
  obtain ⟨g0, g1, g2⟩ := coeff_mul_low_degrees G G
  rw [PowerSeries.coeff_C_mul] at e0 e1 e2
  rw [a0, x0, c0, g0, PowerSeries.coeff_C_mul] at e0
  rw [a1, x1, c0, c1, g0, g1, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at e1
  rw [a2, x2, c0, c1, c2, g0, g1, g2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at e2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e0
  · linear_combination e1
  · linear_combination e2
end Formalism.L2.KerInert.AlgP
