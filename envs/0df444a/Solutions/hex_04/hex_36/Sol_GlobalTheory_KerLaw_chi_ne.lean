-- Prove2me | solution 1 for GlobalTheory.KerLaw.chi_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:11:20.900256+00:00
-- url     : https://prove2.me/submissions/5b0fd083-27d2-4394-8581-7b2660d04e4c

import Mathlib
import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepsEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaInter
noncomputable section
open GlobalTheory GlobalTheory.KerLaw
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ}
theorem solution (x y : V) : chi H x y ≠ 0 := by
  exact Complex.exp_ne_zero _
