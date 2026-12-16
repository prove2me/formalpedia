-- Prove2me | solution 2 for GlobalTheory.TwV.DelA.BlockHom.two_zpow_inj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:31:24.820693+00:00
-- url     : https://prove2.me/submissions/205ab8f0-7c01-4539-b632-d26a1b54d8d8

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_6c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValueStatement
import Definitions.hex_f1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalModelPolynomialOnStdFramesInjectiveStatement
import Definitions.hex_f8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealisingPolynomialBlockwiseHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA GlobalTheory.TwV.DelA.BlockHom
open MvPolynomial
theorem _root_.solution {a b : ℤ} (h : (2 : ℂ) ^ a = (2 : ℂ) ^ b) : a = b := by
  have h' := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_zpow] at h'
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2] at h'
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h'
