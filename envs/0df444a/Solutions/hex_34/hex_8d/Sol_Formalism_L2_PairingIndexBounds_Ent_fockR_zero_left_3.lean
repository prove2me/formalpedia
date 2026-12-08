-- Prove2me | solution 3 for Formalism.L2.PairingIndexBounds.Ent.fockR_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:06:41.948513+00:00
-- url     : https://prove2.me/submissions/4c8ae4ce-2fd8-493c-a6c3-927c61b1ce8a

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_f3.hex_6e.Thm_Formalism_L2_G_Model_TS_fockR_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G
theorem solution {σ R : Type} [CommRing R] (g : MvPolynomial σ R) : fockR 0 g = 0 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fockR; first | rfl | ring | abel | norm_num | simp_all | grind)
