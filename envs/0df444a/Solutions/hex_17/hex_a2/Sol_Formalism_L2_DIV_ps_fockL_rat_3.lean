-- Prove2me | solution 3 for Formalism.L2.DIV.ps_fockL_rat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:02.933368+00:00
-- url     : https://prove2.me/submissions/a5839bc9-a9e9-4746-80b1-e463ccad663e

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
theorem solution {σ : Type} (f g : MvPolynomial σ ℚ) : fockL f g = Formalism.GradedWeylDivisibility.fockQ f g := by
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
  | (try unfold fockL; try unfold Formalism.GradedWeylDivisibility.fockQ; first | rfl | ring | abel | norm_num | simp_all | grind)
