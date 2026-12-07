-- Prove2me | solution 2 for Formalism.L2.DIV.ps_fockL_rat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:08.666537+00:00
-- url     : https://prove2.me/submissions/9c58a902-9aa8-494c-8b07-4ee90a0dff03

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
