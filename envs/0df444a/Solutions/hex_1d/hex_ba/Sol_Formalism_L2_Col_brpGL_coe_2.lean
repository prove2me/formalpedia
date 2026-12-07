-- Prove2me | solution 2 for Formalism.L2.Col.brpGL_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:29:03.330542+00:00
-- url     : https://prove2.me/submissions/9cd742be-3d98-4a59-80c6-e45aad32dd32

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] [CharZero K] {n : ℕ}
theorem solution (M : Matrix (Fin n) (Fin n) K) (h : IsUnit M.det) : ((brpGL K M h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = M := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
