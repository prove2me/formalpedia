-- Prove2me | solution 2 for Formalism.CountingSumsFrames.laplacianDivPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:00:52.44264+00:00
-- url     : https://prove2.me/submissions/9d98f281-ce98-4c70-955e-dfc45c080973

import Definitions.hex_41.hex_30.Def_Formalism_PolynomialDimension_StatementHar
import Definitions.hex_d5.hex_17.Def_Formalism_PolynomialDimension_MultinomialDepth_DiagLaplacianDivPowMemSqrtFockLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.CountingSumsFrames
variable {K : Type} [Field K] [CharZero K] {k : ℕ}
theorem solution (l : ℕ) : ctrDiv K k l = ((l.factorial : K)⁻¹) • (∑ i : Fin k, h3d K i) ^ l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
