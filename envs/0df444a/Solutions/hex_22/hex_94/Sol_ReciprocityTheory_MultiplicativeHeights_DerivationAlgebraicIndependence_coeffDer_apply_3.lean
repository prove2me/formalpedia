-- Prove2me | solution 3 for ReciprocityTheory.MultiplicativeHeights.DerivationAlgebraicIndependence.coeffDer_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:35.75532+00:00
-- url     : https://prove2.me/submissions/af2c34ae-c7bb-46ee-8435-d27e29da7767

import Mathlib
import Definitions.hex_4b.hex_b6.Def_ReciprocityTheory_SemistableReduction_ComapInclusionIsLocalHom
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_be.hex_22.Def_ReciprocityTheory_SemistableReduction_ExistsDualDerivations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open ReciprocityTheory.MultiplicativeHeights.DerivationAlgebraicIndependence
open MvPolynomial
variable {K Ω σ : Type*} [CommRing K] [CommRing Ω] [Algebra K Ω]
theorem solution (δ : Derivation K Ω Ω) (P : MvPolynomial σ Ω) :
    coeffDer δ P = coeffMap δ P := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold coeffDer; try unfold coeffMap; first | rfl | simp_all | ring | omega | grind | aesop)
