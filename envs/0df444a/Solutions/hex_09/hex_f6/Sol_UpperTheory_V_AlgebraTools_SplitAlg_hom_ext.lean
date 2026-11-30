-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.SplitAlg.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:52.195471+00:00
-- url     : https://prove2.me/submissions/ee381ae1-3b6a-46a4-96fa-b35341a1cfd6

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
open Polynomial
variable {R : Type} [CommRing R] (P : R[X]) (n : ℕ)
namespace UpperTheory.V.AlgebraTools
namespace SplitAlg
theorem _root_.solution {A : Type} [CommRing A] [Algebra R A] {f g : SplitAlg P n →ₐ[R] A}
    (h : ∀ i, f (SplitAlg.root P n i) = g (SplitAlg.root P n i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  exact h i
end SplitAlg
end UpperTheory.V.AlgebraTools
