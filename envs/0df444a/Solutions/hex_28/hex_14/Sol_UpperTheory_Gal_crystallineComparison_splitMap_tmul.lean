-- Prove2me | solution 1 for UpperTheory.Gal.crystallineComparison.splitMap_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:26.602324+00:00
-- url     : https://prove2.me/submissions/b30df555-be84-4eb6-af74-044ed1ee5427

import Mathlib
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison
variable {R S B I : Type} [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]
namespace UpperTheory.Gal.crystallineComparison
theorem _root_.solution (z : I → (S →ₐ[R] B)) (b : B) (s : S) (i : I) : splitMap z (b ⊗ₜ s) i = b * z i s := by
  simp [splitMap, Algebra.ofId_apply]
end UpperTheory.Gal.crystallineComparison
