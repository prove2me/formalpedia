-- Prove2me | solution 1 for GroundTheory.Automorphic.norm_tensor_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:41:02.740375+00:00
-- url     : https://prove2.me/submissions/e1e0ec98-716e-459c-bf5d-a4689f290de4

import Mathlib
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Theorems.hex_e6.hex_c5.Thm_GroundTheory_Automorphic_algebraNorm_quadraticAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module TensorProduct
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.SemiLocal
open scoped NumberField.LiesOver
variable {L : Type*} [Field L] [NumberField L] (d : L) [Fact (∀ r : L, r ^ 2 ≠ d + 0 * r)]
omit [NumberField L]
namespace GroundTheory.Automorphic
theorem _root_.solution (R : Type*) [CommRing R] [Algebra L R]
    (z : R ⊗[L] QuadraticAlgebra L d 0) :
    Algebra.norm R z = (quadTensorEquiv d R z).re ^ 2 -
      algebraMap L R d * (quadTensorEquiv d R z).im ^ 2 := by
  rw [← Algebra.norm_eq_of_algEquiv (quadTensorEquiv d R) z, algebraNorm_quadraticAlgebra]
end GroundTheory.Automorphic
