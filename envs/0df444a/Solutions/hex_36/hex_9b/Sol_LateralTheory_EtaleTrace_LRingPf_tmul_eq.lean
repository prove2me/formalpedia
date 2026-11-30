-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.tmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:11.374135+00:00
-- url     : https://prove2.me/submissions/cd86bd6f-c6f7-47ce-9cf9-006bca4ec1d2

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
namespace LateralTheory.EtaleTrace.LRingPf
theorem _root_.solution (a : A) (x : M) : (a ⊗ₜ[R] x : A ⊗[R] M) = a • ((1 : A) ⊗ₜ x) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end LateralTheory.EtaleTrace.LRingPf
