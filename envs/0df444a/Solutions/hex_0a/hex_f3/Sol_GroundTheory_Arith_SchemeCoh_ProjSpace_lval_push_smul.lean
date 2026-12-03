-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.lval_push_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:06:20.268032+00:00
-- url     : https://prove2.me/submissions/dee95cbb-038b-470f-8b8b-1109c9d61da1

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Theorems.hex_b8.hex_7f.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_theta_smulLDeg
import Theorems.hex_ec.hex_fa.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_theta_lval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
attribute [local instance] algebraOfOver
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution {k : ℤ} {p : ℕ} (a : A) (σ : Cochain (twistAb A n k) (cover A n) p)
    (i : Fin (p + 1) → Fin (n + 1)) :
    lval (push (cover A n) (smulAbRingHom (twistingSheaf (grading A n) k)
      (algebraMap A Γ(projectiveSpace A n, ⊤) a)).hom p σ) i = a • lval σ i := by
  have h : push (cover A n) (smulAbRingHom (twistingSheaf (grading A n) k)
      (algebraMap A Γ(projectiveSpace A n, ⊤) a)).hom p σ i =
      theta i k (smulLDeg a ⟨lval σ i, lval_mem σ i⟩) := by
    rw [theta_smulLDeg, theta_lval]
    rfl
  rw [lval, h, AddEquiv.symm_apply_apply]
  rfl
end GroundTheory.Arith.SchemeCoh.ProjSpace
