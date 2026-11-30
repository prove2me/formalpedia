-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_mk_mem_complexPoints_iff_56dce855d697
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:45:27.886804+00:00
-- url     : https://prove2.me/submissions/2397db8b-ae1b-41cc-ba99-855783f2e589

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Theorems.hex_4c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_mem_projPoint_c1b647c5ed52


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
attribute [instance] ProjScheme.isClosedImmersion
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
variable (X : ProjScheme A N)
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (hw : w ≠ 0) :
    Projectivization.mk ℂ w hw ∈ X.complexPoints ρ ↔
      ∀ d, ∀ f ∈ ProjSpace.grading A N d, f ∈ X.ideal → evalAt ρ w f = 0 := by
  rw [mem_complexPoints_iff]
  exact forall_congr' fun d => forall₂_congr fun f hf => imp_congr_right fun _ =>
    mem_projPoint ρ w hw hf
end GroundTheory.Heights₂.Heights.ProjScheme
