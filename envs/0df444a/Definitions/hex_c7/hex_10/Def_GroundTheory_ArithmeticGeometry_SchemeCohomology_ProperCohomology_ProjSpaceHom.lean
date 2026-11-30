-- Prove2me | Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:00:29.200886+00:00
-- url     : https://prove2.me/theorems/c7100512-aba3-5e93-aefb-32bbf023a2eb
-- title:
--   Proj Space Hom
-- statement:
--   Definitions and structural lemmas for Proj Space Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjSpaceHom.lean

import Mathlib
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
namespace GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
namespace ProjHom
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}}
end ProjHom
namespace ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial
variable {A : Type u} [CommRing A] {n : ℕ}
def chartHom (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) A →+* Γ(projectiveSpace A n, Proj.basicOpen (grading A n) (X i)) :=
  (Proj.awayToSection (grading A n) (X i)).hom.comp ((polyToChart A i).comp (dehom A i))
lemma chartHom_X_self (i : Fin (n + 1)) : chartHom i (X i : MvPolynomial (Fin (n + 1)) A) = 1 := by
  rw [chartHom, RingHom.comp_apply, RingHom.comp_apply, dehom_X_self, map_one, map_one]
lemma basicOpen_mul_le_left (j k : Fin (n + 1)) :
    Proj.basicOpen (grading A n) (X k * X j : MvPolynomial (Fin (n + 1)) A) ≤
      Proj.basicOpen (grading A n) (X k) :=
  Proj.basicOpen_mono _ _ _ ⟨_, rfl⟩
lemma basicOpen_mul_le_right (j k : Fin (n + 1)) :
    Proj.basicOpen (grading A n) (X k * X j : MvPolynomial (Fin (n + 1)) A) ≤
      Proj.basicOpen (grading A n) (X j) :=
  Proj.basicOpen_mono _ _ _ ⟨_, mul_comm _ _⟩
lemma X_mem_irrelevant (k : Fin (n + 1)) :
    (X k : MvPolynomial (Fin (n + 1)) A) ∈ (HomogeneousIdeal.irrelevant (grading A n)).toIdeal := by
  change X k ∈ HomogeneousIdeal.irrelevant (grading A n)
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne _ (X_mem k) one_ne_zero]
lemma map_irrelevant_eq_top {S : Type*} [CommRing S] (f : MvPolynomial (Fin (n + 1)) A →+* S)
    (k : Fin (n + 1)) (hk : IsUnit (f (X k))) :
    (HomogeneousIdeal.irrelevant (grading A n)).toIdeal.map f = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f (X_mem_irrelevant k)) hk
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh


