-- Prove2me | Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:25:55.022598+00:00
-- url     : https://prove2.me/theorems/89ad5a12-4fe7-550a-918f-2bf23cbf645c
-- title:
--   Complex Points Base
-- statement:
--   Definitions and structural lemmas for Complex Points Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPointsBase.lean

import Mathlib
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization NumberField
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjScheme
variable (A : Type u) [CommRing A] (N : ℕ)
def baseEval : MvPolynomial (Fin (N + 1)) A →+* Γ(Spec (.of A), ⊤) :=
  (Scheme.ΓSpecIso (.of A)).inv.hom.comp (MvPolynomial.eval (Pi.single 0 1))
lemma X_zero_mem_irrelevant :
    (MvPolynomial.X 0 : MvPolynomial (Fin (N + 1)) A) ∈ HomogeneousIdeal.irrelevant (ProjSpace.grading A N) := by
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne _ (ProjSpace.X_mem 0) one_ne_zero]
lemma baseEval_irrelevant :
    (HomogeneousIdeal.irrelevant (ProjSpace.grading A N)).toIdeal.map (baseEval A N) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have : baseEval A N (MvPolynomial.X 0) = 1 := by simp [baseEval]
  rw [← this]
  exact Ideal.mem_map_of_mem _ (X_zero_mem_irrelevant A N)
def baseSection : Spec (.of A) ⟶ projectiveSpace A N :=
  Proj.fromOfGlobalSections (ProjSpace.grading A N) (baseEval A N) (baseEval_irrelevant A N)
lemma baseSection_toSpecBase : baseSection A N ≫ ProjSpace.toSpecBase A N = 𝟙 _ := by
  rw [ProjSpace.toSpecBase, ← Category.assoc, baseSection, Proj.fromOfGlobalSections_toSpecZero,
    Category.assoc, ← Spec.map_comp]
  have : CommRingCat.ofHom (algebraMap A (ProjSpace.grading A N 0)) ≫
      CommRingCat.ofHom ((baseEval A N).comp (algebraMap _ _)) = (Scheme.ΓSpecIso (.of A)).inv := by
    ext a
    change (Scheme.ΓSpecIso (.of A)).inv.hom (MvPolynomial.eval (Pi.single 0 1)
      (MvPolynomial.C a)) = (Scheme.ΓSpecIso (.of A)).inv.hom a
    rw [MvPolynomial.eval_C]
  rw [this, toSpecΓ_SpecMap_ΓSpecIso_inv]
instance : IsClosedImmersion (baseSection A N) := by
  have : IsClosedImmersion (baseSection A N ≫ ProjSpace.toSpecBase A N) := by
    rw [baseSection_toSpecBase]; infer_instance
  exact IsClosedImmersion.of_comp _ (ProjSpace.toSpecBase A N)
def base : ProjScheme A N where
  X := Spec (.of A)
  ι := baseSection A N
  isClosedImmersion := inferInstance
variable {A N}
end ProjScheme
variable {N : ℕ} (K : Type) [Field K]
def complexPointsAt (X : ProjScheme (𝓞 K) N) (σ : K →+* ℂ) : Set (CP N) :=
  X.complexPoints (σ.comp (algebraMap (𝓞 K) K))
variable {K}
end
end GroundTheory.Heights₂.Heights


