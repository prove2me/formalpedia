-- Prove2me | Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T08:11:19.905189+00:00
-- url     : https://prove2.me/theorems/a27666d3-d679-42b2-91c3-dcec2db92e98
-- title:
--   Chow Product
-- statement:
--   Definitions and structural lemmas for Chow Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowProduct.lean

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjSpace
variable (A : Type u) [CommRing A]
lemma bijective_algebraMap_gradeZero (n : ℕ) :
    Function.Bijective (algebraMap A (grading A n 0)) := by
  refine ⟨fun a b h => ?_, ?_⟩
  · have h' := congrArg Subtype.val h
    rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap,
      MvPolynomial.algebraMap_eq] at h'
    exact MvPolynomial.C_injective _ _ h'
  · rintro ⟨p, hp⟩
    refine ⟨coeff 0 p, Subtype.ext ?_⟩
    rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
    by_cases h0 : p = 0
    · subst h0
      simp
    · exact (totalDegree_eq_zero_iff_eq_C.1
        (((mem_homogeneousSubmodule _ _).1 hp).totalDegree h0)).symm
instance isIso_SpecMap_gradeZero (n : ℕ) :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap A (grading A n 0)))) := by
  have : IsIso (CommRingCat.ofHom (algebraMap A (grading A n 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_algebraMap_gradeZero A n)
  infer_instance
instance isProper_toSpecBase (n : ℕ) : IsProper (toSpecBase A n) := by
  dsimp only [toSpecBase]
  infer_instance
def multiProj : (k : ℕ) → (Fin (k + 1) → ℕ) → Σ P : Scheme.{u}, P ⟶ Spec (.of A)
  | 0, n => ⟨projectiveSpace A (n 0), toSpecBase A (n 0)⟩
  | k + 1, n => ⟨pullback (toSpecBase A (n 0)) (multiProj k (Fin.tail n)).2,
      pullback.fst _ _ ≫ toSpecBase A (n 0)⟩
abbrev MP (k : ℕ) (n : Fin (k + 1) → ℕ) : Scheme.{u} := (multiProj A k n).1
abbrev mpStr (k : ℕ) (n : Fin (k + 1) → ℕ) : MP A k n ⟶ Spec (.of A) := (multiProj A k n).2
instance isProper_mpStr : (k : ℕ) → (n : Fin (k + 1) → ℕ) → IsProper (mpStr A k n)
  | 0, n => isProper_toSpecBase A (n 0)
  | k + 1, n => by
    have := isProper_mpStr k (Fin.tail n)
    change IsProper (pullback.fst (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)) ≫ _)
    infer_instance
def pr : (k : ℕ) → (n : Fin (k + 1) → ℕ) → (i : Fin (k + 1)) →
    MP A k n ⟶ projectiveSpace A (n i)
  | 0, n, i => Fin.cases (motive := fun i => MP A 0 n ⟶ projectiveSpace A (n i)) (𝟙 _)
      (fun j => j.elim0) i
  | k + 1, n, i => Fin.cases (motive := fun i => MP A (k + 1) n ⟶ projectiveSpace A (n i))
      (pullback.fst (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)))
      (fun j => pullback.snd (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)) ≫ pr k (Fin.tail n) j) i
variable {A}
def liftAux : (k : ℕ) → (n : Fin (k + 1) → ℕ) → {T : Scheme.{u}} → (t : T ⟶ Spec (.of A)) →
    (a : ∀ i, T ⟶ projectiveSpace A (n i)) → (∀ i, a i ≫ toSpecBase A (n i) = t) →
    {f : T ⟶ MP A k n // f ≫ mpStr A k n = t}
  | 0, _, _, _, a, ha => ⟨a 0, ha 0⟩
  | k + 1, n, _, t, a, ha =>
    ⟨pullback.lift (a 0) (liftAux k (Fin.tail n) t (fun j => a j.succ) (fun j => ha j.succ)).1
      (by rw [ha 0]; exact (liftAux k (Fin.tail n) t _ _).2.symm), by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
      rw [pullback.lift_fst_assoc, ha 0]⟩
def lift (k : ℕ) (n : Fin (k + 1) → ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (.of A))
    (a : ∀ i, T ⟶ projectiveSpace A (n i)) (ha : ∀ i, a i ≫ toSpecBase A (n i) = t) :
    T ⟶ MP A k n :=
  (liftAux k n t a ha).1
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh


