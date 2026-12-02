-- Prove2me | Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T14:53:51.627154+00:00
-- url     : https://prove2.me/theorems/f990e3a2-044a-5ec9-a2d3-43b89bea89c4
-- title:
--   Alternating Sum Three Terms
-- statement:
--   Definitions and structural lemmas for Alternating Sum Three Terms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.CechOne
theorem spec_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (h : R →+* T)
    (e : g.comp f = h) : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom h) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e]
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
abbrev fB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
def P0 : Sx (cech (fB A B)) 0 (Spec (CommRingCat.of B)) :=
  cechPt (fB A B) 0 (fB A B) (fun _ => 𝟙 _) (fun _ => Category.id_comp _)
def y1 : Fin (1 + 1) → (Spec (CommRingCat.of (B ⊗[A] B)) ⟶ Spec (CommRingCat.of B)) :=
  ![Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toRingHom),
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom)]
theorem hy1 : ∀ i, y1 A B i ≫ fB A B = Spec.map (CommRingCat.ofHom (algebraMap A (B ⊗[A] B))) := by
  intro i
  fin_cases i <;> exact spec_comp _ _ _ (by rw [AlgHom.toRingHom_eq_coe]; exact AlgHom.comp_algebraMap _)
def P1 : Sx (cech (fB A B)) 1 (Spec (CommRingCat.of (B ⊗[A] B))) :=
  cechPt (fB A B) 1 (Spec.map (CommRingCat.ofHom (algebraMap A (B ⊗[A] B)))) (y1 A B) (hy1 A B)
def y2 : Fin (2 + 1) → (Spec (CommRingCat.of (B ⊗[A] (B ⊗[A] B))) ⟶ Spec (CommRingCat.of B)) :=
    ![Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] (B ⊗[A] B)).toRingHom),
      Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B)).comp
        (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)).toRingHom),
      Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B)).comp
        (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)).toRingHom)]
theorem hy2 : ∀ i, y2 A B i ≫ fB A B = Spec.map (CommRingCat.ofHom (algebraMap A (B ⊗[A] (B ⊗[A] B)))) := by
  intro i
  fin_cases i <;> exact spec_comp _ _ _ (by rw [AlgHom.toRingHom_eq_coe]; exact AlgHom.comp_algebraMap _)
def P2 : Sx (cech (fB A B)) 2 (Spec (CommRingCat.of (B ⊗[A] (B ⊗[A] B)))) :=
  cechPt (fB A B) 2 (Spec.map (CommRingCat.ofHom (algebraMap A (B ⊗[A] (B ⊗[A] B))))) (y2 A B) (hy2 A B)
variable {A B} in
theorem spec_algHom {B' : Type} [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ fB A B = fB A B' :=
  spec_comp _ _ _ (by rw [AlgHom.toRingHom_eq_coe]; exact AlgHom.comp_algebraMap _)
def cechMap {Y Y' X : Scheme.{0}} (f : Y ⟶ X) (f' : Y' ⟶ X) (g : Y' ⟶ Y) (hg : g ≫ f = f') : cech f' ⟶ cech f :=
  Arrow.mapCechNerve (Arrow.homMk (yoneda.map g) (𝟙 _) (by simp [← hg]))
theorem val_add (R : Type) [CommRing R] {P : PSh} {F : Shv R} (s s' : (free R).obj P ⟶ F) (U : Scheme.{0}) (x : P.obj (op U)) :
    val (s + s') U x = val s U x + val s' U x := by
  simp [val]
theorem val_zero (R : Type) [CommRing R] {P : PSh} {F : Shv R} (U : Scheme.{0}) (x : P.obj (op U)) :
    val (0 : (free R).obj P ⟶ F) U x = 0 := by
  simp [val]
def valHom (R : Type) [CommRing R] {P : PSh} (F : Shv R) (U : Scheme.{0}) (x : P.obj (op U)) :
    ((free R).obj P ⟶ F) →+ Sec F U where
  toFun s := val s U x
  map_zero' := val_zero R U x
  map_add' s s' := val_add R s s' U x
def g2 : Fin 3 → (Spec (CommRingCat.of (B ⊗[A] (B ⊗[A] B))) ⟶ Spec (CommRingCat.of (B ⊗[A] B))) :=
  ![Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B)).toRingHom),
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A B)
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)).toRingHom),
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A B)
      (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)).toRingHom)]
end GlobalTheory.CechOne


