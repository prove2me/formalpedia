-- Prove2me | Definitions.hex_a4.hex_d2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_InclusionConnectedTwist
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_InclusionConnectedTwist
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:27:45.752241+00:00
-- url     : https://prove2.me/theorems/a4d2af87-3015-54ab-846a-2ad0013d8c7d
-- title:
--   Inclusion Connected Twist
-- statement:
--   Definitions and structural lemmas for Inclusion Connected Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/InclusionConnectedTwist.lean

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
noncomputable section
namespace UpperTheory.SimplicialRelationHom
variable (D : Type) [CommRing D]
def Rg : RF where
  obj A _ := D →+* A
  map f x := f.comp x
  map_id _ := rfl
  map_comp _ _ _ := rfl
  rel x y := x = y
  map_rel _ _ _ h := by rw [h]
def forget (N : ℕ) : (Vec D N).Hom (Rg D) where
  app _ _ x := x.1.1
  nat _ _ := rfl
theorem forget_rel (N : ℕ) : (forget D N).Rel := fun h => h.1
variable {D}
theorem rel_iff {N : ℕ} {A : Type} [CommRing A] {x y : (Vec D N).obj A} :
    (Vec D N).rel x y ↔ x.1.1 = y.1.1 ∧ ∃ u : Aˣ, x.1.2 = fun j => (u : A) * y.1.2 j := Iff.rfl
theorem unit_unique {A : Type} [CommRing A] {N : ℕ} {w : Fin N → A} (hw : Ideal.span (Set.range w) = ⊤)
    {u u' : A} (h : ∀ j, u * w j = u' * w j) : u = u' := by
  have key : ∀ a ∈ Ideal.span (Set.range w), u * a = u' * a := by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨j, rfl⟩
      exact h j
    · simp
    · intro a b _ _ h1 h2
      rw [mul_add, mul_add, h1, h2]
    · intro c a _ h1
      simp only [smul_eq_mul]
      rw [mul_left_comm, h1, mul_left_comm]
  simpa using key 1 (by rw [hw]; trivial)
theorem um_hom_ext {A : Type} [CommRing A] {N : ℕ} {v w : Um N A} (p q : v ⟶ w) (h : p.1.1 = q.1.1) : p = q := by
  refine Subtype.ext (Prod.ext h (Units.ext ?_))
  refine unit_unique w.2 fun j => ?_
  have h1 := congrFun p.2 j
  have h2 := congrFun q.2 j
  rw [h] at h1
  simpa using h1.symm.trans h2
def toUm {N : ℕ} {A : Type} [CommRing A] (x : (Vec D N).obj A) : Um N A := ⟨x.1.2, x.2⟩
def relHom {N : ℕ} {A : Type} [CommRing A] {x y : (Vec D N).obj A} (h : (Vec D N).rel x y) :
    toUm x ⟶ toUm y :=
  ⟨(1, (rel_iff.1 h).2.choose), by
    have := (rel_iff.1 h).2.choose_spec
    funext j
    simpa [toUm] using congrFun this j⟩
def tFun {n N : ℕ} {A : Type} [CommRing A] (x : Fin (n + 1) → (Vec D N).obj A)
    (hx : ∀ i j, (Vec D N).rel (x i) (x j)) : Fin (n + 1) ⥤ Um N A where
  obj i := toUm (x i)
  map {i j} _ := relHom (hx i j)
  map_id i := um_hom_ext _ _ rfl
  map_comp _ _ := um_hom_ext _ _ (mul_one _).symm
theorem tFun_base {n N : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x : Fin (n + 1) → (Vec D N).obj A) (hx : ∀ i j, (Vec D N).rel (x i) (x j)) :
    tFun (fun i => (Vec D N).map f (x i)) (fun i j => (Vec D N).map_rel f (hx i j)) = tFun x hx ⋙ Um.map N f :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j p => heq_of_eq (um_hom_ext _ _ (map_one (Matrix.GeneralLinearGroup.map f)).symm)
theorem tFun_pre {m n N : ℕ} {A : Type} [CommRing A] (g : Fin (m + 1) →o Fin (n + 1))
    (x : Fin (n + 1) → (Vec D N).obj A) (hx : ∀ i j, (Vec D N).rel (x i) (x j)) :
    tFun (fun i => x (g i)) (fun i j => hx _ _) = g.monotone.functor ⋙ tFun x hx :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j p => heq_of_eq (um_hom_ext _ _ rfl)
def tMap (D : Type) [CommRing D] (N : ℕ) : CN (Vec D N) ⟶ PGL N where
  app n :=
    { app := fun U => TypeCat.ofHom fun x =>
        (show Fin (n.unop.len + 1) ⥤ Um N Γ(U.unop, ⊤) from tFun x.1 x.2)
      naturality := fun U V f => by
        ext x
        exact tFun_base f.unop.appTop.hom x.1 x.2 }
  naturality n m θ := by
    ext U x
    exact tFun_pre θ.unop.toOrderHom x.1 x.2
def trivF (n N : ℕ) (A : Type) [CommRing A] : Fin (n + 1) ⥤ SingleObj (GL (Fin N) A) :=
  (Functor.const _).obj (SingleObj.star _)
def triv (E : Spc) (N : ℕ) : E ⟶ ofCat (glCat N) where
  app n :=
    { app := fun U => TypeCat.ofHom fun _ =>
        (show Fin (n.unop.len + 1) ⥤ SingleObj (GL (Fin N) Γ(U.unop, ⊤)) from trivF _ N _)
      naturality := fun U V f => by
        ext x
        refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j p => heq_of_eq ?_
        exact (map_one (Matrix.GeneralLinearGroup.map f.unop.appTop.hom)).symm }
  naturality n m θ := by
    ext U x
    rfl
end UpperTheory.SimplicialRelationHom
end


