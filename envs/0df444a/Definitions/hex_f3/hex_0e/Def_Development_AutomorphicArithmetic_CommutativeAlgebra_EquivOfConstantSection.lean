-- Prove2me | Definitions.hex_f3.hex_0e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfConstantSection
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfConstantSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:33.206128+00:00
-- url     : https://prove2.me/theorems/f30e3c97-eed8-5764-ac25-7fbde6c225af
-- title:
--   Equiv Of Constant Section
-- statement:
--   Definitions and structural lemmas for Equiv Of Constant Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EquivOfConstantSection.lean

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
namespace UpperTheory.SimplicialRelations
open SimplicialObject Simplicial
variable {X M : RF} (ρ : X.Hom M) (hc : ρ.Const)
  (hr : ∀ {A : Type} [CommRing A] {x y : X.obj A}, ρ.app A x = ρ.app A y → X.rel x y)
  (γ : M.Hom X) (hγ : ∀ {A : Type} [CommRing A] (m : M.obj A), ρ.app A (γ.app A m) = m)
include hc in
theorem ρ_eq {A : Type} [CommRing A] {n : ℕ} {x : Fin n → X.obj A} (hx : ∀ i j, X.rel (x i) (x j)) (i j : Fin n) :
    ρ.app A (x i) = ρ.app A (x j) := hc (hx i j)
def sv {A : Type} [CommRing A] {n : ℕ} (x : Fin (n + 1) → X.obj A) : Fin (n + 2) → X.obj A :=
  Fin.cons (γ.app A (ρ.app A (x 0))) x
include hc hr hγ in
theorem sv_rel {A : Type} [CommRing A] {n : ℕ} {x : Fin (n + 1) → X.obj A} (hx : ∀ i j, X.rel (x i) (x j))
    (i j : Fin (n + 2)) : X.rel (sv ρ γ x i) (sv ρ γ x j) := by
  have key : ∀ k, ρ.app A (sv ρ γ x k) = ρ.app A (x 0) := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [sv, hγ]
    · simpa [sv] using ρ_eq ρ hc hx k 0
  exact hr ((key i).trans (key j).symm)
theorem sv_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (x : Fin (n + 1) → X.obj A) :
    sv ρ γ (fun i => X.map f (x i)) = fun i => X.map f (sv ρ γ x i) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [sv, ρ.nat, γ.nat]
  · simp [sv]
include hc in
theorem sv_δ {A : Type} [CommRing A] {n : ℕ} {x : Fin (n + 2) → X.obj A} (hx : ∀ i j, X.rel (x i) (x j))
    (i j : Fin (n + 2)) : sv ρ γ x (i.succ.succAbove j) = sv ρ γ (fun k => x (i.succAbove k)) j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.succ_succAbove_zero]
    simp only [sv, Fin.cons_zero]
    rw [ρ_eq ρ hc hx 0 (i.succAbove 0)]
  · rw [Fin.succ_succAbove_succ]
    simp [sv]
include hc in
theorem sv_σ {A : Type} [CommRing A] {n : ℕ} (x : Fin (n + 1) → X.obj A) (i : Fin (n + 1)) (j : Fin (n + 3)) :
    sv ρ γ x (Fin.predAbove i.succ j) = sv ρ γ (fun k => x (Fin.predAbove i k)) j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · have h0 : Fin.predAbove i.succ (0 : Fin (n + 3)) = 0 := by
      simp [Fin.predAbove]
    have h1 : Fin.predAbove i (0 : Fin (n + 2)) = 0 := by
      simp [Fin.predAbove]
    rw [h0]
    simp [sv, h1]
  · rw [Fin.succ_predAbove_succ]
    simp [sv]
def augOf : SimplicialObject.Augmented PSh :=
  { left := CN X, right := M.psh, hom := CN.proj ρ hc }
def sZ (hr' : ∀ {A : Type} [CommRing A] (x : X.obj A), X.rel x x) : M.psh ⟶ (CN X).obj (op (SimplexCategory.mk 0)) where
  app U := TypeCat.ofHom fun (m : M.obj Γ(U.unop, ⊤)) => ⟨fun _ => γ.app _ m, fun _ _ => hr' _⟩
  naturality U V f := by
    refine ConcreteCategory.hom_ext _ _ fun m => Subtype.ext (funext fun _ => ?_)
    exact γ.nat f.unop.appTop.hom m
include hc hr hγ in
def sN (n : ℕ) : (CN X).obj (op (SimplexCategory.mk n)) ⟶ (CN X).obj (op (SimplexCategory.mk (n + 1))) where
  app U := TypeCat.ofHom fun (x : {x : Fin (n + 1) → X.obj Γ(U.unop, ⊤) // ∀ i j, X.rel (x i) (x j)}) =>
    ⟨sv ρ γ x.1, sv_rel ρ hc hr γ hγ x.2⟩
  naturality U V f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact sv_map ρ γ f.unop.appTop.hom x.1
include hr hγ in
def edOf : Augmented.ExtraDegeneracy (augOf ρ hc) where
  s' := sZ γ (fun _ => hr rfl)
  s n := sN ρ hc hr γ hγ n
  s'_comp_ε := by
    ext U m
    exact hγ m
  s₀_comp_δ₁ := by
    ext U x
    refine Subtype.ext (funext fun (i : Fin 1) => ?_)
    have : i = 0 := Subsingleton.elim _ _
    subst this
    rfl
  s_comp_δ₀ n := by
    ext U x
    refine Subtype.ext (funext fun i => ?_)
    change sv ρ γ x.1 (Fin.succAbove 0 i) = x.1 i
    simp [sv]
  s_comp_δ n i := by
    ext U x
    refine Subtype.ext (funext fun j => ?_)
    exact sv_δ ρ hc γ x.2 i j
  s_comp_σ n i := by
    ext U x
    refine Subtype.ext (funext fun j => ?_)
    exact sv_σ ρ hc γ x.1 i j
end UpperTheory.SimplicialRelations


