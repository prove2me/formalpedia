-- Prove2me | Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
-- name    : CompositionAlgebras_Composition_CayleyDickson
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:01:04.21959+00:00
-- url     : https://prove2.me/theorems/71d962fd-7585-56c1-898d-13ec70410ab6
-- title:
--   Cayley Dickson
-- statement:
--   Definitions and structural lemmas for Cayley Dickson, from Bryan Ehrlich (ehrlich-b/composition-algebras; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Euclidean composition algebras over the reals: Hurwitz's theorem, octonions, and Cayley-Dickson doubling development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/CayleyDickson.lean

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Theorems.hex_89.hex_b8.Thm_CompositionAlgebra_comp
import Theorems.hex_9c.hex_14.Thm_CompositionAlgebra_cstar_add
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_32.hex_a3.Thm_CompositionAlgebra_cstar_smul
import Theorems.hex_c1.hex_84.Thm_CompositionAlgebra_cstar_zero
import Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
import Theorems.hex_1b.hex_c2.Thm_CompositionAlgebra_ip_add_right
import Theorems.hex_d2.hex_08.Thm_CompositionAlgebra_ip_mul_adj_left
import Theorems.hex_18.hex_f5.Thm_CompositionAlgebra_ip_mul_adj_right
import Theorems.hex_40.hex_f6.Thm_CompositionAlgebra_ip_neg_left
import Theorems.hex_3a.hex_bd.Thm_CompositionAlgebra_ip_neg_right
import Theorems.hex_6b.hex_9e.Thm_CompositionAlgebra_ip_one_one
import Theorems.hex_48.hex_54.Thm_CompositionAlgebra_ip_smul_left
import Theorems.hex_54.hex_8b.Thm_CompositionAlgebra_ip_smul_right
import Theorems.hex_0d.hex_14.Thm_CompositionAlgebra_ip_sub_left
import Theorems.hex_9a.hex_c5.Thm_CompositionAlgebra_ip_sub_right
import Theorems.hex_97.hex_37.Thm_CompositionAlgebra_ip_symm
import Theorems.hex_d5.hex_5e.Thm_CompositionAlgebra_ip_zero_left
import Theorems.hex_9a.hex_29.Thm_CompositionAlgebra_ip_zero_right
import Theorems.hex_0a.hex_fd.Thm_CompositionAlgebra_nf_add
import Theorems.hex_b2.hex_2c.Thm_CompositionAlgebra_nf_cstar
import Theorems.hex_70.hex_0a.Thm_CompositionAlgebra_nf_eq_ip
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
import Theorems.hex_a6.hex_8e.Thm_CompositionAlgebra_nf_nonneg
import Theorems.hex_5a.hex_3d.Thm_CompositionAlgebra_nf_pos
import Theorems.hex_53.hex_c7.Thm_CompositionAlgebra_nf_sub
attribute [local simp] CompositionAlgebra.cstar_cstar
attribute [local simp] CompositionAlgebra.cstar_one
attribute [local simp] CompositionAlgebra.cstar_zero
attribute [local simp] CompositionAlgebra.ip_add_left
attribute [local simp] CompositionAlgebra.ip_add_right
attribute [local simp] CompositionAlgebra.ip_neg_left
attribute [local simp] CompositionAlgebra.ip_neg_right
attribute [local simp] CompositionAlgebra.ip_one_one
attribute [local simp] CompositionAlgebra.ip_smul_left
attribute [local simp] CompositionAlgebra.ip_smul_right
attribute [local simp] CompositionAlgebra.ip_sub_left
attribute [local simp] CompositionAlgebra.ip_sub_right
attribute [local simp] CompositionAlgebra.ip_zero_left
attribute [local simp] CompositionAlgebra.ip_zero_right
attribute [local simp] CompositionAlgebra.nf_neg


set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
namespace CompositionAlgebra
universe u
def CD (D : Type u) : Type u := D × D
namespace CD
variable {D : Type u} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
instance instAddCommGroup : AddCommGroup (CD D) := inferInstanceAs (AddCommGroup (D × D))
instance instModule : Module ℝ (CD D) := inferInstanceAs (Module ℝ (D × D))
def mk (a b : D) : CD D := (a, b)
def fst (x : CD D) : D := Prod.fst (α := D) (β := D) x
def snd (x : CD D) : D := Prod.snd (α := D) (β := D) x
@[simp] theorem fst_mk (a b : D) : (mk a b).fst = a := rfl
@[simp] theorem snd_mk (a b : D) : (mk a b).snd = b := rfl
@[ext] theorem ext {x y : CD D} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  Prod.ext (α := D) (β := D) h1 h2
@[simp] theorem fst_zero : (0 : CD D).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : CD D).snd = 0 := rfl
@[simp] theorem fst_add (x y : CD D) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : CD D) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : CD D) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : CD D) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : CD D) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : CD D) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem fst_smul (r : ℝ) (x : CD D) : (r • x).fst = r • x.fst := rfl
@[simp] theorem snd_smul (r : ℝ) (x : CD D) : (r • x).snd = r • x.snd := rfl
variable [CompositionAlgebra D]
instance instOne : One (CD D) := ⟨mk 1 0⟩
@[simp] theorem fst_one : (1 : CD D).fst = 1 := rfl
@[simp] theorem snd_one : (1 : CD D).snd = 0 := rfl
instance instMul : Mul (CD D) :=
  ⟨fun x y => mk (x.fst * y.fst - cstar y.snd * x.snd) (y.snd * x.fst + x.snd * cstar y.fst)⟩
@[simp] theorem fst_mul (x y : CD D) :
    (x * y).fst = x.fst * y.fst - cstar y.snd * x.snd := rfl
@[simp] theorem snd_mul (x y : CD D) :
    (x * y).snd = y.snd * x.fst + x.snd * cstar y.fst := rfl
variable [Nontrivial D]
instance instNontrivial : Nontrivial (CD D) :=
  ⟨⟨1, 0, fun h => one_ne_zero (α := D) (congrArg CD.fst h)⟩⟩
instance instNonAssocRing : NonAssocRing (CD D) :=
  { (inferInstance : AddCommGroup (CD D)) with
    one := 1
    mul := (· * ·)
    left_distrib := by
      intro x y z
      ext <;> simp [cstar_add, mul_add, add_mul] <;> abel
    right_distrib := by
      intro x y z
      ext <;> simp [mul_add, add_mul] <;> abel
    zero_mul := by intro x; ext <;> simp
    mul_zero := by intro x; ext <;> simp [cstar_zero]
    one_mul := by intro x; ext <;> simp
    mul_one := by intro x; ext <;> simp [cstar_zero] }
instance instIsScalarTower : IsScalarTower ℝ (CD D) (CD D) where
  smul_assoc r x y := by
    ext <;> simp [smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
instance instSMulCommClass : SMulCommClass ℝ (CD D) (CD D) where
  smul_comm r x y := by
    ext <;> simp [cstar_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
def bilin : CD D →ₗ[ℝ] CD D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ip x.fst y.fst + ip x.snd y.snd)
    (by intro x y z; simp; ring)
    (by intro c x y; simp; ring)
    (by intro x y z; simp; ring)
    (by intro c x y; simp; ring)
@[simp] theorem bilin_apply (x y : CD D) :
    bilin x y = ip x.fst y.fst + ip x.snd y.snd := rfl
theorem cross (hassoc : ∀ p q r : D, (p * q) * r = p * (q * r)) (a b c d : D) :
    ip (d * a) (b * cstar c) = ip (a * c) (cstar d * b) := by
  rw [ip_mul_adj_left, ip_mul_adj_right, hassoc]
@[instance_reducible]
def compositionAlgebraOfAssoc (hassoc : ∀ p q r : D, (p * q) * r = p * (q * r)) :
    CompositionAlgebra (CD D) where
  B := bilin
  B_symm x y := by simp [ip_symm x.fst y.fst, ip_symm x.snd y.snd]
  B_pos x hx := by
    have hne : x.fst ≠ 0 ∨ x.snd ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hx (CD.ext hc.1 hc.2)
    simp only [bilin_apply, ← nf_eq_ip]
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (nf_pos h) (nf_nonneg _)
    · exact add_pos_of_nonneg_of_pos (nf_nonneg _) (nf_pos h)
  B_comp x y := by
    simp only [bilin_apply, ← nf_eq_ip, fst_mul, snd_mul]
    rw [nf_sub, nf_add, comp, comp, comp, comp, nf_cstar, nf_cstar,
      cross hassoc x.fst x.snd y.fst y.snd]
    ring
end CD
section Assoc
variable {D : Type u} [Ring D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D]
instance CD.instCompositionAlgebra : CompositionAlgebra (CD D) :=
  CD.compositionAlgebraOfAssoc (fun p q r => mul_assoc p q r)
end Assoc
end CompositionAlgebra


