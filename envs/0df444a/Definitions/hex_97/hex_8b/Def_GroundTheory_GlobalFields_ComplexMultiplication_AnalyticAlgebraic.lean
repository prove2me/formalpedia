-- Prove2me | Definitions.hex_97.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraic
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T05:37:16.82716+00:00
-- url     : https://prove2.me/theorems/978bbc77-df5b-5d2d-8613-26794b1f0970
-- title:
--   Analytic Algebraic
-- statement:
--   Definitions and structural lemmas for Analytic Algebraic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraic.lean

import Mathlib
import Definitions.hex_13.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicConverse
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_ae.hex_de.Thm_GroundTheory_Global_Elliptic_homConst_latticeToHom
import Theorems.hex_c0.hex_36.Thm_GroundTheory_Global_Elliptic_homPt_latticeToHom
import Theorems.hex_c4.hex_f6.Thm_GroundTheory_Global_Elliptic_latticeToHom_add
import Theorems.hex_e6.hex_fb.Thm_GroundTheory_Global_Elliptic_latticeToHom_homConst
import Theorems.hex_fd.hex_64.Thm_GroundTheory_Global_Elliptic_latticeToHom_mul
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom


set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
namespace GroundTheory.Global
namespace Elliptic
variable {L₁ L₂ : PeriodPair}
variable (L₁ L₂) in

def latticeHomEquiv : latticeHom L₁ L₂ ≃+ isogHom (weierstrassCurve L₁) (weierstrassCurve L₂) where
  toFun := latticeToHom
  invFun Q := ⟨_, homConst_mem_latticeHom Q⟩
  left_inv α := Subtype.ext (homConst_latticeToHom α)
  right_inv Q := latticeToHom_homConst Q
  map_add' := latticeToHom_add
theorem homPt_latticeHomEquiv (α : latticeHom L₁ L₂) (z : ℂ) :
    homPt (latticeHomEquiv L₁ L₂ α) (toPoint L₁ z) = toPoint L₂ (α * z) :=
  homPt_latticeToHom α z
def torusHom (α : latticeHom L₁ L₂) : Torus L₁ →+ Torus L₂ :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft (α : ℂ)) fun l hl ↦ α.2 l hl
variable (L : PeriodPair)
def latticeEnd : Subring ℂ where
  carrier := {α | ∀ l ∈ L.lattice, α * l ∈ L.lattice}
  add_mem' ha hb := (latticeHom L L).add_mem ha hb
  zero_mem' := (latticeHom L L).zero_mem
  neg_mem' ha := (latticeHom L L).neg_mem ha
  one_mem' l hl := by rwa [one_mul]
  mul_mem' {a b} ha hb l hl := by
    rw [mul_assoc]
    exact ha _ (hb l hl)
def latticeEndEquiv : latticeEnd L ≃+* isogEnd (weierstrassCurve L) where
  toFun α := latticeToHom ⟨α, α.2⟩
  invFun Q := ⟨homConst (weierstrassCurve L) (weierstrassCurve L) Q, homConst_mem_latticeHom Q⟩
  left_inv _ := Subtype.ext (homConst_latticeToHom _)
  right_inv Q := latticeToHom_homConst Q
  map_mul' α β := latticeToHom_mul ⟨α, α.2⟩ ⟨β, β.2⟩ (α * β).2
  map_add' α β := latticeToHom_add ⟨α, α.2⟩ ⟨β, β.2⟩
variable {L}
def mulLattice (α : latticeHom L₁ L₂) : AddSubgroup L₂.lattice where
  carrier := {w | ∃ l ∈ L₁.lattice, (w : ℂ) = α * l}
  add_mem' := by
    rintro a b ⟨l, hl, ha⟩ ⟨l', hl', hb⟩
    exact ⟨l + l', add_mem hl hl', by rw [Submodule.coe_add, ha, hb, mul_add]⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  neg_mem' := by
    rintro a ⟨l, hl, ha⟩
    exact ⟨-l, neg_mem hl, by rw [Submodule.coe_neg, ha, mul_neg]⟩
theorem mem_mulLattice {α : latticeHom L₁ L₂} {w : L₂.lattice} :
    w ∈ mulLattice α ↔ ∃ l ∈ L₁.lattice, (w : ℂ) = α * l :=
  Iff.rfl
def kerMap (α : latticeHom L₁ L₂) (h0 : (α : ℂ) ≠ 0) :
    L₂.lattice →+ (homPt (latticeHomEquiv L₁ L₂ α)).ker where
  toFun w := ⟨toPoint L₁ (w / α), by
    rw [AddMonoidHom.mem_ker, homPt_latticeHomEquiv, mul_div_cancel₀ _ h0]
    exact toPoint_of_mem w.2⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' a b := by
    apply Subtype.ext
    simp only [Submodule.coe_add, add_div, AddMemClass.mk_add_mk, toPoint_add]
theorem kerMap_surjective (α : latticeHom L₁ L₂) (h0 : (α : ℂ) ≠ 0) :
    Function.Surjective (kerMap α h0) := by
  rintro ⟨P, hP⟩
  obtain ⟨z, rfl⟩ := toPoint_surjective (L := L₁) P
  rw [AddMonoidHom.mem_ker, homPt_latticeHomEquiv, toPoint_eq_zero_iff] at hP
  refine ⟨⟨_, hP⟩, Subtype.ext ?_⟩
  show toPoint L₁ (α * z / α) = toPoint L₁ z
  rw [mul_div_cancel_left₀ _ h0]
theorem ker_kerMap (α : latticeHom L₁ L₂) (h0 : (α : ℂ) ≠ 0) :
    (kerMap α h0).ker = mulLattice α := by
  ext w
  rw [AddMonoidHom.mem_ker, mem_mulLattice]
  constructor
  · intro h
    have h' : toPoint L₁ (w / α) = 0 := congrArg Subtype.val h
    rw [toPoint_eq_zero_iff] at h'
    exact ⟨_, h', by rw [mul_div_cancel₀ _ h0]⟩
  · rintro ⟨l, hl, hw⟩
    apply Subtype.ext
    show toPoint L₁ (w / α) = 0
    rw [hw, mul_div_cancel_left₀ _ h0]
    exact toPoint_of_mem hl
def kerEquiv (α : latticeHom L₁ L₂) (h0 : (α : ℂ) ≠ 0) :
    (homPt (latticeHomEquiv L₁ L₂ α)).ker ≃+ L₂.lattice ⧸ mulLattice α :=
  ((QuotientAddGroup.quotientAddEquivOfEq (ker_kerMap α h0)).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (kerMap_surjective α h0))).symm
end Elliptic
end GroundTheory.Global


