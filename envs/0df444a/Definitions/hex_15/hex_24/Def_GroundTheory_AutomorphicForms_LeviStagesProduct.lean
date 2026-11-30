-- Prove2me | Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
-- name    : GroundTheory_AutomorphicForms_LeviStagesProduct
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:15:29.553897+00:00
-- url     : https://prove2.me/theorems/15245b96-b331-5515-8957-ca00d2f4a852
-- title:
--   Levi Stages Product
-- statement:
--   Definitions and structural lemmas for Levi Stages Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_07.hex_63.Thm_GroundTheory_Automorphic_Parabolic_blockAssemble_apply_of_eq
import Theorems.hex_8a.hex_c8.Thm_GroundTheory_Automorphic_Parabolic_blockAssemble_apply_of_ne
import Theorems.hex_88.hex_27.Thm_GroundTheory_Automorphic_Parabolic_blockAssemble_blocks
import Theorems.hex_2b.hex_54.Thm_GroundTheory_Automorphic_Parabolic_blocks_blockAssemble
import Theorems.hex_f3.hex_4e.Thm_GroundTheory_Automorphic_Parabolic_blocks_mul
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic
namespace Parabolic
open Matrix Iwasawa GLnLocal Topology
section Transport
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V)
def subrepresentationCompOrderIso {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (σ : Representation ℂ H V) :
    Subrepresentation (σ.comp f) ≃o Subrepresentation σ where
  toFun S := ⟨S.toSubmodule, fun h v hv => by
    obtain ⟨g, rfl⟩ := hf h
    exact S.apply_mem_toSubmodule g hv⟩
  invFun S := ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (f g) hv⟩
  left_inv S := rfl
  right_inv S := rfl
  map_rel_iff' := Iff.rfl
end Transport
section Blocks
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
theorem blocks_one (a : Set.range β) : blocks β F (1 : Matrix (Fin n) (Fin n) F) a = 1 := by
  ext i j
  simp only [blocks, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg (fun e => h (Subtype.ext e)), if_neg h]
theorem blocks_mul_apply {X Y : Matrix (Fin n) (Fin n) F} (hX : ∀ i j, β i ≠ β j → X i j = 0)
    (hY : ∀ i j, β i ≠ β j → Y i j = 0) (a : Set.range β) :
    blocks β F (X * Y) a = blocks β F X a * blocks β F Y a := by
  rw [blocks_mul hX hY]
  rfl
theorem levi_blockDiag {m : GL (Fin n) F} (hm : m ∈ levi F n β) :
    ∀ i j, β i ≠ β j → (m : Matrix (Fin n) (Fin n) F) i j = 0 :=
  mem_levi.1 hm
variable (F) in

def leviBlock (m : levi F n β) (a : Set.range β) : GL (Fiber β a) F where
  val := blocks β F ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a
  inv := blocks β F (((m⁻¹ : levi F n β) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a
  val_inv := by
    rw [← blocks_mul_apply (levi_blockDiag m.2) (levi_blockDiag (m⁻¹).2), ← Units.val_mul,
      ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, Units.val_one, blocks_one]
  inv_val := by
    rw [← blocks_mul_apply (levi_blockDiag (m⁻¹).2) (levi_blockDiag m.2), ← Units.val_mul,
      ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one, blocks_one]
variable (F) in

def leviAssemble (x : ∀ a : Set.range β, GL (Fiber β a) F) : levi F n β :=
  ⟨⟨blockAssemble β F fun a => (x a : Matrix (Fiber β a) (Fiber β a) F),
      blockAssemble β F fun a => (((x a)⁻¹ : GL (Fiber β a) F) : Matrix (Fiber β a) (Fiber β a) F),
      by
        rw [← map_mul, ← map_one (blockAssemble β F)]
        congr 1
        funext a
        exact Units.mul_inv (x a),
      by
        rw [← map_mul, ← map_one (blockAssemble β F)]
        congr 1
        funext a
        exact Units.inv_mul (x a)⟩,
    mem_levi.2 fun _ _ h => blockAssemble_apply_of_ne _ h⟩
theorem continuous_blockAssemble_apply {X : Type*} [TopologicalSpace X]
    {f : X → ∀ a : Set.range β, Matrix (Fiber β a) (Fiber β a) F}
    (hf : ∀ a i j, Continuous fun x => f x a i j) :
    Continuous fun x => blockAssemble β F (f x) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : β i = β j
  · have hj : blockOf β j = blockOf β i := Subtype.ext h.symm
    have e : (fun x => blockAssemble β F (f x) i j) =
        fun x => f x (blockOf β i) ⟨i, rfl⟩ ⟨j, hj⟩ :=
      funext fun x => blockAssemble_apply_of_eq _ rfl hj
    rw [e]
    exact hf _ _ _
  · have e : (fun x => blockAssemble β F (f x) i j) = fun _ => 0 :=
      funext fun x => blockAssemble_apply_of_ne _ h
    rw [e]
    exact continuous_const
variable (F β) in

def leviEquivBlocks : levi F n β ≃ₜ* (∀ a : Set.range β, GL (Fiber β a) F) where
  toFun m a := leviBlock F m a
  invFun := leviAssemble F
  left_inv m := Subtype.ext (Units.ext (blockAssemble_blocks (levi_blockDiag m.2)))
  right_inv x := funext fun a => Units.ext (congrFun (blocks_blockAssemble _) a)
  map_mul' m m' := funext fun a => Units.ext (by
    show blocks β F (((m * m' : levi F n β) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a = _
    rw [Subgroup.coe_mul, Units.val_mul, blocks_mul_apply (levi_blockDiag m.2)
      (levi_blockDiag m'.2)]
    rfl)
  continuous_toFun := continuous_pi fun a => Units.continuous_iff.2
    ⟨continuous_matrix fun i j =>
        (continuous_entry F n i.1 j.1).comp continuous_subtype_val,
      continuous_matrix fun i j =>
        (continuous_entry F n i.1 j.1).comp (continuous_subtype_val.comp continuous_inv)⟩
  continuous_invFun := Continuous.subtype_mk (Units.continuous_iff.2
    ⟨continuous_blockAssemble_apply fun a i j =>
        (Units.continuous_val.matrix_elem i j).comp (continuous_apply a),
      continuous_blockAssemble_apply fun a i j =>
        (Units.continuous_coe_inv.matrix_elem i j).comp (continuous_apply a)⟩) _
end Blocks
section Numbering
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def glReindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) : GL ι F ≃ₜ* GL κ F where
  toMulEquiv := Units.mapEquiv (reindexAlgEquiv F F e).toMulEquiv
  continuous_toFun := Units.continuous_iff.2
    ⟨continuous_matrix fun i j => Units.continuous_val.matrix_elem (e.symm i) (e.symm j),
      continuous_matrix fun i j => Units.continuous_coe_inv.matrix_elem (e.symm i) (e.symm j)⟩
  continuous_invFun := Units.continuous_iff.2
    ⟨continuous_matrix fun i j => Units.continuous_val.matrix_elem (e i) (e j),
      continuous_matrix fun i j => Units.continuous_coe_inv.matrix_elem (e i) (e j)⟩
variable {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
def blockSize (a : Set.range β) : ℕ := Fintype.card (Fiber β a)
variable (F) in

def leviEquivPi : levi F n β ≃ₜ* (∀ a : Set.range β, GL (Fin (blockSize β a)) F) :=
  (leviEquivBlocks F β).trans
    { toMulEquiv := MulEquiv.piCongrRight fun a =>
        (glReindex (F := F) (Fintype.equivFinOfCardEq rfl : Fiber β a ≃ Fin (blockSize β a))).toMulEquiv
      continuous_toFun := continuous_pi fun a =>
        (glReindex (F := F) (Fintype.equivFinOfCardEq rfl : Fiber β a ≃ Fin (blockSize β a))).continuous.comp
          (continuous_apply a)
      continuous_invFun := continuous_pi fun a =>
        (glReindex (F := F) (Fintype.equivFinOfCardEq rfl : Fiber β a ≃ Fin (blockSize β a))).symm.continuous.comp
          (continuous_apply a) }
end Numbering
section Restrict
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
def fiberFin (a : Set.range β) : Fin (blockSize β a) ≃ Fiber β a :=
  (Fintype.equivFinOfCardEq rfl : Fiber β a ≃ Fin (blockSize β a)).symm
def restrictFun {α' : Type*} (γ : Fin n → α') (a : Set.range β) : Fin (blockSize β a) → α' :=
  fun k => γ (fiberFin β a k).1
variable {β}
end Restrict
end Parabolic
end GroundTheory.Automorphic


