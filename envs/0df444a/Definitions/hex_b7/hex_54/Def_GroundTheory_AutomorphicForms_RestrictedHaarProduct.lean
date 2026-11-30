-- Prove2me | Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
-- name    : GroundTheory_AutomorphicForms_RestrictedHaarProduct
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:06:22.574847+00:00
-- url     : https://prove2.me/theorems/b754df62-ce95-5545-b78c-ba2d08687e92
-- title:
--   Restricted Haar Product
-- statement:
--   Definitions and structural lemmas for Restricted Haar Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
namespace GroundTheory.Automorphic
noncomputable section
namespace RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
def box (T : Finset ι) : Subgroup (Πʳ i, [G i, (C i : Set (G i))]) where
  carrier := {x | ∀ i, i ∉ T → x i ∈ C i}
  one_mem' i _ := by
    show (1 : Πʳ i, [G i, (C i : Set (G i))]) i ∈ C i
    rw [RestrictedProduct.one_apply]
    exact (C i).one_mem
  mul_mem' {x y} hx hy i hi := by
    show (x * y) i ∈ C i
    rw [RestrictedProduct.mul_apply]
    exact (C i).mul_mem (hx i hi) (hy i hi)
  inv_mem' {x} hx i hi := by
    show x⁻¹ i ∈ C i
    rw [RestrictedProduct.inv_apply]
    exact (C i).inv_mem (hx i hi)
def proj (T : Finset ι) : (Πʳ i, [G i, (C i : Set (G i))]) →* ((i : T) → G i) where
  toFun x i := x i
  map_one' := by
    funext i
    show (1 : Πʳ i, [G i, (C i : Set (G i))]) (i : ι) = 1
    rw [RestrictedProduct.one_apply]
  map_mul' x y := by
    funext i
    show (x * y) (i : ι) = x i * y i
    rw [RestrictedProduct.mul_apply]
open Classical in

def secFun (T : Finset ι) (a : (i : T) → G i) (i : ι) : G i := if h : i ∈ T then a ⟨i, h⟩ else 1
theorem secFun_of_mem {T : Finset ι} (a : (i : T) → G i) {i : ι} (h : i ∈ T) :
    secFun T a i = a ⟨i, h⟩ := by
  classical
  unfold secFun
  rw [dif_pos h]
theorem secFun_of_notMem {T : Finset ι} (a : (i : T) → G i) {i : ι} (h : i ∉ T) :
    secFun T a i = 1 := by
  classical
  unfold secFun
  rw [dif_neg h]
def sec (T : Finset ι) : ((i : T) → G i) →* (Πʳ i, [G i, (C i : Set (G i))]) where
  toFun a := ⟨secFun T a, by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with i hi
    rw [secFun_of_notMem a (show i ∉ T from hi)]
    exact (C i).one_mem⟩
  map_one' := by
    refine RestrictedProduct.ext _ _ fun i ↦ ?_
    show secFun T 1 i = (1 : Πʳ i, [G i, (C i : Set (G i))]) i
    rw [RestrictedProduct.one_apply]
    by_cases h : i ∈ T
    · rw [secFun_of_mem _ h]
      rfl
    · rw [secFun_of_notMem _ h]
  map_mul' a b := by
    refine RestrictedProduct.ext _ _ fun i ↦ ?_
    show secFun T (a * b) i = secFun T a i * secFun T b i
    by_cases h : i ∈ T
    · rw [secFun_of_mem _ h, secFun_of_mem _ h, secFun_of_mem _ h]
      rfl
    · rw [secFun_of_notMem _ h, secFun_of_notMem _ h, secFun_of_notMem _ h, one_mul]
variable [∀ i, TopologicalSpace (G i)]
section Measure
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
def projMeasure (μ : Measure (Πʳ i, [G i, (C i : Set (G i))])) (T : Finset ι) :
    Measure ((i : T) → G i) :=
  (μ.restrict (box C T : Set (Πʳ i, [G i, (C i : Set (G i))]))).map (proj C T)
variable [∀ i, LocallyCompactSpace (G i)]
end Measure
section Product
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
end Product
end RestrictedHaar
end
end GroundTheory.Automorphic


