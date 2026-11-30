-- Prove2me | Definitions.hex_97.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:54:24.433454+00:00
-- url     : https://prove2.me/theorems/9746b03d-4800-52f1-95cb-41018bc1c261
-- title:
--   Snc Component Holomorphic Atlas
-- statement:
--   Definitions and structural lemmas for Snc Component Holomorphic Atlas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncComponentHolomorphicAtlas.lean

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
namespace GlobalTheory.SNCComp.CompAtlas
open Set Topology Filter
noncomputable section
open scoped Classical
abbrev ins {n : ℕ} (a : Fin (n + 1)) (z : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.insertNth a 0 z
def insZero {n : ℕ} (a : Fin (n + 1)) : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ins a z
      map_add' := by
        intro z w; ext i
        induction i using Fin.succAboveCases a <;> simp
      map_smul' := by
        intro c z; ext i
        induction i using Fin.succAboveCases a <;> simp }
theorem coe_insZero {n : ℕ} (a : Fin (n + 1)) :
    (insZero a : (Fin n → ℂ) → (Fin (n + 1) → ℂ)) = fun z => ins a z := by
  ext z i; simp [insZero]
def dropC {n : ℕ} (a : Fin (n + 1)) : (Fin (n + 1) → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p b => p (a.succAbove b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
theorem insertNth_drop {n : ℕ} (a : Fin (n + 1)) (p : Fin (n + 1) → ℂ) (h : p a = 0) :
    ins a (fun b => p (a.succAbove b)) = p := by
  ext i
  induction i using Fin.succAboveCases a <;> simp [h]
theorem drop_insertNth {n : ℕ} (a : Fin (n + 1)) (z : Fin n → ℂ) :
    (fun b => ins a z (a.succAbove b)) = z := by
  ext b; simp
theorem continuous_insertNth_zero {n : ℕ} (a : Fin (n + 1)) :
    Continuous fun z : Fin n → ℂ => ins a z := by
  rw [← coe_insZero]; exact (insZero a).continuous
section restr
variable {Y : Type} [TopologicalSpace Y] {n : ℕ}
def restrChart (χ : OpenPartialHomeomorph Y (Fin (n + 1) → ℂ)) (a : Fin (n + 1)) (S : Set Y)
    (hS : ∀ w ∈ χ.source, w ∈ S ↔ χ w a = 0) (y₀ : S) : OpenPartialHomeomorph S (Fin n → ℂ) where
  toFun v := fun b => χ v.1 (a.succAbove b)
  invFun z := if h : ins a z ∈ χ.target then
      ⟨χ.symm (ins a z), (hS _ (χ.map_target h)).2 (by rw [χ.right_inv h]; simp)⟩
    else y₀
  source := Subtype.val ⁻¹' χ.source
  target := {z | ins a z ∈ χ.target}
  map_source' := by
    intro v hv
    have h0 : χ v.1 a = 0 := (hS _ hv).1 v.2
    show ins a (fun b => χ v.1 (a.succAbove b)) ∈ χ.target
    rw [insertNth_drop a _ h0]; exact χ.map_source hv
  map_target' := by
    intro z hz
    have hz' : ins a z ∈ χ.target := hz
    show (if h : ins a z ∈ χ.target then _ else y₀).1 ∈ χ.source
    rw [dif_pos hz']
    exact χ.map_target hz'
  left_inv' := by
    intro v hv
    have h0 : χ v.1 a = 0 := (hS _ hv).1 v.2
    have hm : ins a (fun b => χ v.1 (a.succAbove b)) ∈ χ.target := by
      rw [insertNth_drop a _ h0]; exact χ.map_source hv
    show (if h : ins a (fun b => χ v.1 (a.succAbove b)) ∈ χ.target then _ else y₀) = v
    rw [dif_pos hm]
    apply Subtype.ext
    show χ.symm (ins a (fun b => χ v.1 (a.succAbove b))) = v.1
    rw [insertNth_drop a _ h0, χ.left_inv hv]
  right_inv' := by
    intro z hz
    have hz' : ins a z ∈ χ.target := hz
    show (fun b => χ (if h : ins a z ∈ χ.target then _ else y₀).1 (a.succAbove b)) = z
    rw [dif_pos hz']
    show (fun b => χ (χ.symm (ins a z)) (a.succAbove b)) = z
    rw [χ.right_inv hz']
    exact drop_insertNth a z
  open_source := χ.open_source.preimage continuous_subtype_val
  open_target := χ.open_target.preimage (continuous_insertNth_zero a)
  continuousOn_toFun :=
    (continuous_pi fun b => continuous_apply (a.succAbove b)).comp_continuousOn
      (χ.continuousOn.comp continuous_subtype_val.continuousOn fun _ hv => hv)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (χ.continuousOn_symm.comp (continuous_insertNth_zero a).continuousOn
      fun z hz => hz).congr ?_
    intro z hz
    have hz' : ins a z ∈ χ.target := hz
    simp only [Function.comp_apply]
    rw [dif_pos hz']
end restr
section restrLemmas
variable {Y : Type} [TopologicalSpace Y] {n : ℕ}
end restrLemmas
end
end GlobalTheory.SNCComp.CompAtlas


