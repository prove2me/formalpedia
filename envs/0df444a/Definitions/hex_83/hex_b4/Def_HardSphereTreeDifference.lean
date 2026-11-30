-- Prove2me | Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
-- name    : HardSphereTreeDifference
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:27:14.27099+00:00
-- url     : https://prove2.me/theorems/83b4dfdd-b6c8-5a0e-82e7-8687abb5a5be
-- title:
--   Hard Sphere Tree Difference
-- statement:
--   Definitions and structural lemmas for Hard Sphere Tree Difference, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset


set_option autoImplicit true
namespace HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
def hardSphereParentDifferenceLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  { toFun := fun x i => match parent i with
      | none => x i
      | some p => x i - x p
    map_add' := by
      intro x y
      funext i
      cases h : parent i with
      | none => simp [h]
      | some p => simp [h]; ring
    map_smul' := by
      intro c x
      funext i
      cases h : parent i with
      | none => simp [h]
      | some p => simp [h]; ring }
def hardSphereTreeParentFreeIndex {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) : Option (Fin (k - 1)) :=
  if hp : hardSphereTreeParent hT i = 0 then
    none
  else
    some (hardSphereFreeIndex (hardSphereTreeParent hT i) hp)
def hardSphereTreeFlatParent {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (q : Fin (k - 1) × Fin 3) : Option (Fin (k - 1) × Fin 3) :=
  (hardSphereTreeParentFreeIndex hT q.1).map (fun p => (p, q.2))
@[instance_reducible]
noncomputable def hardSphereTreeFlatIndexOrder {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    LinearOrder (Fin (k - 1) × Fin 3) := by
  let treeOrd : LinearOrder (Fin (k - 1)) :=
    hardSphereTreeIndexOrder (k := k) T hT
  letI : LinearOrder (Fin (k - 1)) := treeOrd
  letI : LT (Fin (k - 1)) := treeOrd.toLT
  letI : LE (Fin (k - 1)) := treeOrd.toLE
  let lexOrd : LinearOrder ((Fin (k - 1)) ×ₗ (Fin 3)) :=
    @Prod.Lex.instLinearOrder (Fin (k - 1)) (Fin 3) treeOrd inferInstance
  exact @LinearOrder.lift' (Fin (k - 1) × Fin 3)
    ((Fin (k - 1)) ×ₗ (Fin 3)) lexOrd
    (fun q => toLex (q.1, q.2)) (by
      intro q r h
      change toLex (q.1, q.2) = toLex (r.1, r.2) at h
      have h' : (q.1, q.2) = (r.1, r.2) := by
        apply Prod.ext
        · simpa using congrArg (fun p : (Fin (k - 1)) ×ₗ (Fin 3) =>
            (ofLex p).1) h
        · simpa using congrArg (fun p : (Fin (k - 1)) ×ₗ (Fin 3) =>
            (ofLex p).2) h
      exact h')
def hardSphereTreeFlatDifferenceLinearMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    ((Fin (k - 1) × Fin 3) → ℝ) →ₗ[ℝ] ((Fin (k - 1) × Fin 3) → ℝ) :=
  hardSphereParentDifferenceLinearMap (hardSphereTreeFlatParent hT)
def hardSphereCoordinateEquiv (k : Nat) :
    HardSphereConfiguration k 3 ≃ᵐ (Fin (k - 1) × Fin 3 → ℝ) :=
  let e₁ := MeasurableEquiv.piCongrRight
    (fun _ : Fin (k - 1) =>
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
  let e₂ := (MeasurableEquiv.curry (Fin (k - 1)) (Fin 3) ℝ).symm
  e₁.trans e₂
def hardSphereFlatProductBallRegion (n : Nat) :
    Set (Fin n × Fin 3 → ℝ) :=
  {x | ∀ i, (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (fun a => x (i, a)) ∈
    Metric.ball (0 : HSPosition 3) 1}
def hardSphereBlockBallRegion (n : Nat) :
    Set (Fin n → Fin 3 → ℝ) :=
  {x | ∀ i, (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (x i) ∈
    Metric.ball (0 : HSPosition 3) 1}
def hardSphereBlockToPositionEquiv (n : Nat) :
    (Fin n → Fin 3 → ℝ) ≃ᵐ (Fin n → HSPosition 3) :=
  MeasurableEquiv.piCongrRight
    (fun _ : Fin n => MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
def hardSphereSeparatedPairRegion : Set (HSPosition 3 × HSPosition 3) :=
  {p | p.1 ∈ ball (0 : HSPosition 3) 1 ∧
    p.2 ∈ ball (0 : HSPosition 3) 1 ∧
    1 ≤ ‖p.1 - p.2‖}
def hardSpherePairCoordinateEquiv :
    (HSPosition 3 × HSPosition 3) ≃ᵐ (Fin 2 × Fin 3 → ℝ) :=
  (MeasurableEquiv.finTwoArrow (α := HSPosition 3)).symm.trans
    (hardSphereCoordinateEquiv 3)
def hardSphereSeparatedPairFlatRegion : Set (Fin 2 × Fin 3 → ℝ) :=
  hardSphereFlatProductBallRegion 2 ∩
    {x | 1 ≤ ‖(MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
          (fun a => x (0, a)) -
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
          (fun a => x (1, a))‖}
def hardSphereClosePairRegion : Set (HSPosition 3 × HSPosition 3) :=
  {p | p.1 ∈ ball (0 : HSPosition 3) 1 ∧
    p.2 ∈ ball (0 : HSPosition 3) 1 ∧
    ‖p.1 - p.2‖ < 1}
def hardSpherePairParent (q : Fin 2 × Fin 3) : Option (Fin 2 × Fin 3) :=
  if q.1 = 0 then none else some (0, q.2)
@[instance_reducible]
noncomputable def hardSpherePairIndexOrder : LinearOrder (Fin 2 × Fin 3) := by
  let lexOrd : LinearOrder ((Fin 2) ×ₗ (Fin 3)) :=
    @Prod.Lex.instLinearOrder (Fin 2) (Fin 3) inferInstance inferInstance
  exact @LinearOrder.lift' (Fin 2 × Fin 3) ((Fin 2) ×ₗ (Fin 3)) lexOrd
    (fun q => toLex (q.1, q.2)) (by
      intro q r h
      change toLex (q.1, q.2) = toLex (r.1, r.2) at h
      have h' : (q.1, q.2) = (r.1, r.2) := by
        apply Prod.ext
        · simpa using congrArg (fun p : (Fin 2) ×ₗ (Fin 3) => (ofLex p).1) h
        · simpa using congrArg (fun p : (Fin 2) ×ₗ (Fin 3) => (ofLex p).2) h
      exact h')
def hardSpherePairDifferenceLinearMap :
    ((Fin 2 × Fin 3) → ℝ) →ₗ[ℝ] ((Fin 2 × Fin 3) → ℝ) :=
  hardSphereParentDifferenceLinearMap hardSpherePairParent
def hardSphereForkRelativePair {k : Nat} [NeZero k]
    (r : HardSphereConfiguration k 3) (a b c : Fin k) :
    HSPosition 3 × HSPosition 3 :=
  (hardSpherePosition r b - hardSpherePosition r a,
    hardSpherePosition r c - hardSpherePosition r a)
def hardSphereSeparatedPairProductRegion (m : Nat) :
    Set (Fin m → (HSPosition 3 × HSPosition 3)) :=
  {x | ∀ i, x i ∈ hardSphereSeparatedPairRegion}
def hardSphereSeparatedBlockProductRegion (m q : Nat) :
    Set ((Fin m → (HSPosition 3 × HSPosition 3)) ×
      (Fin q → HSPosition 3)) :=
  hardSphereSeparatedPairProductRegion m ×ˢ hardSphereProductBallRegion q
def hardSphereBlockCoordinateEquiv (m q : Nat) :
    (Fin (m * 2 + q) → HSPosition 3) ≃ᵐ
      ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3)) := by
  let eSplit : (Fin (m * 2 + q) → HSPosition 3) ≃ᵐ
      ((Fin (m * 2) → HSPosition 3) × (Fin q → HSPosition 3)) :=
    (MeasurableEquiv.piCongrLeft
      (fun _ : Fin (m * 2 + q) => HSPosition 3)
      (@finSumFinEquiv (m * 2) q)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin (m * 2) ⊕ Fin q => HSPosition 3))
  let eGroup : (Fin (m * 2) → HSPosition 3) ≃ᵐ
      (Fin m × Fin 2 → HSPosition 3) :=
    (MeasurableEquiv.piCongrLeft
      (fun _ : Fin (m * 2) => HSPosition 3)
      (@finProdFinEquiv m 2)).symm
  let ePair : (Fin m × Fin 2 → HSPosition 3) ≃ᵐ
      (Fin m → (HSPosition 3 × HSPosition 3)) :=
    (MeasurableEquiv.curry (Fin m) (Fin 2) (HSPosition 3)).trans
      (MeasurableEquiv.piCongrRight
        (fun _ : Fin m => MeasurableEquiv.finTwoArrow))
  exact eSplit.trans (MeasurableEquiv.prodCongr
    (eGroup.trans ePair)
    (MeasurableEquiv.refl (Fin q → HSPosition 3)))
def hardSphereReindexedBlockCoordinateEquiv
    {n m q : Nat} (e : Fin (m * 2 + q) ≃ Fin n) :
    (Fin n → HSPosition 3) ≃ᵐ
      ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3)) :=
  (MeasurableEquiv.piCongrLeft
      (fun _ : Fin n => HSPosition 3) e).symm.trans
    (hardSphereBlockCoordinateEquiv m q)
def hardSphereTreeFlatDifferenceMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    HardSphereConfiguration k 3 → (Fin (k - 1) × Fin 3 → ℝ) :=
  fun r => hardSphereTreeFlatDifferenceLinearMap hT
    (hardSphereCoordinateEquiv k r)
def hardSphereTreeDifferencePositionMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    HardSphereConfiguration k 3 → (Fin (k - 1) → HSPosition 3) :=
  fun r => hardSphereBlockToPositionEquiv (k - 1)
    ((MeasurableEquiv.curry (Fin (k - 1)) (Fin 3) ℝ)
      (hardSphereTreeFlatDifferenceMap hT r))
end
end HsVirial


