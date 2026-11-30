-- Prove2me | Definitions.hex_ad.hex_08.Def_HardSphereTree
-- name    : HardSphereTree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:26:35.393338+00:00
-- url     : https://prove2.me/theorems/ad0873d9-dbd1-5045-a8ed-d35f2eac07b3
-- title:
--   Hard Sphere Tree
-- statement:
--   Definitions and structural lemmas for Hard Sphere Tree, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
def hardSphereTreeGraph {k : Nat}
    (T : Finset (Sym2 (Fin k))) : SimpleGraph (Fin k) :=
  SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
lemma hardSphereTreeGraph_isTree {k : Nat}
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    (hardSphereTreeGraph T).IsTree := by
  classical
  exact (Finset.mem_filter.mp hT).2
lemma hardSphereTree_parent_exists {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) :
    ∃ p : Fin k,
      p ≠ hardSphereFreeParticleIndex i ∧
      (hardSphereTreeGraph T).Adj p (hardSphereFreeParticleIndex i) ∧
    (hardSphereTreeGraph T).dist 0 p + 1 =
        (hardSphereTreeGraph T).dist 0 (hardSphereFreeParticleIndex i) := by
  classical
  let G := hardSphereTreeGraph T
  let v := hardSphereFreeParticleIndex i
  have hv : v ≠ 0 := by
    intro h
    have hv' := congrArg Fin.val h
    simp [v, hardSphereFreeParticleIndex] at hv'
  have htree : G.IsTree := hardSphereTreeGraph_isTree hT
  obtain ⟨p, hp, hplen⟩ := htree.connected.exists_path_of_dist 0 v
  have hpos : 0 < p.length := by
    rw [hplen]
    exact htree.connected.pos_dist_of_ne hv.symm
  have hpnonempty : ¬p.Nil := by
    intro hnil
    have : p.length = 0 := Walk.Nil.length_eq_zero hnil
    omega
  refine ⟨p.penultimate, ?_, p.adj_penultimate hpnonempty, ?_⟩
  · intro heq
    exact (p.adj_penultimate hpnonempty).ne heq
  have hsub : p.dropLast.IsSubwalk p := by
    exact Walk.isSubwalk_take p (p.length - 1)
  have hlast : p.dropLast.length = G.dist 0 p.penultimate := by
    exact length_eq_dist_of_subwalk hplen hsub
  have hdrop : p.dropLast.length + 1 = G.dist 0 v := by
    calc
      p.dropLast.length + 1 = p.length := p.length_dropLast_add_one hpnonempty
      _ = G.dist 0 v := hplen
  rw [hlast] at hdrop
  simpa using hdrop
noncomputable def hardSphereTreeParent {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) : Fin k :=
  (hardSphereTree_parent_exists hT i).choose
@[instance_reducible]
noncomputable def hardSphereTreeIndexOrder {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) (_hT : T ∈ treeUniverse (V := Fin k)) :
    LinearOrder (Fin (k - 1)) :=
  LinearOrder.lift'
    (fun i => toLex ((hardSphereTreeGraph T).dist 0
      (hardSphereFreeParticleIndex i), hardSphereFreeParticleIndex i)) (by
        intro i j h
        have h' : hardSphereFreeParticleIndex i =
            hardSphereFreeParticleIndex j := by
          simpa using congrArg (fun p : Nat ×ₗ Fin k => (ofLex p).2) h
        apply Fin.ext
        have hv := congrArg Fin.val h'
        simp [hardSphereFreeParticleIndex] at hv
        omega)
def hardSphereTreeDifference {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (r : HardSphereConfiguration k 3) (i : Fin (k - 1)) : HSPosition 3 :=
  hardSpherePosition r (hardSphereFreeParticleIndex i) -
    hardSpherePosition r (hardSphereTreeParent hT i)
def hardSphereTreeDifferenceRegion {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    Set (HardSphereConfiguration k 3) :=
  {r | ∀ i, hardSphereTreeDifference hT r i ∈ ball 0 1}
def hardSphereScalarShear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent child : ι) (hpc : parent ≠ child) : (ι → ℝ) → (ι → ℝ) :=
  Matrix.toLin'
    (Matrix.TransvectionStruct.toMatrix
      { i := child, j := parent, hij := hpc.symm, c := (-1 : ℝ) })
end
end HsVirial


