-- Prove2me | Definitions.hex_e8.hex_d4.Def_MayerNBC
-- name    : MayerNBC
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:20:54.455388+00:00
-- url     : https://prove2.me/theorems/e8d471b6-ab4b-5853-9a85-598f1ead3925
-- title:
--   Mayer NBC
-- statement:
--   Definitions and structural lemmas for Mayer NBC, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
set_option autoImplicit true
namespace HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
def connectedEdgeSubsets (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  (graphEdgeFinset G).powerset.filter
    (fun A => (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Connected)
def m (G : SimpleGraph V) : Int :=
  ∑ A ∈ connectedEdgeSubsets G, matroidParitySign A.card
def activeEdge (x : Sym2 V → Bool) (e : Sym2 V) : Prop :=
  e ∈ graphEdgeFinset (completeGraph V) ∧ x e = true
noncomputable def activeEdgeFinset (x : Sym2 V → Bool) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (activeEdge x)
def overlapGraph (x : Sym2 V → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (activeEdgeFinset x : Set (Sym2 V))
noncomputable def bond (x : Sym2 V → Bool) (e : Sym2 V) : Int := by
  classical
  exact if activeEdge x e then -1 else 0
def completeConnectedEdgeSubsets : Finset (Finset (Sym2 V)) :=
  connectedEdgeSubsets (completeGraph V)
def mayerKernel (x : Sym2 V → Bool) : Int :=
  ∑ A ∈ completeConnectedEdgeSubsets,
    ∏ e ∈ A, bond x e
def IsGraphCircuitNBCandidate (G : SimpleGraph V)
    (A : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∃ C : Finset (Sym2 V),
    IsGraphCircuit G C ∧ e ∈ C ∧ (∀ f ∈ C, graphEdgeLE f e) ∧
      ((C.erase e : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ (A : Set (Sym2 V))
def IsGraphCircuitNBCBad (G : SimpleGraph V) (A : Finset (Sym2 V)) : Prop :=
  ∃ e, IsGraphCircuitNBCandidate G A e
def IsExplicitNBCBase (G : SimpleGraph V) (A : Finset (Sym2 V)) : Prop :=
  IsGraphForest G A ∧ IsGraphSpanning G A ∧ ¬IsGraphCircuitNBCBad G A
def IsExplicitNBCTree (G : SimpleGraph V) (A : Finset (Sym2 V)) : Prop :=
  IsGraphForest G A ∧
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Connected ∧
    ¬IsGraphCircuitNBCBad G A
noncomputable def graphNBCBaseSubsets (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (graphEdgeFinset G).powerset.filter (IsExplicitNBCBase G)
noncomputable def graphNBCTreeSubsets (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (graphEdgeFinset G).powerset.filter (IsExplicitNBCTree G)
def NBC (G : SimpleGraph V) : Nat :=
  (graphNBCTreeSubsets G).card
noncomputable def treeUniverse : Finset (Finset (Sym2 V)) := by
  classical
  exact (graphEdgeFinset (completeGraph V)).powerset.filter
    (fun T : Finset (Sym2 V) =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsTree)
def nbcRegion {X : Type*} (active : X → Sym2 V → Bool)
    (T : Finset (Sym2 V)) : Set X :=
  {x | IsExplicitNBCTree (overlapGraph (active x)) T}
def intMagnitude (z : Int) : ℝ≥0∞ := z.natAbs
def absMayerIntegrand {X : Type*} (active : X → Sym2 V → Bool) (x : X) : ℝ≥0∞ :=
  intMagnitude (mayerKernel (active x))
def absClusterCoefficient {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (active : X → Sym2 V → Bool) : ℝ≥0∞ :=
  ((Fintype.card V).factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ x, absMayerIntegrand active x ∂μ
abbrev absBk {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (active : X → Sym2 V → Bool) : ℝ≥0∞ :=
  absClusterCoefficient μ active
abbrev nbcRegionVolume {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (active : X → Sym2 V → Bool)
    (T : Finset (Sym2 V)) : ℝ≥0∞ :=
  μ (nbcRegion active T)
abbrev HSPosition (d : Nat) := EuclideanSpace ℝ (Fin d)
def AnchoredHSConfiguration (k d : Nat) :=
  {r : Fin (k + 1) → HSPosition d // r 0 = 0}
def hardSphereActive {k d : Nat}
    (r : AnchoredHSConfiguration k d) : Sym2 (Fin (k + 1)) → Bool :=
  Sym2.lift ⟨fun i j => decide (‖r.1 i - r.1 j‖ < (1 : ℝ)), by
    intro i j
    change decide (‖r.1 i - r.1 j‖ < (1 : ℝ)) =
      decide (‖r.1 j - r.1 i‖ < (1 : ℝ))
    rw [norm_sub_rev]⟩
end
end HsVirial


