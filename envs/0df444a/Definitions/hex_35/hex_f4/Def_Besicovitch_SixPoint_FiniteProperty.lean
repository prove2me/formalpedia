-- Prove2me | Definitions.hex_35.hex_f4.Def_Besicovitch_SixPoint_FiniteProperty
-- name    : Besicovitch_SixPoint_FiniteProperty
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:52:53.520559+00:00
-- url     : https://prove2.me/theorems/35f4c6bd-e9d4-5045-b02d-74bb55c24506
-- title:
--   Finite Property
-- statement:
--   Definitions and structural lemmas for Finite Property, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FiniteProperty.lean

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Theorems.hex_8c.hex_75.Thm_Besicovitch_SixPointPacking_transport_totalRadius
attribute [local simp] Besicovitch.SixPointPacking.transport_totalRadius


set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
def SixPointFiniteProperty (E : Type*) [PseudoMetricSpace E] (s : ℝ) : Prop :=
  ∀ configuration : SixPointConfiguration E, configuration.IsAdmissibleAt s →
    ∃ packing : SixPointPacking configuration, 0 ≤ packing.score s
variable {E : Type*} [PseudoMetricSpace E]
namespace SixPointPacking
variable {configuration : SixPointConfiguration E} (packing : SixPointPacking configuration)
def HasPositiveRadii : Prop :=
  ∀ i : packing.support, 0 < (packing.radius i : ℝ)
def positiveSupport : Finset SixPointIndex :=
  packing.support.filter fun index ↦
    ∃ hindex : index ∈ packing.support, 0 < (packing.radius ⟨index, hindex⟩ : ℝ)
theorem positiveSupport_subset : packing.positiveSupport ⊆ packing.support := by
  exact Finset.filter_subset _ _
def positiveRestriction
    (hmeets : ∀ color, ∃ label, (color, label) ∈ packing.positiveSupport) :
    SixPointPacking configuration where
  support := packing.positiveSupport
  meets_color := hmeets
  radius i := packing.radius ⟨i, packing.positiveSupport_subset i.2⟩
  same_color_disjoint i j hij hcolor := by
    apply packing.same_color_disjoint
    · intro h
      apply hij
      apply Subtype.ext
      exact congrArg (fun x : packing.support ↦ (x : SixPointIndex)) h
    · exact hcolor
def radiusValue (index : SixPointIndex) : ℝ :=
  if hindex : index ∈ packing.support then packing.radius ⟨index, hindex⟩ else 0
def addIsolated (index : SixPointIndex)
    (habsent : ∀ i ∈ packing.positiveSupport, i.1 ≠ index.1)
    (hmeets : ∀ color, ∃ label, (color, label) ∈ packing.positiveSupport ∪ {index})
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1) :
    SixPointPacking configuration where
  support := packing.positiveSupport ∪ {index}
  meets_color := hmeets
  radius i := if hpositive : (i : SixPointIndex) ∈ packing.positiveSupport then
    packing.radius ⟨i, packing.positiveSupport_subset hpositive⟩
  else ⟨epsilon, hepsilon.le, hepsilon_one⟩
  same_color_disjoint i j hij hcolor := by
    classical
    by_cases hi : (i : SixPointIndex) ∈ packing.positiveSupport
    · by_cases hj : (j : SixPointIndex) ∈ packing.positiveSupport
      · simp only [hi, hj, dite_true]
        apply packing.same_color_disjoint
        · intro h
          apply hij
          apply Subtype.ext
          exact congrArg (fun x : packing.support ↦ (x : SixPointIndex)) h
        · exact hcolor
      · have hjindex : (j : SixPointIndex) = index :=
          Finset.mem_singleton.1 ((Finset.mem_union.1 j.2).resolve_left hj)
        exact (habsent i hi (hcolor.trans (congrArg Prod.fst hjindex))).elim
    · by_cases hj : (j : SixPointIndex) ∈ packing.positiveSupport
      · have hiindex : (i : SixPointIndex) = index :=
          Finset.mem_singleton.1 ((Finset.mem_union.1 i.2).resolve_left hi)
        exact (habsent j hj (hcolor.symm.trans (congrArg Prod.fst hiindex))).elim
      · have hiindex : (i : SixPointIndex) = index :=
          Finset.mem_singleton.1 ((Finset.mem_union.1 i.2).resolve_left hi)
        have hjindex : (j : SixPointIndex) = index :=
          Finset.mem_singleton.1 ((Finset.mem_union.1 j.2).resolve_left hj)
        exact (hij (Subtype.ext (hiindex.trans hjindex.symm))).elim
def twoIsolated (_packing : SixPointPacking configuration)
    (redLabel blueLabel : SixPointLabel) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1) : SixPointPacking configuration where
  support := {(.red, redLabel), (.blue, blueLabel)}
  meets_color color := by
    cases color
    · exact ⟨redLabel, by simp⟩
    · exact ⟨blueLabel, by simp⟩
  radius _ := ⟨epsilon, hepsilon.le, hepsilon_one⟩
  same_color_disjoint i j hij hcolor := by
    have hi := i.2
    have hj := j.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi
    · rcases hj with hj | hj
      · exact (hij (Subtype.ext (hi.trans hj.symm))).elim
      · simp [hi, hj] at hcolor
    · rcases hj with hj | hj
      · simp [hi, hj] at hcolor
      · exact (hij (Subtype.ext (hi.trans hj.symm))).elim
end SixPointPacking
end Besicovitch


