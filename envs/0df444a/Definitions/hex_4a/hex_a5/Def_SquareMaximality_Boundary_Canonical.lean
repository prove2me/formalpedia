-- Prove2me | Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
-- name    : SquareMaximality_Boundary_Canonical
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:27:39.413425+00:00
-- url     : https://prove2.me/theorems/4aa50af0-2f1b-5098-9ae6-007f789e327d
-- title:
--   Canonical
-- statement:
--   Definitions and structural lemmas for Canonical, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Canonical.lean

import Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Theorems.hex_36.hex_9c.Thm_SquareMaximality_Boundary_allInteriorComponents_eq
import Theorems.hex_44.hex_28.Thm_SquareMaximality_Boundary_boundaryVacancies_disjoint_interiorVacancies
import Theorems.hex_be.hex_dc.Thm_SquareMaximality_Boundary_boundaryVacancies_union_interiorVacancies
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_94.hex_60.Thm_SquareMaximality_Boundary_image_encodedVacancies
import Theorems.hex_68.hex_0a.Thm_SquareMaximality_Boundary_interiorComponent_subset_interiorVacancies
import Theorems.hex_36.hex_4a.Thm_SquareMaximality_Boundary_interiorComponents_pairwiseDisjoint
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_77.hex_46.Thm_SquareMaximality_Boundary_mem_interiorComponent
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_21.hex_05.Thm_SquareMaximality_Boundary_ofNatPoint_injective
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Boundary.card_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_interiorComponent
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_runStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
abbrev canonicalVacancies (R S : ℕ) (A : Finset Point) : Finset LatticePoint :=
  encodedVacancies R S A
noncomputable def canonicalInteriorCount (R S : ℕ) (A : Finset Point) : ℕ :=
  Fintype.card (InteriorComponentIndex R S (canonicalVacancies R S A))
noncomputable def canonicalInteriorEquiv (R S : ℕ) (A : Finset Point) :
    InteriorComponentIndex R S (canonicalVacancies R S A) ≃
      Fin (canonicalInteriorCount R S A) :=
  Fintype.equivFin _
noncomputable def canonicalBoundary (R S : ℕ) (A : Finset Point) : Finset Point :=
  (boundaryVacancies R S (canonicalVacancies R S A)).image ofNatPoint
noncomputable def canonicalInterior (R S : ℕ) (A : Finset Point)
    (i : Fin (canonicalInteriorCount R S A)) : Finset Point :=
  (interiorComponent R S (canonicalVacancies R S A)
    ((canonicalInteriorEquiv R S A).symm i)).image ofNatPoint
theorem canonicalBoundary_disjoint_interiorUnion (R S : ℕ) (A : Finset Point) :
    Disjoint (canonicalBoundary R S A)
      (Finset.univ.biUnion (canonicalInterior R S A)) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpB hpI
  rcases Finset.mem_image.mp hpB with ⟨z, hzB, hzp⟩
  rcases Finset.mem_biUnion.mp hpI with ⟨i, _, hpi⟩
  rcases Finset.mem_image.mp hpi with ⟨w, hwI, hwp⟩
  have hzw : z = w := ofNatPoint_injective (hzp.trans hwp.symm)
  subst w
  have hzInterior := interiorComponent_subset_interiorVacancies R S
    (canonicalVacancies R S A) ((canonicalInteriorEquiv R S A).symm i) hwI
  exact Finset.disjoint_left.mp
    (boundaryVacancies_disjoint_interiorVacancies R S (canonicalVacancies R S A))
    hzB hzInterior
theorem canonicalInterior_pairwise (R S : ℕ) (A : Finset Point) :
    ((Finset.univ : Finset (Fin (canonicalInteriorCount R S A))) :
      Set (Fin (canonicalInteriorCount R S A))).PairwiseDisjoint
        (canonicalInterior R S A) := by
  classical
  intro i _ j _ hij
  change Disjoint (canonicalInterior R S A i) (canonicalInterior R S A j)
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rcases Finset.mem_image.mp hpi with ⟨z, hzi, hzp⟩
  rcases Finset.mem_image.mp hpj with ⟨w, hwj, hwp⟩
  have hzw : z = w := ofNatPoint_injective (hzp.trans hwp.symm)
  subst w
  have hindex : (canonicalInteriorEquiv R S A).symm i ≠
      (canonicalInteriorEquiv R S A).symm j := by
    intro h
    apply hij
    exact (canonicalInteriorEquiv R S A).symm.injective h
  exact Finset.disjoint_left.mp
    (interiorComponents_pairwiseDisjoint R S (canonicalVacancies R S A) hindex)
    hzi hwj
theorem canonicalInteriorUnion_eq (R S : ℕ) (A : Finset Point) :
    Finset.univ.biUnion (canonicalInterior R S A) =
      (interiorVacancies R S (canonicalVacancies R S A)).image ofNatPoint := by
  classical
  ext p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
    rcases Finset.mem_image.mp hpi with ⟨z, hzi, rfl⟩
    exact Finset.mem_image.mpr ⟨z,
      interiorComponent_subset_interiorVacancies R S
        (canonicalVacancies R S A) ((canonicalInteriorEquiv R S A).symm i) hzi,
      rfl⟩
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨z, hzI, rfl⟩
    rw [← allInteriorComponents_eq R S (canonicalVacancies R S A)] at hzI
    rcases Finset.mem_biUnion.mp hzI with ⟨c, _, hzc⟩
    let i := canonicalInteriorEquiv R S A c
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨z, ?_, rfl⟩
    simpa [i] using hzc
theorem canonical_partition (R S : ℕ) (A : Finset Point) :
    rectangle 0 0 (R + 1) (S + 1) \ A =
      canonicalBoundary R S A ∪
        Finset.univ.biUnion (canonicalInterior R S A) := by
  classical
  rw [← image_encodedVacancies R S A, canonicalInteriorUnion_eq, canonicalBoundary]
  rw [← Finset.image_union]
  exact congrArg (Finset.image ofNatPoint)
    (boundaryVacancies_union_interiorVacancies R S (canonicalVacancies R S A)).symm
structure CanonicalFactorEstimates (κ : ℝ) (A : Finset Point) (R S : ℕ) : Prop where
  componentProduct :
    Real.log (tau A : ℝ) - Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
      (Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          canonicalBoundary R S A) : ℝ) -
        Real.log (tauRect (R + 1) (S + 1) : ℝ)) +
      ∑ i, (Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          canonicalInterior R S A i) : ℝ) -
        Real.log (tauRect (R + 1) (S + 1) : ℝ))
  boundaryFactor :
    Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
        canonicalBoundary R S A) : ℝ) -
      Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
        -κ * (canonicalBoundary R S A).card
  interiorFactor : ∀ i,
    Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
        canonicalInterior R S A i) : ℝ) -
      Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
        -κ * (canonicalInterior R S A i).card
namespace CanonicalFactorEstimates
variable {κ : ℝ} {A : Finset Point} {R S : ℕ}
noncomputable def toHullFactorData
    (d : CanonicalFactorEstimates κ A R S) :
    HullFactorData κ A (R + 1) (S + 1) where
  componentCount := canonicalInteriorCount R S A
  boundary := canonicalBoundary R S A
  interior := canonicalInterior R S A
  partition := canonical_partition R S A
  boundary_disjoint := canonicalBoundary_disjoint_interiorUnion R S A
  interior_pairwise := canonicalInterior_pairwise R S A
  componentProduct := d.componentProduct
  boundaryFactor := d.boundaryFactor
  interiorFactor := d.interiorFactor
end CanonicalFactorEstimates
def CanonicalHullInputs (κ : ℝ) : Prop :=
  ∀ {A : Finset Point} {R S : ℕ},
    1 ≤ R → 1 ≤ S →
      (inducedGrid A).Connected → IsRectHull A 0 0 (R + 1) (S + 1) →
      Nonempty (CanonicalFactorEstimates κ A R S)
end Boundary
end SquareMaximality


