-- Prove2me | Definitions.hex_b4.hex_49.Def_CVQKD_Purification_FiniteConvexity
-- name    : CVQKD_Purification_FiniteConvexity
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:11.177141+00:00
-- url     : https://prove2.me/theorems/b449d6ac-1058-58cc-9cf1-1f6ed0c9bb08
-- title:
--   CVQKD definitions for Purification / FiniteConvexity
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.FiniteConvexity` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The finite-dimensional compact convex-hull interface needed to choose one finite ensemble in the space of channels, rather than separately for states. Specifically, it provides `barycenter`, `barycenter_mem_convexHull`, `continuous_barycenter`, `continuous_integral_eq_finite_average`, `convexHull_eq_finite_barycenters`, `isCompact_convexHull_finiteDimensional` (6 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.FiniteConvexity` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/FiniteConvexity.lean#L16-L103

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The finite-dimensional compact convex-hull interface needed to choose one
finite ensemble in the space of channels, rather than separately for states. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open Set MeasureTheory
namespace CVQKD.Purification
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def barycenter (s : Set E) (m : ℕ)
    (q : (Fin m → s) × stdSimplex ℝ (Fin m)) : E :=
  ∑ i, q.2.val i • (q.1 i).val

omit [FiniteDimensional ℝ E] in
theorem continuous_barycenter (s : Set E) (m : ℕ) : Continuous (barycenter s m) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i |>.comp (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_subtype_val.comp (continuous_apply i |>.comp continuous_fst))

omit [FiniteDimensional ℝ E] in
theorem barycenter_mem_convexHull (s : Set E) (m : ℕ)
    (q : (Fin m → s) × stdSimplex ℝ (Fin m)) : barycenter s m q ∈ convexHull ℝ s :=
  mem_convexHull_of_exists_fintype q.2.val (fun i => (q.1 i).val)
    q.2.property.1 q.2.property.2 (fun i => (q.1 i).property) rfl

theorem convexHull_eq_finite_barycenters (s : Set E) :
    convexHull ℝ s = ⋃ m : Fin (Module.finrank ℝ E + 2), range (barycenter s m.val) := by
  classical
  ext x
  constructor
  · intro hx
    let t := Caratheodory.minCardFinsetOfMemConvexHull hx
    have ht : (↑t : Set E) ⊆ s := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
    have hx' : x ∈ convexHull ℝ (↑t : Set E) := Caratheodory.mem_minCardFinsetOfMemConvexHull hx
    have hind : AffineIndependent ℝ ((↑) : t → E) :=
      Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
    have hcard : Fintype.card t < Module.finrank ℝ E + 2 :=
      lt_of_le_of_lt (hind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)) (Nat.lt_succ_self _)
    rw [Finset.convexHull_eq] at hx'
    rcases hx' with ⟨w, hw, hw1, hwx⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwx
    let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
    let q : (Fin (Fintype.card t) → s) × stdSimplex ℝ (Fin (Fintype.card t)) :=
      (fun i => ⟨(e i).val, ht (e i).property⟩,
        ⟨fun i => w (e i).val, fun i => hw _ (e i).property, by
          calc
            _ = ∑ i : t, w i.val := e.sum_comp (fun i : t => w i.val)
            _ = 1 := by rw [Finset.sum_coe_sort]; exact hw1⟩)
    refine mem_iUnion.mpr ⟨⟨Fintype.card t, hcard⟩, ⟨q, ?_⟩⟩
    change (∑ i, w (e i).val • (e i).val) = x
    calc
      _ = ∑ i : t, w i.val • i.val := e.sum_comp (fun i : t => w i.val • i.val)
      _ = x := (t.sum_coe_sort (fun i : E => w i • i)).trans hwx
  · intro hx
    rcases mem_iUnion.mp hx with ⟨m, q, rfl⟩
    exact barycenter_mem_convexHull s m.val q

theorem isCompact_convexHull_finiteDimensional {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  rw [convexHull_eq_finite_barycenters]
  apply isCompact_iUnion
  intro m
  let : CompactSpace (stdSimplex ℝ (Fin m.val)) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  exact isCompact_range (continuous_barycenter s m.val)

/-- One finite ensemble reproduces an integral in a finite-dimensional target
space. Applying this to channel coefficients makes the ensemble uniform in
the later input operator and its retained extension. -/
theorem continuous_integral_eq_finite_average {G : Type*} [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (f : G → E) (hf : Continuous f) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (g : Fin m → G) (p : Fin m → ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∫ u, f u ∂μ) = ∑ j, p j • f (g j) := by
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hx : (∫ u, f u ∂μ) ∈ convexHull ℝ (range f) :=
    (convex_convexHull ℝ (range f)).integral_mem
      (isCompact_convexHull_finiteDimensional (isCompact_range hf)).isClosed
      (Filter.Eventually.of_forall fun u => subset_convexHull ℝ (range f) (mem_range_self u)) hfi
  rw [convexHull_eq_finite_barycenters] at hx
  rcases mem_iUnion.mp hx with ⟨m, q, hq⟩
  have hm : 0 < m.val := by
    by_contra h
    have hm0 : m.val = 0 := Nat.eq_zero_of_not_pos h
    have hp := q.2.property.2
    have : IsEmpty (Fin m.val) := by rw [hm0]; infer_instance
    simp at hp
  refine ⟨m.val, hm, (fun j => Classical.choose (q.1 j).property), q.2.val,
    q.2.property.1, q.2.property.2, ?_⟩
  rw [← hq]
  apply Finset.sum_congr rfl
  intro j _
  rw [Classical.choose_spec (q.1 j).property]

end CVQKD.Purification


