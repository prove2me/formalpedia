-- Prove2me | solution 1 for Besicovitch.exists_rectifiable_pure_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:10.026775+00:00
-- url     : https://prove2.me/submissions/dd67877b-cd08-4e2d-9fa8-cd3f25890ec0

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Order.IsLUB
public import Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition
public import Theorems.hex_f9.hex_04.Thm_Besicovitch_IsCountablyOneRectifiable_exists_measurable_cover
public import Theorems.hex_b3.hex_72.Thm_Besicovitch_IsCountablyOneRectifiable_mono
public import Theorems.hex_db.hex_de.Thm_Besicovitch_IsCountablyOneRectifiable_union
public import Theorems.hex_6a.hex_d2.Thm_Besicovitch_IsPurelyOneUnrectifiable_mono
public import Theorems.hex_d1.hex_76.Thm_Besicovitch_isCountablyOneRectifiable_empty
public import Theorems.hex_89.hex_8c.Thm_Besicovitch_isCountablyOneRectifiable_iUnion
attribute [local simp] Besicovitch.isCountablyOneRectifiable_empty



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution [Nonempty X] {s : Set X}
    (hs : MeasurableSet s) (hfinite : μH[1] s < ∞) :
    ∃ r p : Set X,
      MeasurableSet r ∧ MeasurableSet p ∧ r ⊆ s ∧ p = s \ r ∧
        IsCountablyOneRectifiable r ∧ IsPurelyOneUnrectifiable p := by
  let candidates : Set (Set X) :=
    {t | MeasurableSet t ∧ t ⊆ s ∧ IsCountablyOneRectifiable t}
  let masses : Set ℝ := {a | ∃ t ∈ candidates, a = (μH[1] t).toReal}
  have candidates_empty : (∅ : Set X) ∈ candidates := by
    exact ⟨MeasurableSet.empty, empty_subset s, isCountablyOneRectifiable_empty⟩
  have masses_nonempty : masses.Nonempty := by
    exact ⟨0, ∅, candidates_empty, by simp⟩
  have masses_bddAbove : BddAbove masses := by
    refine ⟨(μH[1] s).toReal, ?_⟩
    rintro a ⟨t, ht, rfl⟩
    exact ENNReal.toReal_mono (ne_of_lt hfinite) (measure_mono ht.2.1)
  obtain ⟨u, -, hu_tendsto, hu_mem⟩ :=
    exists_seq_tendsto_sSup masses_nonempty masses_bddAbove
  choose pieces hpieces hu_eq using hu_mem
  have pieces_candidate (n : ℕ) : pieces n ∈ candidates := hpieces n
  let r : Set X := ⋃ n, pieces n
  have r_measurable : MeasurableSet r := by
    exact MeasurableSet.iUnion fun n ↦ (pieces_candidate n).1
  have r_subset : r ⊆ s := by
    exact iUnion_subset fun n ↦ (pieces_candidate n).2.1
  have r_rectifiable : IsCountablyOneRectifiable r := by
    exact isCountablyOneRectifiable_iUnion fun n ↦ (pieces_candidate n).2.2
  have r_finite : μH[1] r ≠ ∞ := by
    exact ne_of_lt ((measure_mono r_subset).trans_lt hfinite)
  have r_mass_mem : (μH[1] r).toReal ∈ masses := by
    exact ⟨r, ⟨r_measurable, r_subset, r_rectifiable⟩, rfl⟩
  have supremum_eq : sSup masses = (μH[1] r).toReal := by
    apply le_antisymm
    · apply le_of_tendsto hu_tendsto
      filter_upwards [] with n
      rw [hu_eq n]
      exact ENNReal.toReal_mono r_finite (measure_mono (subset_iUnion pieces n))
    · exact le_csSup masses_bddAbove r_mass_mem
  let p : Set X := s \ r
  have p_measurable : MeasurableSet p := hs.diff r_measurable
  have p_pure : IsPurelyOneUnrectifiable p := by
    intro t ht
    obtain ⟨cover, cover_measurable, cover_rectifiable, ht_null⟩ := ht.exists_measurable_cover
    have p_inter_cover_rectifiable : IsCountablyOneRectifiable (p ∩ cover) :=
      cover_rectifiable.mono inter_subset_right
    have p_inter_cover_subset : p ∩ cover ⊆ s := by
      intro x hx
      exact hx.1.1
    have union_candidate : r ∪ (p ∩ cover) ∈ candidates := by
      refine ⟨r_measurable.union (p_measurable.inter cover_measurable), ?_,
        r_rectifiable.union p_inter_cover_rectifiable⟩
      exact union_subset r_subset p_inter_cover_subset
    have union_mass_le : (μH[1] (r ∪ (p ∩ cover))).toReal ≤ (μH[1] r).toReal := by
      rw [← supremum_eq]
      exact le_csSup masses_bddAbove ⟨_, union_candidate, rfl⟩
    have p_inter_cover_finite : μH[1] (p ∩ cover) ≠ ∞ := by
      exact ne_of_lt ((measure_mono p_inter_cover_subset).trans_lt hfinite)
    have disjoint_parts : Disjoint r (p ∩ cover) := by
      rw [disjoint_left]
      intro x hxr hxp
      exact hxp.1.2 hxr
    have p_inter_cover_null : μH[1] (p ∩ cover) = 0 := by
      rw [measure_union disjoint_parts (p_measurable.inter cover_measurable),
        ENNReal.toReal_add r_finite p_inter_cover_finite] at union_mass_le
      have : (μH[1] (p ∩ cover)).toReal = 0 := by
        linarith [ENNReal.toReal_nonneg (a := μH[1] (p ∩ cover))]
      exact ((ENNReal.toReal_eq_zero_iff _).mp this).resolve_right p_inter_cover_finite
    apply measure_mono_null ?_ (measure_union_null p_inter_cover_null ht_null)
    intro x hx
    by_cases hxc : x ∈ cover
    · exact Or.inl ⟨hx.1, hxc⟩
    · exact Or.inr ⟨hx.2, hxc⟩
  exact ⟨r, p, r_measurable, p_measurable, r_subset, rfl, r_rectifiable, p_pure⟩
end Besicovitch
