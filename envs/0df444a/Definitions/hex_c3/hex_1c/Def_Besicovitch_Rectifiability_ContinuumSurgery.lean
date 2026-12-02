-- Prove2me | Definitions.hex_c3.hex_1c.Def_Besicovitch_Rectifiability_ContinuumSurgery
-- name    : Besicovitch_Rectifiability_ContinuumSurgery
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:12:29.279143+00:00
-- url     : https://prove2.me/theorems/c31cdc15-265f-5849-ad95-0b89638ede0c
-- title:
--   Continuum Surgery
-- statement:
--   Definitions and structural lemmas for Continuum Surgery, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ContinuumSurgery.lean

module
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Convex.Hull
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
public import Mathlib.Topology.MetricSpace.Closeds
public import Theorems.hex_c2.hex_12.Thm_Besicovitch_exists_isClopen_between_connectedComponent
public import Theorems.hex_e1.hex_75.Thm_Besicovitch_isCompact_closure_convexHull
public import Theorems.hex_43.hex_99.Thm_Besicovitch_isCompact_connectedComponentIn

set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
def brokenSegment (a c b : E) : Set E :=
  segment ℝ a c ∪ segment ℝ c b
def IsOneHoleSurgery (K U : Set E)
    (x y : E) (epsilon : ℝ)
    (D bridge : Set E) : Prop :=
  IsCompact D ∧ IsConnected D ∧ x ∈ D ∧ y ∈ D ∧
    Metric.ediam D = Metric.ediam K ∧ D ⊆ convexHull ℝ K ∧
    D \ U ⊆ K \ U ∧ D ∩ U ⊆ bridge ∧
    bridge ⊆ D ∧ IsCompact bridge ∧ IsPreconnected bridge ∧
    bridge ⊆ closure U ∧
    (bridge.Nonempty → (D ∩ (bridge \ U)).Nonempty) ∧
    μH[1] bridge < Metric.ediam U + ENNReal.ofReal epsilon
omit [MeasurableSpace E] [BorelSpace E] in
theorem isCompact_brokenSegment (a c b : E) :
    IsCompact (brokenSegment a c b) := by
  have hsegment (u v : E) : IsCompact (segment ℝ u v) := by
    rw [← affineSegment_eq_segment]
    exact isCompact_Icc.image (by fun_prop)
  exact (hsegment a c).union (hsegment c b)
omit [MeasurableSpace E] [BorelSpace E] in
theorem isConnected_brokenSegment (a c b : E) :
    IsConnected (brokenSegment a c b) := by
  refine ⟨⟨c, Or.inl (right_mem_segment ℝ a c)⟩, ?_⟩
  exact IsPreconnected.union c (right_mem_segment ℝ a c) (left_mem_segment ℝ c b)
    (convex_segment a c).isPreconnected (convex_segment c b).isPreconnected
omit [MeasurableSpace E] [BorelSpace E] in
theorem brokenSegment_subset_convexHull
    {K : Set E}
    {a c b : E}
    (ha : a ∈ K) (hc : c ∈ K) (hb : b ∈ K) :
    brokenSegment a c b ⊆ convexHull ℝ K := by
  exact union_subset (segment_subset_convexHull ha hc) (segment_subset_convexHull hc hb)
omit [MeasurableSpace E] [BorelSpace E] in
theorem brokenSegment_sdiff_subset_endpoints
    {U : Set E} (hUopen : IsOpen U)
    (hUconvex : Convex ℝ U) {a c b : E}
    (ha : a ∈ closure U) (hc : c ∈ U)
    (hb : b ∈ closure U) : brokenSegment a c b \ U ⊆ {a, b} := by
  have hcinterior : c ∈ interior U := by rwa [hUopen.interior_eq]
  have hac : openSegment ℝ a c ⊆ U := by
    simpa only [hUopen.interior_eq] using
      hUconvex.openSegment_closure_interior_subset_interior ha hcinterior
  have hcb : openSegment ℝ c b ⊆ U := by
    simpa only [hUopen.interior_eq] using
      hUconvex.openSegment_interior_closure_subset_interior hcinterior hb
  rintro z ⟨hz, hzU⟩
  rcases hz with hz | hz
  · rw [← insert_endpoints_openSegment] at hz
    rcases hz with rfl | rfl | hz
    · exact mem_insert _ _
    · exact (hzU hc).elim
    · exact (hzU (hac hz)).elim
  · rw [← insert_endpoints_openSegment] at hz
    rcases hz with rfl | rfl | hz
    · exact (hzU hc).elim
    · exact mem_insert_iff.mpr (Or.inr (mem_singleton _))
    · exact (hzU (hcb hz)).elim
theorem hausdorffMeasure_brokenSegment_lt
    {U : Set E} (hUbounded : IsBounded U)
    {a c b : E}
    (ha : a ∈ closure U) (hb : b ∈ closure U) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hac : dist a c < epsilon / 2) :
    μH[1] (brokenSegment a c b) < Metric.ediam U + ENNReal.ofReal epsilon := by
  have hab : dist a b ≤ Metric.diam U := by
    rw [← Metric.diam_closure]
    exact Metric.dist_le_diam_of_mem hUbounded.closure ha hb
  have hdist : dist a c + dist c b < Metric.diam U + epsilon := by
    calc
      dist a c + dist c b ≤ dist a c + (dist c a + dist a b) := by
        gcongr
        exact dist_triangle _ _ _
      _ = 2 * dist a c + dist a b := by rw [dist_comm c a]; ring
      _ < epsilon + dist a b := by linarith
      _ ≤ epsilon + Metric.diam U := by gcongr
      _ = Metric.diam U + epsilon := add_comm _ _
  calc
    μH[1] (brokenSegment a c b) ≤ μH[1] (segment ℝ a c) + μH[1] (segment ℝ c b) :=
      measure_union_le _ _
    _ = ENNReal.ofReal (dist a c + dist c b) := by
      rw [hausdorffMeasure_segment, hausdorffMeasure_segment, edist_dist, edist_dist,
        ENNReal.ofReal_add dist_nonneg dist_nonneg]
    _ < ENNReal.ofReal (Metric.diam U + epsilon) := by
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hdist
    _ = Metric.ediam U + ENNReal.ofReal epsilon := by
      rw [ENNReal.ofReal_add Metric.diam_nonneg hepsilon.le, Metric.diam,
        ENNReal.ofReal_toReal hUbounded.ediam_ne_top]
omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem connectedComponentIn_inter_closure_inter_of_not_mem
    {K U : Set E} (hKcompact : IsCompact K) (hKconnected : IsConnected K)
    (hU : IsOpen U) {x y : E}
    (hxK : x ∈ K) (hxU : x ∉ U) (hyK : y ∈ K)
    (hycomponent : y ∉ connectedComponentIn (K \ U) x) :
    (connectedComponentIn (K \ U) x ∩ closure (K ∩ U)).Nonempty := by
  classical
  by_contra hnonempty
  have hinter : connectedComponentIn (K \ U) x ∩ closure (K ∩ U) = ∅ :=
    not_nonempty_iff_eq_empty.mp hnonempty
  let S := K \ U
  have hScompact : IsCompact S := hKcompact.inter_right hU.isClosed_compl
  have hxS : x ∈ S := ⟨hxK, hxU⟩
  let xS : S := ⟨x, hxS⟩
  let O : Set E := (closure (K ∩ U))ᶜ ∩ {y}ᶜ
  have hOopen : IsOpen O := isOpen_compl_iff.mpr isClosed_closure |>.inter isOpen_compl_singleton
  have hcomponent_O : connectedComponent xS ⊆ ((↑) ⁻¹' O : Set S) := by
    intro z hz
    have hzcomponent : (z : E) ∈ connectedComponentIn S x := by
      rw [connectedComponentIn_eq_image hxS]
      exact ⟨z, hz, rfl⟩
    have hzclosure : (z : E) ∉ closure (K ∩ U) := by
      intro hz
      have : (z : E) ∈
          connectedComponentIn (K \ U) x ∩ closure (K ∩ U) :=
        ⟨hzcomponent, hz⟩
      rw [hinter] at this
      exact this
    have hzy : (z : E) ≠ y := by
      intro hzy
      apply hycomponent
      simpa [S, hzy] using hzcomponent
    exact ⟨hzclosure, hzy⟩
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hScompact
  obtain ⟨H, hHclopen, hcomponent_H, hH_O⟩ :=
    exists_isClopen_between_connectedComponent
      (hOopen.preimage continuous_subtype_val) hcomponent_O
  let Hambient : Set E := Subtype.val '' H
  have hHambient_compact : IsCompact Hambient :=
    hHclopen.isClosed.isCompact.image continuous_subtype_val
  have hHambient_O : Hambient ⊆ O := by
    rintro z ⟨w, hwH, rfl⟩
    exact hH_O hwH
  have hHambient_clopen_in_K : IsClopen ((↑) ⁻¹' Hambient : Set K) := by
    constructor
    · exact hHambient_compact.isClosed.preimage continuous_subtype_val
    · rcases isOpen_induced_iff.mp hHclopen.isOpen with ⟨V, hVopen, hpreimage⟩
      apply isOpen_induced_iff.mpr
      refine ⟨V ∩ O, hVopen.inter hOopen, ?_⟩
      ext z
      constructor
      · rintro ⟨hzV, hzO⟩
        have hzU : (z : E) ∉ U := by
          intro hzU
          exact hzO.1 (subset_closure ⟨z.property, hzU⟩)
        let w : S := ⟨z, z.property, hzU⟩
        have hwH : w ∈ H := by
          rw [← hpreimage]
          exact hzV
        exact ⟨w, hwH, rfl⟩
      · rintro ⟨w, hwH, hwz⟩
        have hwV : (w : E) ∈ V := by
          change w ∈ Subtype.val ⁻¹' V
          rw [hpreimage]
          exact hwH
        have hw : (w : E) ∈ V ∩ O :=
          ⟨hwV, hHambient_O ⟨w, hwH, rfl⟩⟩
        change (z : E) ∈ V ∩ O
        exact hwz ▸ hw
  let xK : K := ⟨x, hxK⟩
  have hxHambient : xK ∈ ((↑) ⁻¹' Hambient : Set K) := by
    refine ⟨xS, hcomponent_H ?_, rfl⟩
    exact mem_connectedComponent
  let yK : K := ⟨y, hyK⟩
  have hyHambient : yK ∉ ((↑) ⁻¹' Hambient : Set K) := by
    intro hyH
    exact (hHambient_O hyH).2 rfl
  letI : PreconnectedSpace K := Subtype.preconnectedSpace hKconnected.isPreconnected
  exact hyHambient (isPreconnected_univ.subset_isClopen hHambient_clopen_in_K
    ⟨xK, mem_univ _, hxHambient⟩ <| mem_univ yK)
theorem isOneHoleSurgery_of_connected_subset
    {K U A : Set E}
    {x y : E}
    (hxy : edist x y = Metric.ediam K) (hAcompact : IsCompact A)
    (hAconnected : IsConnected A) (hxA : x ∈ A) (hyA : y ∈ A)
    (hAKU : A ⊆ K \ U) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    IsOneHoleSurgery K U x y epsilon A ∅ := by
  have hAconvexHull : A ⊆ convexHull ℝ K :=
    hAKU.trans <| (inter_subset_left.trans <| subset_convexHull ℝ K)
  have hediam : Metric.ediam A = Metric.ediam K := by
    apply le_antisymm (Metric.ediam_mono hAconvexHull |>.trans_eq (convexHull_ediam K))
    rw [← hxy]
    exact Metric.edist_le_ediam_of_mem hxA hyA
  refine ⟨hAcompact, hAconnected, hxA, hyA, hediam, hAconvexHull,
    ?_, ?_, empty_subset _, isCompact_empty, isPreconnected_empty, empty_subset _, ?_, ?_⟩
  · exact fun _ hz ↦ hAKU hz.1
  · rintro z ⟨hzA, hzU⟩
    exact ((hAKU hzA).2 hzU).elim
  · simp
  · rw [measure_empty]
    positivity
theorem isOneHoleSurgery_of_component_union_bridge
    {K U A bridge : Set E}
    {x y q : E} {epsilon : ℝ}
    (hxy : edist x y = Metric.ediam K)
    (hAcompact : IsCompact A) (hAconnected : IsConnected A) (hyA : y ∈ A)
    (hqA : q ∈ A) (hAKU : A ⊆ K \ U) (hbridgeCompact : IsCompact bridge)
    (hbridgeConnected : IsConnected bridge) (hxbridge : x ∈ bridge) (hqbridge : q ∈ bridge)
    (hbridgeHull : bridge ⊆ convexHull ℝ K) (hbridgeClosure : bridge ⊆ closure U)
    (hbridgeSdiff : bridge \ U ⊆ K \ U)
    (hbridgeMeasure : μH[1] bridge < Metric.ediam U + ENNReal.ofReal epsilon) :
    IsOneHoleSurgery K U x y epsilon (A ∪ bridge) bridge := by
  have hconnected : IsConnected (A ∪ bridge) :=
    IsConnected.union ⟨q, hqA, hqbridge⟩ hAconnected hbridgeConnected
  have hsubset : A ∪ bridge ⊆ convexHull ℝ K :=
    union_subset (hAKU.trans <| inter_subset_left.trans <| subset_convexHull ℝ K) hbridgeHull
  have hediam : Metric.ediam (A ∪ bridge) = Metric.ediam K := by
    apply le_antisymm (Metric.ediam_mono hsubset |>.trans_eq (convexHull_ediam K))
    rw [← hxy]
    exact Metric.edist_le_ediam_of_mem (Or.inr hxbridge) (Or.inl hyA)
  refine ⟨hAcompact.union hbridgeCompact, hconnected, Or.inr hxbridge, Or.inl hyA,
    hediam, hsubset, ?_, ?_, ?_, hbridgeCompact, hbridgeConnected.2, hbridgeClosure,
    fun _ ↦ ⟨q, Or.inl hqA, hqbridge, (hAKU hqA).2⟩, hbridgeMeasure⟩
  · rintro z ⟨hzA | hzbridge, hzU⟩
    · exact hAKU hzA
    · exact hbridgeSdiff ⟨hzbridge, hzU⟩
  · rintro z ⟨hzA | hzbridge, hzU⟩
    · exact (hAKU hzA).2 hzU |>.elim
    · exact hzbridge
  · exact fun _ hz ↦ Or.inr hz
theorem isOneHoleSurgery_of_two_components
    {K U A B bridge : Set E}
    {x y a b : E} {epsilon : ℝ}
    (hxy : edist x y = Metric.ediam K)
    (hAcompact : IsCompact A) (hAconnected : IsConnected A) (hxA : x ∈ A) (haA : a ∈ A)
    (hBcompact : IsCompact B) (hBconnected : IsConnected B) (hyB : y ∈ B) (hbB : b ∈ B)
    (hAKU : A ⊆ K \ U) (hBKU : B ⊆ K \ U) (hbridgeCompact : IsCompact bridge)
    (hbridgeConnected : IsConnected bridge) (habridge : a ∈ bridge) (hbbridge : b ∈ bridge)
    (hbridgeHull : bridge ⊆ convexHull ℝ K) (hbridgeClosure : bridge ⊆ closure U)
    (hbridgeSdiff : bridge \ U ⊆ K \ U)
    (hbridgeMeasure : μH[1] bridge < Metric.ediam U + ENNReal.ofReal epsilon) :
    IsOneHoleSurgery K U x y epsilon ((A ∪ bridge) ∪ B) bridge := by
  have hAbridge : IsConnected (A ∪ bridge) :=
    IsConnected.union ⟨a, haA, habridge⟩ hAconnected hbridgeConnected
  have hconnected : IsConnected ((A ∪ bridge) ∪ B) :=
    IsConnected.union ⟨b, Or.inr hbbridge, hbB⟩ hAbridge hBconnected
  have hsubset : (A ∪ bridge) ∪ B ⊆ convexHull ℝ K := by
    exact union_subset (union_subset
      (hAKU.trans <| inter_subset_left.trans <| subset_convexHull ℝ K) hbridgeHull)
      (hBKU.trans <| inter_subset_left.trans <| subset_convexHull ℝ K)
  have hediam : Metric.ediam ((A ∪ bridge) ∪ B) = Metric.ediam K := by
    apply le_antisymm (Metric.ediam_mono hsubset |>.trans_eq (convexHull_ediam K))
    rw [← hxy]
    exact Metric.edist_le_ediam_of_mem (Or.inl (Or.inl hxA)) (Or.inr hyB)
  refine ⟨(hAcompact.union hbridgeCompact).union hBcompact, hconnected,
    Or.inl (Or.inl hxA), Or.inr hyB, hediam, hsubset, ?_, ?_, ?_, hbridgeCompact,
    hbridgeConnected.2, hbridgeClosure,
    fun _ ↦ ⟨a, Or.inl (Or.inl haA), habridge, (hAKU haA).2⟩,
    hbridgeMeasure⟩
  · rintro z ⟨(hzA | hzbridge) | hzB, hzU⟩
    · exact hAKU hzA
    · exact hbridgeSdiff ⟨hzbridge, hzU⟩
    · exact hBKU hzB
  · rintro z ⟨(hzA | hzbridge) | hzB, hzU⟩
    · exact (hAKU hzA).2 hzU |>.elim
    · exact hzbridge
    · exact (hBKU hzB).2 hzU |>.elim
  · exact fun _ hz ↦ Or.inl (Or.inr hz)
theorem IsOneHoleSurgery.swap
    {K U D bridge : Set E}
    {x y : E}
    {epsilon : ℝ} (h : IsOneHoleSurgery K U x y epsilon D bridge) :
    IsOneHoleSurgery K U y x epsilon D bridge := by
  rcases h with ⟨hDcompact, hDconnected, hxD, hyD, hdiam, hDhull,
    hDoutside, hDinside, hbridgeD, hbridgeCompact, hbridgeConnected, hbridgeClosure,
    hbridgeAnchor, hbridgeMeasure⟩
  exact ⟨hDcompact, hDconnected, hyD, hxD, hdiam, hDhull,
    hDoutside, hDinside, hbridgeD, hbridgeCompact, hbridgeConnected, hbridgeClosure,
    hbridgeAnchor, hbridgeMeasure⟩
theorem exists_oneHoleSurgery_of_left_mem
    {K U : Set E} (hKcompact : IsCompact K) (hKconnected : IsConnected K)
    {x y : E} (hxK : x ∈ K) (hyK : y ∈ K)
    (hxy : edist x y = Metric.ediam K) (hUopen : IsOpen U)
    (hUconvex : Convex ℝ U) (hUbounded : IsBounded U) (hxU : x ∈ U)
    (hyU : y ∉ U) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ D bridge, IsOneHoleSurgery K U x y epsilon D bridge := by
  let B := connectedComponentIn (K \ U) y
  have hyKU : y ∈ K \ U := ⟨hyK, hyU⟩
  have hyB : y ∈ B := mem_connectedComponentIn hyKU
  have hxB : x ∉ B := by
    intro hxB
    exact (connectedComponentIn_subset (K \ U) y hxB).2 hxU
  obtain ⟨b, hbB, hbClosure⟩ :=
    connectedComponentIn_inter_closure_inter_of_not_mem hKcompact hKconnected
      hUopen hyK hyU hxK hxB
  have hBKU : B ⊆ K \ U := connectedComponentIn_subset _ _
  have hbKU : b ∈ K \ U := hBKU hbB
  have hbClosureU : b ∈ closure U := closure_mono inter_subset_right hbClosure
  let bridge := brokenSegment x x b
  have hxbridge : x ∈ bridge := Or.inl (left_mem_segment ℝ x x)
  have hbbridge : b ∈ bridge := Or.inr (right_mem_segment ℝ x b)
  have hbridgeSdiff : bridge \ U ⊆ K \ U := by
    intro z hz
    have hzxb : z ∈ ({x, b} : Set E) :=
      brokenSegment_sdiff_subset_endpoints hUopen hUconvex
        (subset_closure hxU) hxU hbClosureU hz
    rcases hzxb with rfl | hzxb
    · exact (hz.2 hxU).elim
    · simpa only [mem_singleton_iff] using hzxb ▸ hbKU
  refine ⟨B ∪ bridge, bridge,
    isOneHoleSurgery_of_component_union_bridge hxy
      (isCompact_connectedComponentIn (hKcompact.inter_right hUopen.isClosed_compl) y)
      ((isConnected_connectedComponentIn_iff).2 hyKU) hyB hbB hBKU
      (isCompact_brokenSegment x x b) (isConnected_brokenSegment x x b)
      hxbridge hbbridge ?_ ?_ hbridgeSdiff ?_⟩
  · exact brokenSegment_subset_convexHull hxK hxK hbKU.1
  · exact union_subset (hUconvex.closure.segment_subset
      (subset_closure hxU) (subset_closure hxU))
      (hUconvex.closure.segment_subset (subset_closure hxU) hbClosureU)
  · exact hausdorffMeasure_brokenSegment_lt hUbounded
      (subset_closure hxU) hbClosureU hepsilon (by simp [hepsilon])
theorem exists_oneHoleSurgery
    {K U : Set E} (hKcompact : IsCompact K) (hKconnected : IsConnected K)
    {x y : E} (hxK : x ∈ K) (hyK : y ∈ K)
    (hxy : edist x y = Metric.ediam K) (hUopen : IsOpen U)
    (hUconvex : Convex ℝ U) (hUbounded : IsBounded U)
    (hUdiam : Metric.ediam U < Metric.ediam K) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ D bridge, IsOneHoleSurgery K U x y epsilon D bridge := by
  by_cases hxU : x ∈ U
  · have hyU : y ∉ U := by
      intro hyU
      have hxyU : edist x y ≤ Metric.ediam U :=
        Metric.edist_le_ediam_of_mem hxU hyU
      exact (not_lt_of_ge (hxy.symm ▸ hxyU)) hUdiam
    exact exists_oneHoleSurgery_of_left_mem hKcompact hKconnected hxK hyK hxy
      hUopen hUconvex hUbounded hxU hyU hepsilon
  · by_cases hyU : y ∈ U
    · obtain ⟨D, bridge, hD⟩ :=
        exists_oneHoleSurgery_of_left_mem hKcompact hKconnected hyK hxK
          (edist_comm x y ▸ hxy) hUopen hUconvex hUbounded hyU hxU hepsilon
      exact ⟨D, bridge, hD.swap⟩
    · let A := connectedComponentIn (K \ U) x
      let B := connectedComponentIn (K \ U) y
      have hxKU : x ∈ K \ U := ⟨hxK, hxU⟩
      have hyKU : y ∈ K \ U := ⟨hyK, hyU⟩
      have hxA : x ∈ A := mem_connectedComponentIn hxKU
      have hyB : y ∈ B := mem_connectedComponentIn hyKU
      by_cases hyA : y ∈ A
      · exact ⟨A, ∅, isOneHoleSurgery_of_connected_subset hxy
          (isCompact_connectedComponentIn (hKcompact.inter_right hUopen.isClosed_compl) x)
          ((isConnected_connectedComponentIn_iff).2 hxKU) hxA hyA
          (connectedComponentIn_subset _ _) hepsilon⟩
      · have hxB : x ∉ B := by
          intro hxB
          have hBA : B = A := connectedComponentIn_eq hxB
          exact hyA (hBA ▸ hyB)
        obtain ⟨a, haA, haClosure⟩ :=
          connectedComponentIn_inter_closure_inter_of_not_mem hKcompact hKconnected
            hUopen hxK hxU hyK hyA
        obtain ⟨b, hbB, hbClosure⟩ :=
          connectedComponentIn_inter_closure_inter_of_not_mem hKcompact hKconnected
            hUopen hyK hyU hxK hxB
        have hAKU : A ⊆ K \ U := connectedComponentIn_subset _ _
        have hBKU : B ⊆ K \ U := connectedComponentIn_subset _ _
        have haKU : a ∈ K \ U := hAKU haA
        have hbKU : b ∈ K \ U := hBKU hbB
        have haClosureU : a ∈ closure U := closure_mono inter_subset_right haClosure
        have hbClosureU : b ∈ closure U := closure_mono inter_subset_right hbClosure
        obtain ⟨c, hcKU, hac⟩ := Metric.mem_closure_iff.mp haClosure
          (epsilon / 2) (half_pos hepsilon)
        let bridge := brokenSegment a c b
        have habridge : a ∈ bridge := Or.inl (left_mem_segment ℝ a c)
        have hbbridge : b ∈ bridge := Or.inr (right_mem_segment ℝ c b)
        have hbridgeSdiff : bridge \ U ⊆ K \ U := by
          intro z hz
          have hzab : z ∈ ({a, b} : Set E) :=
            brokenSegment_sdiff_subset_endpoints hUopen hUconvex
              haClosureU hcKU.2 hbClosureU hz
          rcases hzab with rfl | hzab
          · exact haKU
          · simpa only [mem_singleton_iff] using hzab ▸ hbKU
        refine ⟨(A ∪ bridge) ∪ B, bridge,
          isOneHoleSurgery_of_two_components hxy
            (isCompact_connectedComponentIn
              (hKcompact.inter_right hUopen.isClosed_compl) x)
            ((isConnected_connectedComponentIn_iff).2 hxKU) hxA haA
            (isCompact_connectedComponentIn
              (hKcompact.inter_right hUopen.isClosed_compl) y)
            ((isConnected_connectedComponentIn_iff).2 hyKU) hyB hbB hAKU hBKU
            (isCompact_brokenSegment a c b) (isConnected_brokenSegment a c b)
            habridge hbbridge ?_ ?_ hbridgeSdiff ?_⟩
        · exact brokenSegment_subset_convexHull haKU.1 hcKU.1 hbKU.1
        · exact union_subset (hUconvex.closure.segment_subset
            haClosureU (subset_closure hcKU.2))
            (hUconvex.closure.segment_subset
              (subset_closure hcKU.2) hbClosureU)
        · exact hausdorffMeasure_brokenSegment_lt hUbounded
            haClosureU hbClosureU hepsilon hac
def holesBefore (U : ℕ → Set E) (n : ℕ) : Set E :=
  ⋃ i : Fin n, U i
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem holesBefore_zero (U : ℕ → Set E) :
    holesBefore U 0 = ∅ := by
  simp [holesBefore]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem holesBefore_succ (U : ℕ → Set E) (n : ℕ) :
    holesBefore U (n + 1) = holesBefore U n ∪ U n := by
  ext z
  simp only [holesBefore, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hin : (i : ℕ) = n
    · exact Or.inr (hin ▸ hi)
    · exact Or.inl ⟨⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hin⟩, hi⟩
  · rintro (⟨i, hi⟩ | hn)
    · exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, hn⟩
structure SurgeryStage (C : Set E)
    (U : ℕ → Set E)
    (eta : ℕ → ℝ) (x y : E) (n : ℕ) where
  carrier : Set E
  bridges : Fin n → Set E
  isCompact_carrier : IsCompact carrier
  isConnected_carrier : IsConnected carrier
  left_mem : x ∈ carrier
  right_mem : y ∈ carrier
  ediam_eq : Metric.ediam carrier = Metric.ediam C
  subset_convexHull : carrier ⊆ convexHull ℝ C
  outside : carrier \ holesBefore U n ⊆ C \ holesBefore U n
  inside : ∀ i : Fin n, carrier ∩ U i ⊆ bridges i
  isCompact_bridge : ∀ i : Fin n, IsCompact (bridges i)
  isPreconnected_bridge : ∀ i : Fin n, IsPreconnected (bridges i)
  bridge_subset_closure : ∀ i : Fin n, bridges i ⊆ closure (U i)
  bridge_outside : ∀ i : Fin n, bridges i \ U i ⊆ C
  bridge_anchor : ∀ i : Fin n, (bridges i).Nonempty → (bridges i ∩ C).Nonempty
  bridge_measure : ∀ i : Fin n, μH[1] (bridges i) <
    Metric.ediam (U i) + ENNReal.ofReal (eta i)
def initialSurgeryStage {C : Set E}
    (U : ℕ → Set E)
    (eta : ℕ → ℝ) {x y : E} (hCcompact : IsCompact C)
    (hCconnected : IsConnected C) (hxC : x ∈ C) (hyC : y ∈ C) :
    SurgeryStage C U eta x y 0 where
  carrier := C
  bridges := Fin.elim0
  isCompact_carrier := hCcompact
  isConnected_carrier := hCconnected
  left_mem := hxC
  right_mem := hyC
  ediam_eq := rfl
  subset_convexHull := subset_convexHull ℝ C
  outside := by simp
  inside := fun i ↦ Fin.elim0 i
  isCompact_bridge := fun i ↦ Fin.elim0 i
  isPreconnected_bridge := fun i ↦ Fin.elim0 i
  bridge_subset_closure := fun i ↦ Fin.elim0 i
  bridge_outside := fun i ↦ Fin.elim0 i
  bridge_anchor := fun i ↦ Fin.elim0 i
  bridge_measure := fun i ↦ Fin.elim0 i
theorem SurgeryStage.exists_succ
    {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} {n : ℕ}
    (S : SurgeryStage C U eta x y n) (hxy : edist x y = Metric.ediam C)
    (hUopen : ∀ i, IsOpen (U i)) (hUconvex : ∀ i, Convex ℝ (U i))
    (hUbounded : ∀ i, IsBounded (U i))
    (hUdisjoint : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hsum : ∑' i, Metric.ediam (U i) < Metric.ediam C) (heta : ∀ i, 0 < eta i) :
    ∃ T : SurgeryStage C U eta x y (n + 1),
      T.carrier ⊆ S.carrier ∪ T.bridges (Fin.last n) ∧
      (∀ i : Fin n, T.bridges i.castSucc = S.bridges i) := by
  have hdiam : Metric.ediam (U n) < Metric.ediam S.carrier := by
    calc
      Metric.ediam (U n) ≤ ∑' i, Metric.ediam (U i) := ENNReal.le_tsum n
      _ < Metric.ediam C := hsum
      _ = Metric.ediam S.carrier := S.ediam_eq.symm
  obtain ⟨D, bridge, hD⟩ := exists_oneHoleSurgery S.isCompact_carrier
    S.isConnected_carrier S.left_mem S.right_mem (hxy.trans S.ediam_eq.symm)
    (hUopen n) (hUconvex n) (hUbounded n) hdiam (heta n)
  rcases hD with ⟨hDcompact, hDconnected, hxD, hyD, hDediam, hDhull,
    hDoutside, hDinside, hbridgeD, hbridgeCompact, hbridgePreconnected, hbridgeClosure,
    hbridgeAnchor, hbridgeMeasure⟩
  let bridges : Fin (n + 1) → Set E := Fin.lastCases bridge S.bridges
  have hDsubset : D ⊆ S.carrier ∪ bridge := by
    intro z hzD
    by_cases hzU : z ∈ U n
    · exact Or.inr (hDinside ⟨hzD, hzU⟩)
    · exact Or.inl (hDoutside ⟨hzD, hzU⟩).1
  have hDhullC : D ⊆ convexHull ℝ C := by
    calc
      D ⊆ convexHull ℝ S.carrier := hDhull
      _ ⊆ convexHull ℝ (convexHull ℝ C) := convexHull_mono S.subset_convexHull
      _ = convexHull ℝ C := (convex_convexHull ℝ C).convexHull_eq
  have hDoutsideBefore : D \ holesBefore U (n + 1) ⊆ C \ holesBefore U (n + 1) := by
    rw [holesBefore_succ]
    rintro z ⟨hzD, hzoutside⟩
    have hzold : z ∉ holesBefore U n := fun hz ↦ hzoutside (Or.inl hz)
    have hzn : z ∉ U n := fun hz ↦ hzoutside (Or.inr hz)
    have hzS : z ∈ S.carrier := (hDoutside ⟨hzD, hzn⟩).1
    exact ⟨(S.outside ⟨hzS, hzold⟩).1, hzoutside⟩
  have hbridgeAnchorC : bridge.Nonempty → (bridge ∩ C).Nonempty := by
    intro hbridge
    obtain ⟨q, hqD, hqbridge, hqn⟩ := hbridgeAnchor hbridge
    have hqold : q ∉ holesBefore U n := by
      rw [holesBefore]
      intro hq
      obtain ⟨i, hqi⟩ := mem_iUnion.mp hq
      have hne : n ≠ (i : ℕ) := by omega
      exact Set.disjoint_left.1 ((hUdisjoint hne).closure_left (hUopen i))
        (hbridgeClosure hqbridge) hqi
    have hqS : q ∈ S.carrier := (hDoutside ⟨hqD, hqn⟩).1
    exact ⟨q, hqbridge, (S.outside ⟨hqS, hqold⟩).1⟩
  have hbridgeOutsideC : bridge \ U n ⊆ C := by
    rintro q ⟨hqbridge, hqn⟩
    have hqold : q ∉ holesBefore U n := by
      rw [holesBefore]
      intro hq
      obtain ⟨i, hqi⟩ := mem_iUnion.mp hq
      have hne : n ≠ (i : ℕ) := by omega
      exact Set.disjoint_left.1 ((hUdisjoint hne).closure_left (hUopen i))
        (hbridgeClosure hqbridge) hqi
    have hqS : q ∈ S.carrier := (hDoutside ⟨hbridgeD hqbridge, hqn⟩).1
    exact (S.outside ⟨hqS, hqold⟩).1
  refine ⟨{
    carrier := D
    bridges := bridges
    isCompact_carrier := hDcompact
    isConnected_carrier := hDconnected
    left_mem := hxD
    right_mem := hyD
    ediam_eq := hDediam.trans S.ediam_eq
    subset_convexHull := hDhullC
    outside := hDoutsideBefore
    inside := ?_
    isCompact_bridge := ?_
    isPreconnected_bridge := ?_
    bridge_subset_closure := ?_
    bridge_outside := ?_
    bridge_anchor := ?_
    bridge_measure := ?_ }, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [bridges] using hDinside
    · intro j
      have hdisjoint : Disjoint (U j) (U n) := hUdisjoint (by omega)
      rintro z ⟨hzD, hzj⟩
      have hzn : z ∉ U n := Set.disjoint_left.1 hdisjoint hzj
      simpa [bridges] using S.inside j ⟨(hDoutside ⟨hzD, hzn⟩).1, hzj⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [bridges] using hbridgeCompact
    · intro j
      simpa [bridges] using S.isCompact_bridge j
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [bridges] using hbridgePreconnected
    · intro j
      simpa [bridges] using S.isPreconnected_bridge j
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [bridges] using hbridgeClosure
    · intro j
      simpa [bridges] using S.bridge_subset_closure j
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [bridges] using hbridgeOutsideC
    · intro j
      simpa [bridges] using S.bridge_outside j
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [bridges] using hbridgeAnchorC
    · intro j
      simpa [bridges] using S.bridge_anchor j
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [bridges] using hbridgeMeasure
    · intro j
      simpa [bridges] using S.bridge_measure j
  · simpa [bridges] using hDsubset
  · intro i
    simp [bridges]
structure SurgeryData (C : Set E)
    (U : ℕ → Set E)
    (eta : ℕ → ℝ) (x y : E) where
  isCompact_core : IsCompact C
  isConnected_core : IsConnected C
  left_mem_core : x ∈ C
  right_mem_core : y ∈ C
  realizes_ediam : edist x y = Metric.ediam C
  isOpen_hole : ∀ i, IsOpen (U i)
  convex_hole : ∀ i, Convex ℝ (U i)
  isBounded_hole : ∀ i, IsBounded (U i)
  disjoint_holes : Pairwise fun i j ↦ Disjoint (U i) (U j)
  sum_ediam_lt : ∑' i, Metric.ediam (U i) < Metric.ediam C
  error_pos : ∀ i, 0 < eta i
namespace SurgeryData
noncomputable def next {C : Set E}
    {U : ℕ → Set E}
    {eta : ℕ → ℝ} {x y : E} (P : SurgeryData C U eta x y) {n : ℕ}
    (S : SurgeryStage C U eta x y n) : SurgeryStage C U eta x y (n + 1) :=
  Classical.choose <| S.exists_succ P.realizes_ediam P.isOpen_hole P.convex_hole
    P.isBounded_hole P.disjoint_holes P.sum_ediam_lt P.error_pos
noncomputable def stages {C : Set E}
    {U : ℕ → Set E}
    {eta : ℕ → ℝ} {x y : E} (P : SurgeryData C U eta x y) :
    (n : ℕ) → SurgeryStage C U eta x y n
  | 0 => initialSurgeryStage U eta P.isCompact_core P.isConnected_core
      P.left_mem_core P.right_mem_core
  | n + 1 => P.next (P.stages n)
def bridge {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) (i : ℕ) : Set E :=
  (P.stages (i + 1)).bridges (Fin.last i)
noncomputable def compactStage [CompleteSpace E] {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) (n : ℕ) :
    TopologicalSpace.NonemptyCompacts (closure (convexHull ℝ C)) := by
  letI : CompactSpace (closure (convexHull ℝ C)) :=
    isCompact_iff_compactSpace.mp (isCompact_closure_convexHull P.isCompact_core)
  exact {
    carrier := {q | (q : E) ∈ (P.stages n).carrier}
    isCompact' :=
      ((P.stages n).isCompact_carrier.isClosed.preimage continuous_subtype_val).isCompact
    nonempty' :=
      ⟨⟨x, subset_closure ((P.stages n).subset_convexHull (P.stages n).left_mem)⟩,
        (P.stages n).left_mem⟩ }
end SurgeryData
namespace SurgeryData
end SurgeryData
end Besicovitch


