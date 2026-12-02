-- Prove2me | solution 1 for Besicovitch.exists_continuum_surgery
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:38.286964+00:00
-- url     : https://prove2.me/submissions/c2e3372a-0248-427d-8bbb-4123eed9a0e8

module
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Convex.Hull
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
public import Mathlib.Topology.MetricSpace.Closeds
public import Definitions.hex_c3.hex_1c.Def_Besicovitch_Rectifiability_ContinuumSurgery
public import Theorems.hex_c6.hex_05.Thm_Besicovitch_IsPreconnected_preimage_subtype_of_subset
public import Theorems.hex_e1.hex_75.Thm_Besicovitch_isCompact_closure_convexHull

section
@[expose] public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
namespace SurgeryData
private theorem next_subset {C : Set E}
    {U : ℕ → Set E}
    {eta : ℕ → ℝ} {x y : E} (P : SurgeryData C U eta x y) {n : ℕ}
    (S : SurgeryStage C U eta x y n) :
    (P.next S).carrier ⊆ S.carrier ∪ (P.next S).bridges (Fin.last n) :=
  (Classical.choose_spec <| S.exists_succ P.realizes_ediam P.isOpen_hole P.convex_hole
    P.isBounded_hole P.disjoint_holes P.sum_ediam_lt P.error_pos).1
private theorem next_bridge_castSucc {C : Set E}
    {U : ℕ → Set E}
    {eta : ℕ → ℝ} {x y : E} (P : SurgeryData C U eta x y) {n : ℕ}
    (S : SurgeryStage C U eta x y n) (i : Fin n) :
    (P.next S).bridges i.castSucc = S.bridges i :=
  (Classical.choose_spec <| S.exists_succ P.realizes_ediam P.isOpen_hole P.convex_hole
    P.isBounded_hole P.disjoint_holes P.sum_ediam_lt P.error_pos).2 i
private theorem stage_bridge_eq {C : Set E}
    {U : ℕ → Set E}
    {eta : ℕ → ℝ} {x y : E} (P : SurgeryData C U eta x y) (n : ℕ)
    (i : Fin n) : (P.stages n).bridges i = P.bridge i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rfl
      · rw [stages, next_bridge_castSucc]
        exact ih j
private theorem stage_subset_core_union_bridges
    {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) (n : ℕ) :
    (P.stages n).carrier ⊆ C ∪ ⋃ i : Fin n, P.bridge i := by
  induction n with
  | zero =>
      intro z hz
      exact Or.inl hz
  | succ n ih =>
      intro z hz
      have hz' := next_subset P (P.stages n) hz
      rcases hz' with hzold | hznew
      · rcases ih hzold with hzC | hzi
        · exact Or.inl hzC
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hzi
          exact Or.inr (mem_iUnion.2 ⟨i.castSucc, hi⟩)
      · apply Or.inr
        apply mem_iUnion.2
        exact ⟨Fin.last n, hznew⟩
private theorem isCompact_bridge {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) (i : ℕ) :
    IsCompact (P.bridge i) :=
  (P.stages (i + 1)).isCompact_bridge (Fin.last i)
private theorem bridge_subset_closure {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) (i : ℕ) :
    P.bridge i ⊆ closure (U i) :=
  (P.stages (i + 1)).bridge_subset_closure (Fin.last i)
private theorem bridge_outside {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) (i : ℕ) :
    P.bridge i \ U i ⊆ C :=
  (P.stages (i + 1)).bridge_outside (Fin.last i)
private theorem bridge_anchor {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) (i : ℕ) :
    (P.bridge i).Nonempty → (P.bridge i ∩ C).Nonempty :=
  (P.stages (i + 1)).bridge_anchor (Fin.last i)
private theorem bridge_measure {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) (i : ℕ) :
    μH[1] (P.bridge i) < Metric.ediam (U i) + ENNReal.ofReal (eta i) :=
  (P.stages (i + 1)).bridge_measure (Fin.last i)
private theorem closure_core_union_bridges_sdiff
    {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) :
    closure (C ∪ ⋃ i, P.bridge i) \ ⋃ i, U i ⊆ C := by
  rintro z ⟨hzclosure, hzholes⟩
  by_contra hzC
  let delta := Metric.infDist z C
  have hCnonempty : C.Nonempty := ⟨x, P.left_mem_core⟩
  have hdelta : 0 < delta :=
    (P.isCompact_core.isClosed.notMem_iff_infDist_pos hCnonempty).1 hzC
  have hsum_ne : ∑' i, Metric.ediam (U i) ≠ ∞ :=
    ne_top_of_lt (P.sum_ediam_lt.trans_le le_top)
  have hdiam_tendsto : Filter.Tendsto (fun i ↦ Metric.diam (U i)) Filter.atTop (nhds 0) := by
    have hed := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_ne
    have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hed
    change Filter.Tendsto (fun i ↦ (Metric.ediam (U i)).toReal)
      Filter.atTop (nhds 0) at hreal
    simpa only [Metric.diam] using hreal
  have heventually : ∀ᶠ i in Filter.atTop, Metric.diam (U i) < delta / 3 :=
    (tendsto_order.1 hdiam_tendsto).2 _ (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 heventually
  let F := C ∪ ⋃ i : Fin N, P.bridge i
  have hFcompact : IsCompact F :=
    P.isCompact_core.union (isCompact_iUnion fun i ↦ P.isCompact_bridge i)
  have hFnonempty : F.Nonempty := hCnonempty.mono subset_union_left
  have hzF : z ∉ F := by
    rintro (hzC' | hzbridge)
    · exact hzC hzC'
    · obtain ⟨i, hzi⟩ := mem_iUnion.mp hzbridge
      have hzUi : z ∉ U i := fun h ↦ hzholes (mem_iUnion.2 ⟨(i : ℕ), h⟩)
      exact hzC (P.bridge_outside i ⟨hzi, hzUi⟩)
  have hdistF : 0 < Metric.infDist z F :=
    (hFcompact.isClosed.notMem_iff_infDist_pos hFnonempty).1 hzF
  let rho := min (delta / 3) (Metric.infDist z F / 2)
  have hrho : 0 < rho := lt_min (by linarith) (by linarith)
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hzclosure rho hrho
  have hwF : w ∉ F := by
    apply Metric.notMem_of_dist_lt_infDist
    exact hzw.trans_le (min_le_right _ _ |>.trans (by linarith))
  rcases hw with hwC | hwbridge
  · exact (hwF (Or.inl hwC)).elim
  · obtain ⟨i, hwi⟩ := mem_iUnion.mp hwbridge
    have hiN : N ≤ i := by
      by_contra hiN
      apply hwF
      exact Or.inr (mem_iUnion.2 ⟨⟨i, Nat.lt_of_not_ge hiN⟩, hwi⟩)
    obtain ⟨a, haBridge, haC⟩ := P.bridge_anchor i ⟨w, hwi⟩
    have hwa : dist w a ≤ Metric.diam (U i) := by
      rw [← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem (P.isBounded_hole i).closure
        (P.bridge_subset_closure i hwi) (P.bridge_subset_closure i haBridge)
    have hdelta_le : delta ≤ dist z a := Metric.infDist_le_dist_of_mem haC
    have hcontradiction : delta < delta := calc
      delta ≤ dist z a := hdelta_le
      _ ≤ dist z w + dist w a := dist_triangle _ _ _
      _ < rho + delta / 3 := add_lt_add hzw (hwa.trans_lt (hN i hiN))
      _ ≤ delta / 3 + delta / 3 := add_le_add (min_le_left _ _) le_rfl
      _ < delta := by linarith
    exact (lt_irrefl _ hcontradiction).elim
private theorem isConnected_compactStage [CompleteSpace E] {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) (n : ℕ) :
    IsConnected (P.compactStage n : Set (closure (convexHull ℝ C))) := by
  refine ⟨⟨⟨x, subset_closure ((P.stages n).subset_convexHull (P.stages n).left_mem)⟩,
    (P.stages n).left_mem⟩, ?_⟩
  exact Besicovitch.IsPreconnected.preimage_subtype_of_subset
    (P.stages n).isConnected_carrier.isPreconnected
    ((P.stages n).subset_convexHull.trans subset_closure)
end SurgeryData
private theorem isConnected_nonemptyCompacts_limit
    {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    (K : ℕ → TopologicalSpace.NonemptyCompacts Q)
    (L : TopologicalSpace.NonemptyCompacts Q)
    (hK : ∀ n, IsConnected (K n : Set Q))
    (hlim : Filter.Tendsto K Filter.atTop (nhds L)) : IsConnected (L : Set Q) := by
  refine ⟨L.nonempty, ?_⟩
  rintro O P hO hP hcover hLO hLP
  by_contra hdisjoint
  obtain ⟨A, B, hAcompact, hBcompact, hAO, hBP, hLAB⟩ :=
    L.isCompact.binary_compact_cover hO hP hcover
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.2 fun z hzA hzB ↦ hdisjoint ?_
    have hzL : z ∈ (L : Set Q) := by rw [hLAB]; exact Or.inl hzA
    exact ⟨z, hzL, hAO hzA, hBP hzB⟩
  have hAne : A.Nonempty := by
    obtain ⟨z, hzL, hzO⟩ := hLO
    rcases hLAB ▸ hzL with hzA | hzB
    · exact ⟨z, hzA⟩
    · exact (hdisjoint ⟨z, hzL, hzO, hBP hzB⟩).elim
  have hBne : B.Nonempty := by
    obtain ⟨z, hzL, hzP⟩ := hLP
    rcases hLAB ▸ hzL with hzA | hzB
    · exact (hdisjoint ⟨z, hzL, hAO hzA, hzP⟩).elim
    · exact ⟨z, hzB⟩
  obtain ⟨V, W, hV, hW, hAV, hBW, hVW⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed
      hAcompact hBcompact hBcompact.isClosed hAB
  have hLsub : (L : Set Q) ⊆ V ∪ W := by
    rw [hLAB]
    exact union_subset_union hAV hBW
  have hLmeetV : ((L : Set Q) ∩ V).Nonempty :=
    hAne.mono fun z hz ↦ ⟨by rw [hLAB]; exact Or.inl hz, hAV hz⟩
  have hLmeetW : ((L : Set Q) ∩ W).Nonempty :=
    hBne.mono fun z hz ↦ ⟨by rw [hLAB]; exact Or.inr hz, hBW hz⟩
  have heventuallySub : ∀ᶠ n in Filter.atTop, (K n : Set Q) ⊆ V ∪ W :=
    hlim.eventually <|
      (TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen (hV.union hW)).mem_nhds hLsub
  have heventuallyV : ∀ᶠ n in Filter.atTop, ((K n : Set Q) ∩ V).Nonempty :=
    hlim.eventually <|
      (TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV).mem_nhds hLmeetV
  have heventuallyW : ∀ᶠ n in Filter.atTop, ((K n : Set Q) ∩ W).Nonempty :=
    hlim.eventually <|
      (TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hW).mem_nhds hLmeetW
  obtain ⟨n, hnSub, hnV, hnW⟩ :=
    (heventuallySub.and (heventuallyV.and heventuallyW)).exists
  obtain ⟨z, -, hzV, hzW⟩ := (hK n).2 V W hV hW hnSub hnV hnW
  exact Set.disjoint_left.1 hVW hzV hzW
namespace SurgeryData
private theorem exists_limit [CompleteSpace E] {C : Set E}
    {U : ℕ → Set E} {eta : ℕ → ℝ}
    {x y : E} (P : SurgeryData C U eta x y) :
    ∃ D : Set E,
      IsCompact D ∧ IsConnected D ∧ x ∈ D ∧ y ∈ D ∧ D ⊆ closure (convexHull ℝ C) ∧
        D ⊆ closure (C ∪ ⋃ i, P.bridge i) ∧ ∀ i, D ∩ U i ⊆ P.bridge i := by
  letI : CompactSpace (closure (convexHull ℝ C)) :=
    isCompact_iff_compactSpace.mp (isCompact_closure_convexHull P.isCompact_core)
  obtain ⟨L, phi, hphi, hlimit⟩ := CompactSpace.tendsto_subseq P.compactStage
  let D : Set E := Subtype.val '' (L : Set (closure (convexHull ℝ C)))
  have hLconnected : IsConnected (L : Set (closure (convexHull ℝ C))) :=
    isConnected_nonemptyCompacts_limit (fun n ↦ P.compactStage (phi n)) L
      (fun n ↦ P.isConnected_compactStage (phi n)) hlimit
  have hDcompact : IsCompact D := L.isCompact.image continuous_subtype_val
  have hDconnected : IsConnected D :=
    hLconnected.image Subtype.val continuous_subtype_val.continuousOn
  let xHull : closure (convexHull ℝ C) :=
    ⟨x, subset_closure (subset_convexHull ℝ C P.left_mem_core)⟩
  let yHull : closure (convexHull ℝ C) :=
    ⟨y, subset_closure (subset_convexHull ℝ C P.right_mem_core)⟩
  have hxL : xHull ∈ L := by
    have hhit : ((L : Set (closure (convexHull ℝ C))) ∩ {xHull}).Nonempty :=
      (TopologicalSpace.NonemptyCompacts.isClosed_inter_nonempty_of_isClosed
        isClosed_singleton).mem_of_tendsto hlimit <| Filter.Eventually.of_forall fun n ↦
          ⟨xHull, (P.stages (phi n)).left_mem, rfl⟩
    obtain ⟨q, hqL, hqx⟩ := hhit
    exact (mem_singleton_iff.mp hqx) ▸ hqL
  have hyL : yHull ∈ L := by
    have hhit : ((L : Set (closure (convexHull ℝ C))) ∩ {yHull}).Nonempty :=
      (TopologicalSpace.NonemptyCompacts.isClosed_inter_nonempty_of_isClosed
        isClosed_singleton).mem_of_tendsto hlimit <| Filter.Eventually.of_forall fun n ↦
          ⟨yHull, (P.stages (phi n)).right_mem, rfl⟩
    obtain ⟨q, hqL, hqy⟩ := hhit
    exact (mem_singleton_iff.mp hqy) ▸ hqL
  have hDclosure : D ⊆ closure (C ∪ ⋃ i, P.bridge i) := by
    let F : Set (closure (convexHull ℝ C)) :=
      Subtype.val ⁻¹' closure (C ∪ ⋃ i, P.bridge i)
    have hFclosed : IsClosed F := isClosed_closure.preimage continuous_subtype_val
    have hLsubset : (L : Set (closure (convexHull ℝ C))) ⊆ F :=
      (TopologicalSpace.NonemptyCompacts.isClosed_subsets_of_isClosed
        hFclosed).mem_of_tendsto hlimit <| Filter.Eventually.of_forall fun n q hq ↦ by
          apply subset_closure
          rcases P.stage_subset_core_union_bridges (phi n) hq with hqC | hqbridge
          · exact Or.inl hqC
          · obtain ⟨j, hj⟩ := mem_iUnion.mp hqbridge
            exact Or.inr (mem_iUnion.2 ⟨(j : ℕ), hj⟩)
    rintro z ⟨q, hqL, rfl⟩
    exact hLsubset hqL
  have hDinside : ∀ i, D ∩ U i ⊆ P.bridge i := by
    intro i z hz
    obtain ⟨q, hqL, rfl⟩ := hz.1
    by_contra hqbridge
    let V : Set (closure (convexHull ℝ C)) := Subtype.val ⁻¹' (U i \ P.bridge i)
    have hVopen : IsOpen V :=
      ((P.isOpen_hole i).sdiff (P.isCompact_bridge i).isClosed).preimage
        continuous_subtype_val
    have hLmeet : ((L : Set (closure (convexHull ℝ C))) ∩ V).Nonempty :=
      ⟨q, hqL, hz.2, hqbridge⟩
    have hmeet : ∀ᶠ n in Filter.atTop,
        (((P.compactStage (phi n) : Set (closure (convexHull ℝ C))) ∩ V).Nonempty) :=
      hlimit.eventually <|
        (TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hVopen).mem_nhds
          hLmeet
    have hindex : ∀ᶠ n in Filter.atTop, i + 1 ≤ phi n :=
      (Filter.tendsto_atTop.1 hphi.tendsto_atTop) (i + 1)
    obtain ⟨n, hnmeet, hni⟩ := (hmeet.and hindex).exists
    obtain ⟨r, hrstage, hrU, hrbridge⟩ := hnmeet
    let j : Fin (phi n) := ⟨i, Nat.lt_of_succ_le hni⟩
    have hrnew := (P.stages (phi n)).inside j ⟨hrstage, hrU⟩
    rw [P.stage_bridge_eq (phi n) j] at hrnew
    exact hrbridge hrnew
  exact ⟨D, hDcompact, hDconnected, ⟨xHull, hxL, rfl⟩, ⟨yHull, hyL, rfl⟩,
    fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.property, hDclosure, hDinside⟩
end SurgeryData
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
theorem _root_.solution [CompleteSpace E] {C : Set E} (hCcompact : IsCompact C)
    (hCconnected : IsConnected C) {x y : E}
    (hxC : x ∈ C) (hyC : y ∈ C)
    (hxy : edist x y = Metric.ediam C) (U : ℕ → Set E)
    (hUopen : ∀ i, IsOpen (U i)) (hUconvex : ∀ i, Convex ℝ (U i))
    (hUbounded : ∀ i, IsBounded (U i))
    (hUdisjoint : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hsum : (∑' i, Metric.ediam (U i)) < Metric.ediam C) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ D : Set E,
      IsCompact D ∧ IsConnected D ∧ x ∈ D ∧ y ∈ D ∧
        Metric.ediam D = Metric.ediam C ∧ D ⊆ closure (convexHull ℝ C) ∧
        D \ ⋃ i, U i ⊆ C \ ⋃ i, U i ∧
        μH[1] (D ∩ ⋃ i, U i) ≤ (∑' i, Metric.ediam (U i)) + ENNReal.ofReal epsilon ∧
        μH[1] D ≤ μH[1] C + (∑' i, Metric.ediam (U i)) + ENNReal.ofReal epsilon := by
  let eta : ℕ → ℝ := fun i ↦ epsilon / 2 / 2 ^ i
  let P : SurgeryData C U eta x y := {
    isCompact_core := hCcompact
    isConnected_core := hCconnected
    left_mem_core := hxC
    right_mem_core := hyC
    realizes_ediam := hxy
    isOpen_hole := hUopen
    convex_hole := hUconvex
    isBounded_hole := hUbounded
    disjoint_holes := hUdisjoint
    sum_ediam_lt := hsum
    error_pos := fun _ ↦ by dsimp [eta]; positivity }
  obtain ⟨D, hDcompact, hDconnected, hxD, hyD, hDhull, hDclosure, hDinside⟩ :=
    P.exists_limit
  have hDediam : Metric.ediam D = Metric.ediam C := by
    apply le_antisymm ((Metric.ediam_mono hDhull).trans_eq
      ((Metric.ediam_closure _).trans (convexHull_ediam C)))
    rw [← hxy]
    exact Metric.edist_le_ediam_of_mem hxD hyD
  have hDoutside : D \ ⋃ i, U i ⊆ C \ ⋃ i, U i := by
    intro z hz
    exact ⟨P.closure_core_union_bridges_sdiff ⟨hDclosure hz.1, hz.2⟩, hz.2⟩
  have hDholes : D ∩ ⋃ i, U i ⊆ ⋃ i, P.bridge i := by
    rintro z ⟨hzD, hzU⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
    exact mem_iUnion.2 ⟨i, hDinside i ⟨hzD, hzi⟩⟩
  have hetaSum : ∑' i, ENNReal.ofReal (eta i) = ENNReal.ofReal epsilon := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (P.error_pos i).le)
      (summable_geometric_two' epsilon), tsum_geometric_two']
  have hinsideMeasure :
      μH[1] (D ∩ ⋃ i, U i) ≤ (∑' i, Metric.ediam (U i)) + ENNReal.ofReal epsilon := by
    calc
      μH[1] (D ∩ ⋃ i, U i) ≤ μH[1] (⋃ i, P.bridge i) := measure_mono hDholes
      _ ≤ ∑' i, μH[1] (P.bridge i) := measure_iUnion_le _
      _ ≤ ∑' i, (Metric.ediam (U i) + ENNReal.ofReal (eta i)) :=
        ENNReal.tsum_le_tsum fun i ↦ (P.bridge_measure i).le
      _ = (∑' i, Metric.ediam (U i)) + ∑' i, ENNReal.ofReal (eta i) :=
        ENNReal.tsum_add
      _ = (∑' i, Metric.ediam (U i)) + ENNReal.ofReal epsilon := by rw [hetaSum]
  have hDdecomp : D ⊆ C ∪ (D ∩ ⋃ i, U i) := by
    intro z hzD
    by_cases hzU : z ∈ ⋃ i, U i
    · exact Or.inr ⟨hzD, hzU⟩
    · exact Or.inl (hDoutside ⟨hzD, hzU⟩).1
  have htotalMeasure :
      μH[1] D ≤ μH[1] C + (∑' i, Metric.ediam (U i)) + ENNReal.ofReal epsilon := by
    calc
      μH[1] D ≤ μH[1] (C ∪ (D ∩ ⋃ i, U i)) := measure_mono hDdecomp
      _ ≤ μH[1] C + μH[1] (D ∩ ⋃ i, U i) := measure_union_le _ _
      _ ≤ μH[1] C + ((∑' i, Metric.ediam (U i)) + ENNReal.ofReal epsilon) := by
        gcongr
      _ = μH[1] C + (∑' i, Metric.ediam (U i)) + ENNReal.ofReal epsilon :=
        (add_assoc _ _ _).symm
  exact ⟨D, hDcompact, hDconnected, hxD, hyD, hDediam, hDhull, hDoutside,
    hinsideMeasure, htotalMeasure⟩
end Besicovitch
