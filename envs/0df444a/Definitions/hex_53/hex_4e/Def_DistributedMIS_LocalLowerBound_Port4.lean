-- Prove2me | Definitions.hex_53.hex_4e.Def_DistributedMIS_LocalLowerBound_Port4
-- name    : DistributedMIS_LocalLowerBound_Port4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:31:41.215347+00:00
-- url     : https://prove2.me/theorems/534e154a-64ab-5ced-b8c3-6f105837b8ce
-- title:
--   MIS LOCAL lower bound library, part 4 of 5
-- statement:
--   Part 4 of 5 of a machine-checked library proving the randomized LOCAL lower bound for maximal independent set of Seri Khoury and Aaron Schild, *No Truly Sublogarithmic-Round Algorithm for Distributed MIS in the LOCAL Model*: every randomized LOCAL algorithm that outputs an MIS with probability at least $\sigma$ needs
--
--   $$
--   T \ge \frac{\sigma}{100000}\cdot\frac{\log n}{\log\log n}
--   $$
--
--   rounds on all sufficiently large $n$.
--
--   The library is a port, to Lean 4.33 and Mathlib 0df444a, of the authors' Lean 4 development of the paper (modules `MISLocal.*`), followed by a bridge (`MISBridge.*`) to the platform's `LocalProgram` model. It covers finite probability spaces, entropy and conflict budgets, the occupancy bound, tree geometry of regular skeletons, clique blowups with random bipartite edges, tentative identifiers, the repaired simulation and the finite LOCAL obstruction. The modules in this part, in dependency order: GraphViewTransport, InputRelabeling, AnonymousRule, CliqueBlowup, UniformExtraction, DirectedIdentifiers, UniformLocalProtocol, ViewSimulation, Collisions, IdentifierBits, AnonymousLocalReduction, SnapshotAgreement, SnapshotLocality, AnonymousTransport, AnonymousOccupancy, TapeAveraging, Obstruction, GraphTapeReduction, AnonymousTapeReduction.
--
--   Each part imports the previous one. Part 5 ends with `MISBridge.main_lower_bound`, which is exactly the mission's main theorem.
--
--   **Formalization Note** The parts are published as definition units only for packaging reasons. Every unit is sorry-free and every lemma in it is fully proved.
-- source:
--   Mission source paper (LOCAL MIS lower bound), port of the authors' Lean development

import Definitions.hex_3b.hex_31.Def_DistributedMIS_LocalLowerBound_Port3
section
open scoped Classical
namespace MISLocal
noncomputable section
theorem inBall_append {V : Type*} (G : SimpleGraph V) (t : ℕ) {v w u : V}
    (h : InBall G t v w) (ha : G.Adj w u) : InBall G (t+1) v u := by
  induction t generalizing v with
  | zero => subst w; exact Or.inr ⟨u,ha,rfl⟩
  | succ t ih =>
    rcases h with h | ⟨z,hvz,hzw⟩
    · subst w; exact Or.inr ⟨u,ha,inBall_self G (t+1) u⟩
    · exact Or.inr ⟨z,hvz,ih hzw⟩
theorem inBall_symm {V : Type*} (G : SimpleGraph V) (t : ℕ) {v w : V}
    (h : InBall G t v w) : InBall G t w v := by
  induction t generalizing v w with
  | zero => exact h.symm
  | succ t ih =>
    rcases h with h | ⟨z,hvz,hzw⟩
    · subst w; exact inBall_self G (t+1) v
    · exact inBall_append G t (ih hzw) hvz.symm
theorem inBall_mono {V : Type*} (G : SimpleGraph V) {s t : ℕ}
    (h : s ≤ t) {v w : V} : InBall G s v w → InBall G t v w := by
  induction h with
  | refl => exact id
  | @step t h ih => exact fun hv => inBall_mono_succ G t v w (ih hv)
namespace TreeGeometry
variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_edgeRegion_ball (e : G.edgeSet) (t : ℕ) (v : V) :
    v ∈ edgeRegion G e t ↔ ∃ w, w ∈ e.val ∧ InBall G t v w := by
  induction t generalizing v with
  | zero => simp only [edgeRegion, Set.mem_setOf_eq, InBall, exists_eq_right, and_true]
  | succ t ih =>
    constructor
    · rintro (hv | ⟨z,hz,hvz⟩)
      · obtain ⟨w,hw,hvw⟩ := (ih v).mp hv
        exact ⟨w,hw,inBall_mono_succ G t v w hvw⟩
      · obtain ⟨w,hw,hzw⟩ := (ih z).mp hz
        exact ⟨w,hw,Or.inr ⟨z,hvz,hzw⟩⟩
    · rintro ⟨w,hw,hvw | ⟨z,hvz,hzw⟩⟩
      · subst w; exact endpoint_mem_region G e (t+1) hw
      · exact Or.inr ⟨z,(ih z).mpr ⟨w,hw,hzw⟩,hvz⟩
omit [DecidableEq V] in
theorem seen_ball (s : ℕ) (v : V) (i : G.edgeSet) :
    i ∈ seen G (s+1) v ↔ ∃ w, w ∈ i.val ∧ InBall G s v w := by
  rw [mem_seen_succ, mem_edgeRegion_ball]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ball_in_region (e : G.edgeSet) {t : ℕ} {v w : V}
    (hv : v ∈ e.val) (h : InBall G t v w) : w ∈ edgeRegion G e t :=
  (mem_edgeRegion_ball G e t w).mpr ⟨v,hv,inBall_symm G t h⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ball_region_add (e : G.edgeSet) {s t : ℕ} {v w : V}
    (hv : v ∈ edgeRegion G e s) (h : InBall G t v w) :
    w ∈ edgeRegion G e (s+t) := by
  induction t generalizing v s with
  | zero => simpa using h ▸ hv
  | succ t ih =>
    rcases h with h | ⟨z,hvz,hzw⟩
    · subst w; exact edgeRegion_mono G e (by omega) hv
    · have hz : z ∈ edgeRegion G e (s+1) := Or.inr ⟨v,hv,hvz.symm⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih hz hzw
def regionPermutation {K L : Set V} (f : G.induce K ≃g G.induce L) : V ≃ V :=
  f.toEquiv.extendSubtype
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem regionPermutation_mem {K L : Set V} (f : G.induce K ≃g G.induce L) (v : V) :
    regionPermutation G f v ∈ L ↔ v ∈ K := by
  by_cases hv : v ∈ K
  · exact iff_of_true (f.toEquiv.extendSubtype_mem v hv) hv
  · exact iff_of_false (f.toEquiv.extendSubtype_not_mem v hv) hv
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem regionPermutation_adj {K L : Set V} (f : G.induce K ≃g G.induce L)
    {v w : V} (hv : v ∈ K) (hw : w ∈ K) :
    G.Adj (regionPermutation G f v) (regionPermutation G f w) ↔ G.Adj v w := by
  rw [regionPermutation, f.toEquiv.extendSubtype_apply_of_mem v hv,
    f.toEquiv.extendSubtype_apply_of_mem w hw]
  exact f.map_rel_iff
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem regionPermutation_ball {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) {s t : ℕ} {v w : V}
    (hv : v ∈ edgeRegion G e s) (hst : s+t ≤ r) (h : InBall G t v w) :
    InBall G t (regionPermutation G a.iso v) (regionPermutation G a.iso w) := by
  induction t generalizing v s with
  | zero => exact congrArg (regionPermutation G a.iso) h
  | succ t ih =>
    rcases h with h | ⟨z,hvz,hzw⟩
    · exact Or.inl (congrArg (regionPermutation G a.iso) h)
    · have hz : z ∈ edgeRegion G e (s+1) := Or.inr ⟨v,hv,hvz.symm⟩
      exact Or.inr ⟨regionPermutation G a.iso z,
        (regionPermutation_adj G a.iso (edgeRegion_mono G e (by omega) hv)
          (edgeRegion_mono G e (by omega) hz)).mpr hvz,
        ih hz (by omega) hzw⟩
def internalEdges (K : Set V) : Set G.edgeSet := {e | ∀ v, v ∈ e.val → v ∈ K}
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mapped_internal_edge {K L : Set V} (a : G.induce K ≃g G.induce L)
    (i : G.edgeSet) (hi : i ∈ internalEdges G K) :
    i.val.map (regionPermutation G a) ∈ G.edgeSet := by
  rw [← edge_endpoints G i, Sym2.map_pair_eq]
  exact (regionPermutation_adj G a
    (hi _ (orientedRoot_mem G i false)) (hi _ (orientedRoot_mem G i true))).mpr
    (endpoint_adj G i)
def internalEdgeMap {K L : Set V} (a : G.induce K ≃g G.induce L)
    (i : internalEdges G K) : internalEdges G L :=
  ⟨⟨i.val.val.map (regionPermutation G a),mapped_internal_edge G a i.val i.property⟩,by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Sym2.mem_map.mp hv
    exact (regionPermutation_mem G a w).mpr (i.property w hw)⟩
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem internalEdgeMap_bijective {K L : Set V} (a : G.induce K ≃g G.induce L) :
    Function.Bijective (internalEdgeMap G a) := by
  let φ := regionPermutation G a
  have undo (z : Sym2 V) : (z.map φ).map φ.symm = z := by
    rw [Sym2.map_map]
    have h : (φ.symm : V → V) ∘ φ = id := funext φ.symm_apply_apply
    rw [h]
    exact congr_fun Sym2.map_id _
  constructor
  · intro i j h
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (Sym2.map φ.symm) (congrArg (fun z => z.val.val) h) |>.trans
      (undo j.val.val) |> fun he => (undo i.val.val).symm.trans he
  · intro j
    have hmem (v : V) : φ.symm v ∈ K ↔ v ∈ L := by
      simpa only [φ, Equiv.apply_symm_apply] using
        (regionPermutation_mem G a ((regionPermutation G a).symm v)).symm
    have ha : j.val.val.map φ.symm ∈ G.edgeSet := by
      rw [← edge_endpoints G j.val, Sym2.map_pair_eq]
      have hl := (hmem _).mpr (j.property _ (orientedRoot_mem G j.val false))
      have hr := (hmem _).mpr (j.property _ (orientedRoot_mem G j.val true))
      exact (regionPermutation_adj G a hl hr).mp (by simpa only [φ, Equiv.apply_symm_apply, orientedRoot, endpoint, Bool.false_eq_true, if_false, if_true] using endpoint_adj G j.val)
    let i : internalEdges G K := ⟨⟨j.val.val.map φ.symm,ha⟩,by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Sym2.mem_map.mp hv
      exact (hmem w).mpr (j.property w hw)⟩
    refine ⟨i,?_⟩
    apply Subtype.ext; apply Subtype.ext
    change (j.val.val.map φ.symm).map φ = j.val.val
    rw [Sym2.map_map]
    have h : (φ : V → V) ∘ φ.symm = id := funext φ.apply_symm_apply
    rw [h]
    exact congr_fun Sym2.map_id _
def internalEdgeEquiv {K L : Set V} (a : G.induce K ≃g G.induce L) :
    internalEdges G K ≃ internalEdges G L :=
  Equiv.ofBijective (internalEdgeMap G a) (internalEdgeMap_bijective G a)
def edgePermutation {K L : Set V} (a : G.induce K ≃g G.induce L) : G.edgeSet ≃ G.edgeSet :=
  (internalEdgeEquiv G a).extendSubtype
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem edgePermutation_val {K L : Set V} (a : G.induce K ≃g G.induce L)
    {i : G.edgeSet} (hi : i ∈ internalEdges G K) :
    (edgePermutation G a i).val = i.val.map (regionPermutation G a) := by
  rw [edgePermutation, Equiv.extendSubtype_apply_of_mem _ i hi]
  rfl
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem edgePermutation_internal {K L : Set V} (a : G.induce K ≃g G.induce L)
    (i : G.edgeSet) : edgePermutation G a i ∈ internalEdges G L ↔ i ∈ internalEdges G K := by
  by_cases hi : i ∈ internalEdges G K
  · exact iff_of_true ((internalEdgeEquiv G a).extendSubtype_mem i hi) hi
  · exact iff_of_false ((internalEdgeEquiv G a).extendSubtype_not_mem i hi) hi
def OrientedRegionIso.symm {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) : OrientedRegionIso G f e c b r where
  iso := a.iso.symm
  first := by
    have h : a.iso ⟨orientedRoot G e b,endpoint_mem_region G e r (orientedRoot_mem G e b)⟩ =
        ⟨orientedRoot G f c,endpoint_mem_region G f r (orientedRoot_mem G f c)⟩ :=
      Subtype.ext a.first
    exact congrArg Subtype.val (a.iso.symm_apply_eq.mpr h.symm)
  second := by
    have h : a.iso ⟨orientedRoot G e (!b),endpoint_mem_region G e r (orientedRoot_mem G e (!b))⟩ =
        ⟨orientedRoot G f (!c),endpoint_mem_region G f r (orientedRoot_mem G f (!c))⟩ :=
      Subtype.ext a.second
    exact congrArg Subtype.val (a.iso.symm_apply_eq.mpr h.symm)
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem regionPermutation_inverse {K L : Set V} (a : G.induce K ≃g G.induce L)
    {v : V} (hv : v ∈ K) :
    regionPermutation G a.symm (regionPermutation G a v) = v := by
  change a.symm.toEquiv.extendSubtype (a.toEquiv.extendSubtype v) = v
  rw [a.toEquiv.extendSubtype_apply_of_mem v hv]
  change a.symm.toEquiv.extendSubtype (a ⟨v,hv⟩).val = v
  rw [a.symm.toEquiv.extendSubtype_apply_of_mem _ (a ⟨v,hv⟩).property]
  exact congrArg Subtype.val (a.symm_apply_apply ⟨v,hv⟩)
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem regionPermutation_root {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) :
    regionPermutation G a.iso (orientedRoot G e b) = orientedRoot G f c := by
  rw [regionPermutation, a.iso.toEquiv.extendSubtype_apply_of_mem _
    (endpoint_mem_region G e r (orientedRoot_mem G e b))]
  exact a.first
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem regionPermutation_other {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) :
    regionPermutation G a.iso (orientedRoot G e (!b)) = orientedRoot G f (!c) := by
  rw [regionPermutation, a.iso.toEquiv.extendSubtype_apply_of_mem _
    (endpoint_mem_region G e r (orientedRoot_mem G e (!b)))]
  exact a.second
def OrientedRegionIso.flip {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) : OrientedRegionIso G e f (!b) (!c) r :=
  ⟨a.iso,a.second,by simpa only [Bool.not_not] using a.first⟩
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem regionPermutation_root_ball {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) {t : ℕ} (ht : t ≤ r)
    {w : V} (hw : w ∈ edgeRegion G e r) :
    InBall G t (orientedRoot G f c) (regionPermutation G a.iso w) ↔
      InBall G t (orientedRoot G e b) w := by
  constructor
  · intro h
    have h' := regionPermutation_ball G (a.symm G)
      (s := 0) (orientedRoot_mem G f c) (by omega) h
    rw [regionPermutation_root G (a.symm G)] at h'
    change InBall G t (orientedRoot G e b)
      (regionPermutation G a.iso.symm (regionPermutation G a.iso w)) at h'
    rw [regionPermutation_inverse G a.iso hw] at h'
    exact h'
  · intro h
    have h' := regionPermutation_ball G a (s := 0) (orientedRoot_mem G e b) (by omega) h
    rwa [regionPermutation_root G a] at h'
omit [DecidableEq V] in
theorem seen_internal {e : G.edgeSet} {b : Bool} {r t : ℕ} (ht : t ≤ r)
    {i : G.edgeSet} (hi : i ∈ seen G t (orientedRoot G e b)) :
    i ∈ internalEdges G (edgeRegion G e r) := by
  cases t with
  | zero => exact False.elim (Finset.notMem_empty i hi)
  | succ t =>
    obtain ⟨w,hw,hball⟩ := (seen_ball G t _ i).mp hi
    intro v hv
    have hvball : InBall G (t+1) (orientedRoot G e b) v := by
      rw [← edge_endpoints G i, Sym2.mem_iff] at hw hv
      rcases hw with hw | hw <;> rcases hv with hv | hv
      · exact inBall_mono_succ G t _ _ (hv.symm ▸ hw ▸ hball)
      · exact inBall_append G t (hw ▸ hball) (hv.symm ▸ endpoint_adj G i)
      · exact inBall_append G t (hw ▸ hball) (hv.symm ▸ (endpoint_adj G i).symm)
      · exact inBall_mono_succ G t _ _ (hv.symm ▸ hw ▸ hball)
    exact edgeRegion_mono G e ht (ball_in_region G e (orientedRoot_mem G e b) hvball)
omit [DecidableEq V] in
theorem edgePermutation_seen {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) {t : ℕ} (ht : t ≤ r) (i : G.edgeSet) :
    edgePermutation G a.iso i ∈ seen G t (orientedRoot G f c) ↔
      i ∈ seen G t (orientedRoot G e b) := by
  cases t with
  | zero => simp [seen]
  | succ t =>
    constructor
    · intro hi
      have hiK := (edgePermutation_internal G a.iso i).mp (seen_internal G ht hi)
      obtain ⟨w,hw,hball⟩ := (seen_ball G t _ _).mp hi
      rw [edgePermutation_val G a.iso hiK] at hw
      obtain ⟨z,hz,rfl⟩ := Sym2.mem_map.mp hw
      exact (seen_ball G t _ i).mpr ⟨z,hz,
        (regionPermutation_root_ball G a (by omega) (hiK z hz)).mp hball⟩
    · intro hi
      have hiK := seen_internal G ht hi
      obtain ⟨w,hw,hball⟩ := (seen_ball G t _ i).mp hi
      exact (seen_ball G t _ _).mpr ⟨regionPermutation G a.iso w,
        by rw [edgePermutation_val G a.iso hiK]; exact Sym2.mem_map.mpr ⟨w,hw,rfl⟩,
        (regionPermutation_root_ball G a (by omega) (hiK w hw)).mpr hball⟩
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem edgePermutation_center {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) : edgePermutation G a.iso e = f := by
  apply Subtype.ext
  rw [edgePermutation_val G a.iso (fun v hv => endpoint_mem_region G e r hv)]
  have hp : e.val = s(orientedRoot G e b,orientedRoot G e (!b)) := by
    cases b <;> simp only [orientedRoot, endpoint, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true]
    · exact (edge_endpoints G e).symm
    · exact (edge_endpoints G e).symm.trans Sym2.eq_swap
  rw [hp, Sym2.map_pair_eq, regionPermutation_root G a, regionPermutation_other G a]
  cases c <;> simp only [orientedRoot, endpoint, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, if_false, if_true]
  · exact edge_endpoints G f
  · exact Sym2.eq_swap.trans (edge_endpoints G f)
theorem edgePermutation_shared {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) {t : ℕ} (ht : t ≤ r) (i : G.edgeSet) :
    edgePermutation G a.iso i ∈ sharedEdges G t f ↔ i ∈ sharedEdges G t e := by
  have heq : edgePermutation G a.iso i = f ↔ i = e := by
    constructor
    · intro h
      exact (edgePermutation G a.iso).injective (h.trans (edgePermutation_center G a).symm)
    · intro h; subst i; exact edgePermutation_center G a
  have h1 := edgePermutation_seen G a ht i
  have h2 := edgePermutation_seen G (a.flip G) ht i
  rw [mem_sharedEdges, mem_sharedEdges]
  cases b <;> cases c <;>
    simp only [orientedRoot, endpoint, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true] at h1 h2 <;> tauto
end TreeGeometry
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
structure InputRelabeling {I : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] (P : ∀ i, FiniteProb (T i)) where
  coordinate : I ≃ I
  value : ∀ i, T i ≃ T (coordinate i)
  weight : ∀ i a, (P (coordinate i)).weight (value i a) = (P i).weight a
namespace InputRelabeling
variable {I : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] {P : ∀ i, FiniteProb (T i)}
    (a : InputRelabeling P)
def input : (∀ i, T i) ≃ (∀ i, T i) := a.coordinate.piCongr a.value
def observation : (∀ i, Option (T i)) ≃ (∀ i, Option (T i)) :=
  a.coordinate.piCongr (fun i => Equiv.optionCongr (a.value i))
theorem preserves : (FiniteProb.pi P).map a.input = FiniteProb.pi P := by
  ext x
  rw [FiniteProb.map_equiv_weight]
  change (∏ i, (P i).weight (a.input.symm x i)) = ∏ i, (P i).weight (x i)
  calc
    _ = ∏ i, (P (a.coordinate i)).weight (x (a.coordinate i)) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [input, Equiv.piCongr_symm_apply]
      exact (a.weight i ((a.value i).symm (x (a.coordinate i)))).symm.trans
        (congrArg (P (a.coordinate i)).weight ((a.value i).apply_symm_apply _))
    _ = _ := a.coordinate.prod_comp (fun i => (P i).weight (x i))
theorem observe (S R : Finset I) (h : ∀ i, a.coordinate i ∈ R ↔ i ∈ S)
    (x : ∀ i, T i) : observeInputs R (a.input x) = a.observation (observeInputs S x) := by
  funext j
  obtain ⟨i,rfl⟩ := a.coordinate.surjective j
  simp only [input, observation, Equiv.piCongr_apply_apply, observeInputs, h i]
  by_cases hi : i ∈ S <;> simp [hi]
end InputRelabeling
theorem viewHomogeneous_of_input_relabelings {I V E A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A]
    {T : I → Type*} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (U : V → (∀ i, T i) → Option A)
    (W : ℕ → V → Finset I) (F : ℕ → E → Finset I) (left right : E → V)
    (a : (E × Bool) → (E × Bool) → InputRelabeling P)
    (hu : ∀ s t ω, U (endpoint left right t.1 t.2) ((a s t).input ω) =
      U (endpoint left right s.1 s.2) ω)
    (hu' : ∀ s t ω, U (endpoint left right t.1 (!t.2)) ((a s t).input ω) =
      U (endpoint left right s.1 (!s.2)) ω)
    (hw : ∀ s t j i, (a s t).coordinate i ∈ W j (endpoint left right t.1 t.2) ↔
      i ∈ W j (endpoint left right s.1 s.2))
    (hw' : ∀ s t j i, (a s t).coordinate i ∈ W j (endpoint left right t.1 (!t.2)) ↔
      i ∈ W j (endpoint left right s.1 (!s.2)))
    (hf : ∀ s t j i, (a s t).coordinate i ∈ F j t.1 ↔ i ∈ F j s.1) :
    ViewHomogeneous (FiniteProb.pi P) U (fun j v => observeInputs (W j v))
      (fun j e => observeInputs (F j e)) left right := by
  intro s t
  exact ⟨{
    input := (a s t).input
    preserves := (a s t).preserves
    firstView := fun _ => (a s t).observation
    secondView := fun _ => (a s t).observation
    sharedView := fun _ => (a s t).observation
    outputFirst := hu s t
    outputSecond := hu' s t
    viewFirst := fun j ω => (a s t).observe _ _ (hw s t j) ω
    viewSecond := fun j ω => (a s t).observe _ _ (hw' s t j) ω
    viewShared := fun j ω => (a s t).observe _ _ (hf s t j) ω }⟩
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
abbrev EdgeMatrix (k : ℕ) := Fin k × Fin k → Bool
def transposeMatrix {k : ℕ} (M : EdgeMatrix k) : EdgeMatrix k := fun p => M p.swap
def matrixFlip (k : ℕ) (b : Bool) : EdgeMatrix k ≃ EdgeMatrix k where
  toFun M := if b then transposeMatrix M else M
  invFun M := if b then transposeMatrix M else M
  left_inv M := by cases b <;> rfl
  right_inv M := by cases b <;> rfl
structure NamedLocalView (V E : Type*) (k : ℕ) (Q : Type*) where
  root : V
  coin : Q
  edges : E → Option (V × V × EdgeMatrix k)
def renameEdgeDatum {V : Type*} {k : ℕ} (φ : V ≃ V) (b : Bool)
    (z : V × V × EdgeMatrix k) : V × V × EdgeMatrix k :=
  if b then (φ z.2.1,φ z.1,transposeMatrix z.2.2) else (φ z.1,φ z.2.1,z.2.2)
def LocalViewRenaming {V E : Type*} {k : ℕ} {Q : Type*}
    (x y : NamedLocalView V E k Q) : Prop :=
  ∃ (φ : V ≃ V) (ψ : E ≃ E) (flip : E → Bool),
    y.root = φ x.root ∧ y.coin = x.coin ∧
    ∀ i, y.edges (ψ i) = (x.edges i).map (renameEdgeDatum φ (flip i))
abbrev AnonymousLocalView (V E : Type*) (k : ℕ) (Q : Type*) :=
  Quot (@LocalViewRenaming V E k Q)
abbrev AnonymousRule (V E : Type*) (k : ℕ) (Q : Type*) :=
  AnonymousLocalView V E k Q → Option (Fin k)
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {Q : Type}
def namedLocalView (r : ℕ) (v : V) (ω : ∀ i, matrixPrivateType G k (fun _ => Q) i) :
    NamedLocalView V G.edgeSet k Q where
  root := v
  coin := ω (Sum.inr v)
  edges i := if i ∈ seen G r v then some (edgeLeft G i,edgeRight G i,ω (Sum.inl i)) else none
def runAnonymous (A : AnonymousRule V G.edgeSet k Q) (r : ℕ)
    (v : V) (ω : ∀ i, matrixPrivateType G k (fun _ => Q) i) : Option (Fin k) :=
  A (Quot.mk _ (namedLocalView G r v ω))
theorem runAnonymous_local (A : AnonymousRule V G.edgeSet k Q) (r : ℕ) (v : V) :
    ReadsOnly (runAnonymous G A r v) (privateReads (seen G r) v) := by
  intro x y h
  have hc : x (Sum.inr v) = y (Sum.inr v) := h _ (by simp [privateReads])
  have he : (namedLocalView G r v x).edges = (namedLocalView G r v y).edges := by
    funext i
    by_cases hi : i ∈ seen G r v
    · have hxy := h (Sum.inl i) (by simp [privateReads, rawView, hi])
      simp only [namedLocalView, hi, if_true, hxy]
    · simp only [namedLocalView, hi, if_false]
  have hv : namedLocalView G r v x = namedLocalView G r v y := by
    exact congrArg₂ (fun coin edges => (⟨v,coin,edges⟩ : NamedLocalView V G.edgeSet k Q)) hc he
  exact congrArg (fun z => A (Quot.mk _ z)) hv
theorem runAnonymous_zero_same_coin (A : AnonymousRule V G.edgeSet k Q) (v w : V)
    (x y : ∀ i, matrixPrivateType G k (fun _ => Q) i)
    (hc : x (Sum.inr v) = y (Sum.inr w)) :
    runAnonymous G A 0 v x = runAnonymous G A 0 w y := by
  apply congrArg A
  apply Quot.sound
  refine ⟨Equiv.swap v w,Equiv.refl _,fun _ => false,?_,hc.symm,?_⟩
  · simp [namedLocalView]
  · intro i; simp [namedLocalView, seen]
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type*} (G : SimpleGraph V) {k : ℕ}
def crossCliqueAdj (M : G.edgeSet → EdgeMatrix k)
    (x y : V × Fin k) : Prop :=
  ∃ e, (edgeLeft G e = x.1 ∧ edgeRight G e = y.1 ∧ M e (x.2,y.2) = true) ∨
    (edgeRight G e = x.1 ∧ edgeLeft G e = y.1 ∧ M e (y.2,x.2) = true)
theorem crossCliqueAdj_symm (M : G.edgeSet → EdgeMatrix k)
    {x y : V × Fin k} (h : crossCliqueAdj G M x y) : crossCliqueAdj G M y x := by
  rcases h with ⟨e,h | h⟩
  · exact ⟨e,Or.inr ⟨h.2.1,h.1,h.2.2⟩⟩
  · exact ⟨e,Or.inl ⟨h.2.1,h.1,h.2.2⟩⟩
theorem crossCliqueAdj_skeleton (M : G.edgeSet → EdgeMatrix k)
    {x y : V × Fin k} (h : crossCliqueAdj G M x y) : G.Adj x.1 y.1 := by
  rcases h with ⟨e,h | h⟩
  · rw [← h.1,← h.2.1]; exact endpoint_adj G e
  · rw [← h.1,← h.2.1]; exact (endpoint_adj G e).symm
def cliqueBlowup (M : G.edgeSet → EdgeMatrix k) : SimpleGraph (V × Fin k) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ crossCliqueAdj G M x y
  symm := ⟨by
    intro x y h
    rcases h with h | h
    · exact Or.inl ⟨h.1.symm,Ne.symm h.2⟩
    · exact Or.inr (crossCliqueAdj_symm G M h)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | h
    · exact h.2 rfl
    · exact G.irrefl (crossCliqueAdj_skeleton G M h)⟩
def vertexClique (v : V) : Set (V × Fin k) := {x | x.1 = v}
theorem vertexClique_isClique (M : G.edgeSet → EdgeMatrix k) (v : V) :
    (cliqueBlowup G M).IsClique (vertexClique v) := by
  intro x hx y hy hxy
  apply Or.inl
  refine ⟨hx.trans hy.symm,?_⟩
  intro h
  exact hxy (Prod.ext (hx.trans hy.symm) h)
theorem blowup_adj_skeleton (M : G.edgeSet → EdgeMatrix k)
    {x y : V × Fin k} (h : (cliqueBlowup G M).Adj x y) :
    x.1 = y.1 ∨ G.Adj x.1 y.1 :=
  h.elim (fun h => Or.inl h.1) (fun h => Or.inr (crossCliqueAdj_skeleton G M h))
theorem blowup_ball_skeleton (M : G.edgeSet → EdgeMatrix k) (t : ℕ)
    (x y : V × Fin k) (h : InBall (cliqueBlowup G M) t x y) :
    InBall G t x.1 y.1 := by
  induction t generalizing x y with
  | zero => exact congrArg Prod.fst h
  | succ t ih =>
    rcases h with h | ⟨z,hxz,hzy⟩
    · exact Or.inl (congrArg Prod.fst h)
    · have hz := ih z y hzy
      rcases blowup_adj_skeleton G M hxz with h | h
      · rw [← h] at hz
        exact inBall_mono_succ G t x.1 y.1 hz
      · exact Or.inr ⟨z.1,h,hz⟩
theorem selected_matrix_edge (M : G.edgeSet → EdgeMatrix k) (e : G.edgeSet)
    (a b : Fin k) (h : M e (a,b) = true) :
    (cliqueBlowup G M).Adj (edgeLeft G e,a) (edgeRight G e,b) :=
  Or.inr ⟨e,Or.inl ⟨rfl,rfl,h⟩⟩
theorem repaired_clique_unique (M : G.edgeSet → EdgeMatrix k) (S : Set (V × Fin k))
    (v : V) {a b : Fin k}
    (ha : (v,a) ∈ repair (cliqueBlowup G M) S)
    (hb : (v,b) ∈ repair (cliqueBlowup G M) S) : a = b := by
  have h := clique_independent_at_most_one (cliqueBlowup G M)
    (vertexClique_isClique G M v) (repair_independent _ S)
    (show (v,a) ∈ vertexClique v from rfl) ha
    (show (v,b) ∈ vertexClique v from rfl) hb
  exact congrArg Prod.snd h
def repairedLabel (M : G.edgeSet → EdgeMatrix k) (S : Set (V × Fin k)) (v : V) :
    Option (Fin k) :=
  if h : ∃ a, (v,a) ∈ repair (cliqueBlowup G M) S then some h.choose else none
theorem repairedLabel_some (M : G.edgeSet → EdgeMatrix k) (S : Set (V × Fin k))
    (v : V) (a : Fin k) :
    repairedLabel G M S v = some a ↔ (v,a) ∈ repair (cliqueBlowup G M) S := by
  unfold repairedLabel
  split_ifs with h
  · constructor
    · intro he; exact (Option.some.inj he) ▸ h.choose_spec
    · intro ha
      exact congrArg some (repaired_clique_unique G M S v h.choose_spec ha)
  · simp only [reduceCtorEq, false_iff]
    exact fun ha => h ⟨a,ha⟩
theorem repairedLabel_occupies (M : G.edgeSet → EdgeMatrix k) (S : Set (V × Fin k))
    (v : V) : repairedLabel G M S v ≠ none ↔
      Occupies (vertexClique v) (repair (cliqueBlowup G M) S) := by
  unfold repairedLabel
  split_ifs with h
  · simp only [ne_eq, Option.some_ne_none, not_false_eq_true, true_iff]
    exact ⟨(v,h.choose),rfl,h.choose_spec⟩
  · simp only [ne_eq, not_true_eq_false, false_iff]
    rintro ⟨⟨w,a⟩,hw,ha⟩
    exact h ⟨a,hw ▸ ha⟩
theorem repairedLabel_noConflict (M : G.edgeSet → EdgeMatrix k)
    (S : Set (V × Fin k)) (e : G.edgeSet) :
    ¬selectedConflict (fun M a b => M (a,b)=true)
      (M e,repairedLabel G M S (edgeLeft G e),repairedLabel G M S (edgeRight G e)) := by
  unfold selectedConflict
  generalize hl : repairedLabel G M S (edgeLeft G e) = l
  generalize hr : repairedLabel G M S (edgeRight G e) = r
  cases l with
  | none => simp
  | some a =>
    cases r with
    | none => simp
    | some b =>
      intro hab
      have ha := (repairedLabel_some G M S (edgeLeft G e) a).mp hl
      have hb := (repairedLabel_some G M S (edgeRight G e) b).mp hr
      exact ha.2 _ (selected_matrix_edge G M e a b hab) hb.1
end TreeGeometry
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
theorem uniform_map_equiv {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] (e : A ≃ B) : (uniform A).map e = uniform B := by
  ext b
  rw [map_equiv_weight]
  simp only [uniform,Fintype.card_congr e]
theorem pi_uniform {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    pi (fun i => uniform (A i)) = uniform (∀ i, A i) := by
  ext x
  simp only [pi,uniform,Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]
def additiveFiberSplit {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) :
    A ≃ B × {a : A // f a = 0} where
  toFun a := (f a,⟨a-(hf (f a)).choose,by simp [(hf (f a)).choose_spec]⟩)
  invFun z := (hf z.1).choose + z.2.val
  left_inv a := by simp
  right_inv z := by
    apply Prod.ext
    · simp [(hf z.1).choose_spec,z.2.property]
    · apply Subtype.ext
      simp [(hf z.1).choose_spec,z.2.property]
theorem uniform_map_surjective_addHom {A B : Type*}
    [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) :
    (uniform A).map f = uniform B := by
  ext b
  letI : Nonempty {a : A // f a = 0} := ⟨⟨0,map_zero f⟩⟩
  change (uniform A).prob (fun a => f a = b) = _
  simpa only [additiveFiberSplit,uniform,one_div,Equiv.coe_fn_mk] using
    uniform_first_coordinate (additiveFiberSplit f hf) b
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def lowerHalf (m : ℕ) (i : Fin m) : Fin (2*m) := ⟨i.val,by omega⟩
def upperHalf (m : ℕ) (i : Fin m) : Fin (2*m) := ⟨m+i.val,by omega⟩
def directedBlockPosition (m : ℕ) (z : Bool × (Fin m × Fin m)) :
    Fin (2*m) × Fin (2*m) :=
  if z.1 then (upperHalf m z.2.2,lowerHalf m z.2.1)
    else (lowerHalf m z.2.1,upperHalf m z.2.2)
theorem directedBlockPosition_injective (m : ℕ) :
    Function.Injective (directedBlockPosition m) := by
  rintro ⟨b,p⟩ ⟨c,q⟩ h
  cases b <;> cases c
  · have h₁ := congrArg (fun x => x.1.val) h
    have h₂ := congrArg (fun x => x.2.val) h
    simp only [directedBlockPosition,Bool.false_eq_true,if_false,lowerHalf,upperHalf,Prod.fst,Prod.snd] at h₁ h₂
    exact Prod.ext rfl (Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_left_cancel h₂)))
  · have h₁ := congrArg (fun x => x.1.val) h
    simp only [directedBlockPosition,Bool.false_eq_true,if_false,if_true,lowerHalf,upperHalf,Prod.fst,Prod.snd] at h₁
    have hp := p.1.isLt
    omega
  · have h₁ := congrArg (fun x => x.1.val) h
    simp only [directedBlockPosition,Bool.false_eq_true,if_false,if_true,lowerHalf,upperHalf,Prod.fst,Prod.snd] at h₁
    have hq := q.1.isLt
    omega
  · have h₁ := congrArg (fun x => x.1.val) h
    have h₂ := congrArg (fun x => x.2.val) h
    simp only [directedBlockPosition,if_true,lowerHalf,upperHalf,Prod.fst,Prod.snd] at h₁ h₂
    exact Prod.ext rfl (Prod.ext (Fin.ext h₂) (Fin.ext (Nat.add_left_cancel h₁)))
def blockRestriction {E : Type*} (m : ℕ) :
    (E → Fin (2*m) × Fin (2*m) → ZMod 2) →+
      ((E × Bool) → Fin m × Fin m → ZMod 2) where
  toFun x eb p := x eb.1 (directedBlockPosition m (eb.2,p))
  map_zero' := rfl
  map_add' _ _ := rfl
theorem blockRestriction_surjective {E : Type*} (m : ℕ) :
    Function.Surjective (blockRestriction (E := E) m) := by
  intro y
  refine ⟨fun e => Function.extend (directedBlockPosition m)
    (fun bp => y (e,bp.1) bp.2) (fun _ => 0),?_⟩
  funext eb p
  change Function.extend (directedBlockPosition m)
    (fun bp => y (eb.1,bp.1) bp.2) (fun _ => 0)
      (directedBlockPosition m (eb.2,p)) = _
  exact (directedBlockPosition_injective m).extend_apply _ _ (eb.2,p)
def endpointSum {J V A : Type*} [Fintype J] [AddCommGroup A]
    (endpoint : J → V) : (J → A) →+ (V → A) where
  toFun x v := ∑ j, if endpoint j = v then x j else 0
  map_zero' := by ext v; simp
  map_add' := by
    intro x y; ext v
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : endpoint j = v <;> simp [h]
theorem endpointSum_surjective {J V A : Type*} [Fintype J] [AddCommGroup A]
    (endpoint : J → V) (h : Function.Surjective endpoint) :
    Function.Surjective (endpointSum (A := A) endpoint) := by
  let chooseSource : V → J := fun v => (h v).choose
  have hs (v : V) : endpoint (chooseSource v) = v := (h v).choose_spec
  intro y
  refine ⟨fun j => if j = chooseSource (endpoint j) then y (endpoint j) else 0,?_⟩
  funext v
  change (∑ j, if endpoint j = v then
    (if j = chooseSource (endpoint j) then y (endpoint j) else 0) else 0) = y v
  rw [Finset.sum_eq_single (chooseSource v)]
  · simp [hs]
  · intro j _ hj
    by_cases he : endpoint j = v
    · simp [he,hj]
    · simp [he]
  · simp
def bitGroupEquiv : Bool ≃ ZMod 2 :=
  Fintype.equivOfCardEq (by simp [ZMod.card])
def matrixBitGroupEquiv {E : Type*} (m : ℕ) :
    (E → EdgeMatrix (2*m)) ≃ (E → Fin (2*m) × Fin (2*m) → ZMod 2) where
  toFun x e p := bitGroupEquiv (x e p)
  invFun x e p := bitGroupEquiv.symm (x e p)
  left_inv x := by ext e p; exact bitGroupEquiv.symm_apply_apply _
  right_inv x := by ext e p; exact bitGroupEquiv.apply_symm_apply _
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
def outgoingEndpoint (eb : G.edgeSet × Bool) : V :=
  if eb.2 then edgeRight G eb.1 else edgeLeft G eb.1
theorem outgoingEndpoint_surjective (hdegree : ∀ v, 0 < G.degree v) :
    Function.Surjective (outgoingEndpoint G) := by
  intro v
  have hc : 0 < (Finset.univ.filter
      (edgeIncident (edgeLeft G) (edgeRight G) v)).card := by
    rw [incident_card_eq_degree G v]; exact hdegree v
  obtain ⟨e,he⟩ := Finset.card_pos.mp hc
  rcases (Finset.mem_filter.mp he).2 with hl | hr
  · exact ⟨(e,false),hl⟩
  · exact ⟨(e,true),hr⟩
def vertexBlockSum (m : ℕ) :
    (G.edgeSet → Fin (2*m) × Fin (2*m) → ZMod 2) →+
      (V → Fin m × Fin m → ZMod 2) :=
  (endpointSum (A := Fin m × Fin m → ZMod 2) (outgoingEndpoint G)).comp
    (blockRestriction m)
def extractedBlockStrings (m : ℕ) (M : G.edgeSet → EdgeMatrix (2*m)) :
    V → Fin m × Fin m → ZMod 2 :=
  vertexBlockSum G m (matrixBitGroupEquiv m M)
theorem extractedBlockStrings_jointly_uniform (m : ℕ)
    (hdegree : ∀ v, 0 < G.degree v) :
    (FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin (2*m) × Fin (2*m)))).map
      (extractedBlockStrings G m) = FiniteProb.uniform (V → Fin m × Fin m → ZMod 2) := by
  have hb : FiniteProb.fairBits (Fin (2*m) × Fin (2*m)) =
      FiniteProb.uniform (EdgeMatrix (2*m)) := FiniteProb.pi_uniform
  rw [hb,FiniteProb.pi_uniform]
  change (FiniteProb.uniform (G.edgeSet → EdgeMatrix (2*m))).map
    (fun M => vertexBlockSum G m (matrixBitGroupEquiv m M)) = _
  rw [← FiniteProb.map_comp,FiniteProb.uniform_map_equiv]
  apply FiniteProb.uniform_map_surjective_addHom
  exact (endpointSum_surjective (outgoingEndpoint G) (outgoingEndpoint_surjective G hdegree)).comp
    (blockRestriction_surjective m)
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
structure UniformLocalProtocol (n : ℕ) (Tape State : Type*) where
  init : Fin n → Finset (Fin n) → Tape → State
  step : ℕ → Fin n → Tape → State → Finset (Fin n × State) → State
  output : Fin n → State → Bool
namespace UniformLocalProtocol
variable {n : ℕ} {Tape State V : Type*} [Fintype V]
    (A : UniformLocalProtocol n Tape State)
def neighbors (G : SimpleGraph V) (ids : V → Fin n) (v : V) : Finset (Fin n) :=
  (Finset.univ.filter (G.Adj v)).image ids
def run (G : SimpleGraph V) (ids : V → Fin n) (W : Fin n → Tape) : ℕ → V → State
  | 0,v => A.init (ids v) (neighbors G ids v) (W (ids v))
  | t+1,v => A.step t (ids v) (W (ids v)) (run G ids W t v)
      ((Finset.univ.filter (G.Adj v)).image (fun u => (ids u,run G ids W t u)))
def candidates (G : SimpleGraph V) (ids : V → Fin n) (W : Fin n → Tape)
    (t : ℕ) : Set V := {v | A.output (ids v) (A.run G ids W t v) = true}
omit A in
theorem neighbors_eq_of_ids {G : SimpleGraph V} {x y : V → Fin n} {v : V}
    (h : ∀ u, G.Adj v u → x u = y u) : neighbors G x v = neighbors G y v := by
  apply Finset.image_congr
  intro u hu
  exact h u (Finset.mem_filter.mp hu).2
theorem run_local (G : SimpleGraph V) (t : ℕ) (v : V)
    (x y : V → Fin n) (W : Fin n → Tape)
    (h : ∀ u, InBall G (t+1) v u → x u = y u) :
    A.run G x W t v = A.run G y W t v := by
  induction t generalizing v with
  | zero =>
    have hv := h v (inBall_self G 1 v)
    have hn : neighbors G x v = neighbors G y v :=
      neighbors_eq_of_ids (fun u hu => h u (Or.inr ⟨u,hu,rfl⟩))
    simp only [run,hv,hn]
  | succ t ih =>
    have hv := h v (inBall_self G (t+1+1) v)
    have hs := ih v (fun u hu => h u (inBall_mono_succ G (t+1) v u hu))
    have hm :
        (Finset.univ.filter (G.Adj v)).image (fun u => (x u,A.run G x W t u)) =
        (Finset.univ.filter (G.Adj v)).image (fun u => (y u,A.run G y W t u)) := by
      apply Finset.image_congr
      intro u hu
      have hvu := (Finset.mem_filter.mp hu).2
      have hid := h u (Or.inr ⟨u,hvu,inBall_self G (t+1) u⟩)
      exact Prod.ext hid (ih u (fun w hw => h w (Or.inr ⟨u,hvu,hw⟩)))
    simp only [run,hv,hs,hm]
theorem candidates_local (G : SimpleGraph V) (t : ℕ) (v : V)
    (x y : V → Fin n) (W : Fin n → Tape)
    (h : ∀ u, InBall G (t+1) v u → x u = y u) :
    v ∈ A.candidates G x W t ↔ v ∈ A.candidates G y W t := by
  have hv := h v (inBall_self G (t+1) v)
  simp only [candidates,Set.mem_setOf_eq,hv,A.run_local G t v x y W h]
theorem completed_ID_simulation (G : SimpleGraph (Fin n)) (t : ℕ) (v : Fin n)
    (ids : Fin n → Fin n) (W : Fin n → Tape)
    (hinj : Set.InjOn ids {u | InBall G (t+1) v u}) :
    A.run G (completeIDs {u | InBall G (t+1) v u} ids) W t v =
      A.run G ids W t v := by
  apply A.run_local
  intro u hu
  exact completeIDs_agrees _ ids hinj u hu
omit A in
theorem neighborImage_transport {U B : Type*} [Fintype U] [DecidableEq B]
    (G : SimpleGraph V) (H : SimpleGraph U) (φ : V ≃ U)
    (v : V) (f : V → B) (g : U → B)
    (hrow : ∀ u, G.Adj v u ↔ H.Adj (φ v) (φ u))
    (hdata : ∀ u, G.Adj v u → f u = g (φ u)) :
    (Finset.univ.filter (G.Adj v)).image f =
      (Finset.univ.filter (H.Adj (φ v))).image g := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,huz⟩ := Finset.mem_image.mp hz
    have ha := (Finset.mem_filter.mp hu).2
    exact Finset.mem_image.mpr ⟨φ u,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(hrow u).mp ha⟩,(hdata u ha).symm.trans huz⟩
  · intro hz
    obtain ⟨u,hu,huz⟩ := Finset.mem_image.mp hz
    have ha : G.Adj v (φ.symm u) :=
      (hrow (φ.symm u)).mpr (by simpa using (Finset.mem_filter.mp hu).2)
    have hd := hdata (φ.symm u) ha
    rw [φ.apply_symm_apply] at hd
    exact Finset.mem_image.mpr ⟨φ.symm u,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ha⟩,hd.trans huz⟩
theorem run_transport {U : Type*} [Fintype U] (G : SimpleGraph V) (H : SimpleGraph U) (φ : V ≃ U)
    (ids : V → Fin n) (ids' : U → Fin n) (W : Fin n → Tape) (t : ℕ) (v : V)
    (hids : ∀ u, InBall G (t+1) v u → ids u = ids' (φ u))
    (hrows : ∀ u, InBall G t v u → ∀ w,
      G.Adj u w ↔ H.Adj (φ u) (φ w)) :
    A.run G ids W t v = A.run H ids' W t (φ v) := by
  induction t generalizing v with
  | zero =>
    have hv := hids v (inBall_self G 1 v)
    have hr := hrows v rfl
    have hn : neighbors G ids v = neighbors H ids' (φ v) :=
      neighborImage_transport G H φ v ids ids' hr
        (fun u hu => hids u (Or.inr ⟨u,hu,rfl⟩))
    simp only [run,hv,hn]
  | succ t ih =>
    have hv := hids v (inBall_self G (t+1+1) v)
    have hr := hrows v (inBall_self G (t+1) v)
    have hs := ih v
      (fun u hu => hids u (inBall_mono_succ G (t+1) v u hu))
      (fun u hu => hrows u (inBall_mono_succ G t v u hu))
    have hn :
        (Finset.univ.filter (G.Adj v)).image (fun u => (ids u,A.run G ids W t u)) =
        (Finset.univ.filter (H.Adj (φ v))).image
          (fun u => (ids' u,A.run H ids' W t u)) := by
      apply neighborImage_transport G H φ v _ _ hr
      intro u hu
      refine Prod.ext (hids u (Or.inr ⟨u,hu,inBall_self G (t+1) u⟩)) ?_
      exact ih u (fun w hw => hids w (Or.inr ⟨u,hu,hw⟩))
        (fun w hw => hrows w (Or.inr ⟨u,hu,hw⟩))
    simp only [run,hv,hs,hn]
theorem candidates_transport {U : Type*} [Fintype U] (G : SimpleGraph V) (H : SimpleGraph U) (φ : V ≃ U)
    (ids : V → Fin n) (ids' : U → Fin n) (W : Fin n → Tape) (t : ℕ) (v : V)
    (hids : ∀ u, InBall G (t+1) v u → ids u = ids' (φ u))
    (hrows : ∀ u, InBall G t v u → ∀ w,
      G.Adj u w ↔ H.Adj (φ u) (φ w)) :
    v ∈ A.candidates G ids W t ↔ φ v ∈ A.candidates H ids' W t := by
  have hv := hids v (inBall_self G (t+1) v)
  simp only [candidates,Set.mem_setOf_eq,hv,A.run_transport G H φ ids ids' W t v hids hrows]
end UniformLocalProtocol
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
abbrev EdgeDatum (V : Type*) (k : ℕ) := V × V × EdgeMatrix k
def datumSkeleton {V : Type*} {k : ℕ} (z : EdgeDatum V k) (v w : V) : Prop :=
  (z.1 = v ∧ z.2.1 = w) ∨ (z.2.1 = v ∧ z.1 = w)
def datumCross {V : Type*} {k : ℕ} (z : EdgeDatum V k)
    (x y : V × Fin k) : Prop :=
  (z.1 = x.1 ∧ z.2.1 = y.1 ∧ z.2.2 (x.2,y.2) = true) ∨
    (z.2.1 = x.1 ∧ z.1 = y.1 ∧ z.2.2 (y.2,x.2) = true)
theorem datumSkeleton_rename {V : Type*} {k : ℕ} (φ : V ≃ V) (b : Bool)
    (z : EdgeDatum V k) (v w : V) :
    datumSkeleton (renameEdgeDatum φ b z) (φ v) (φ w) ↔ datumSkeleton z v w := by
  cases b <;> simp [datumSkeleton,renameEdgeDatum,or_comm,and_comm]
theorem datumCross_rename {V : Type*} {k : ℕ} (φ : V ≃ V) (b : Bool)
    (z : EdgeDatum V k) (x y : V × Fin k) :
    datumCross (renameEdgeDatum φ b z) (φ x.1,x.2) (φ y.1,y.2) ↔ datumCross z x y := by
  cases b <;> simp [datumCross,renameEdgeDatum,transposeMatrix,or_comm]
def hasDatum {V E : Type*} {k : ℕ} {Q : Type*}
    (x : NamedLocalView V E k Q) (P : EdgeDatum V k → Prop) : Prop :=
  ∃ e, ∃ z, x.edges e = some z ∧ P z
theorem hasDatum_rename {V E : Type*} {k : ℕ} {Q : Type*}
    {x y : NamedLocalView V E k Q} (φ : V ≃ V) (ψ : E ≃ E) (flip : E → Bool)
    (h : ∀ e, y.edges (ψ e) = (x.edges e).map (renameEdgeDatum φ (flip e)))
    (P P' : EdgeDatum V k → Prop)
    (hP : ∀ e z, P' (renameEdgeDatum φ (flip e) z) ↔ P z) :
    hasDatum y P' ↔ hasDatum x P := by
  have he (e : E) : (∃ z, y.edges (ψ e) = some z ∧ P' z) ↔
      ∃ z, x.edges e = some z ∧ P z := by
    rw [h e]
    cases hx : x.edges e with
    | none => simp
    | some z => simpa using hP e z
  constructor
  · rintro ⟨e,hz⟩
    refine ⟨ψ.symm e,(he (ψ.symm e)).mp ?_⟩
    simpa only [ψ.apply_symm_apply] using hz
  · rintro ⟨e,hz⟩
    exact ⟨ψ e,(he e).mpr hz⟩
def snapshotSkeleton {V E : Type*} {k : ℕ} {Q : Type*}
    (x : NamedLocalView V E k Q) : SimpleGraph V where
  Adj v w := v ≠ w ∧ hasDatum x (fun z => datumSkeleton z v w)
  symm := ⟨by
    rintro v w ⟨hne,e,z,he,hz⟩
    refine ⟨hne.symm,e,z,he,?_⟩
    exact hz.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
def snapshotBlowup {V E : Type*} {k : ℕ} {Q : Type*}
    (x : NamedLocalView V E k Q) : SimpleGraph (V × Fin k) where
  Adj v w := (v.1 = w.1 ∧ v.2 ≠ w.2) ∨
    (v.1 ≠ w.1 ∧ hasDatum x (fun z => datumCross z v w))
  symm := ⟨by
    rintro v w (h | ⟨hne,e,z,he,hz⟩)
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · refine Or.inr ⟨hne.symm,e,z,he,?_⟩
      exact hz.elim (fun h => Or.inr ⟨h.2.1,h.1,h.2.2⟩)
        (fun h => Or.inl ⟨h.2.1,h.1,h.2.2⟩)⟩
  loopless := ⟨by
    intro v h
    rcases h with h | h
    · exact h.2 rfl
    · exact h.1 rfl⟩
def cliqueVertexRename {V : Type*} (k : ℕ) (φ : V ≃ V) :
    (V × Fin k) ≃ (V × Fin k) := Equiv.prodCongr φ (Equiv.refl _)
theorem snapshotSkeleton_rename {V E : Type*} {k : ℕ} {Q : Type*}
    {x y : NamedLocalView V E k Q} (φ : V ≃ V) (ψ : E ≃ E) (flip : E → Bool)
    (h : ∀ e, y.edges (ψ e) = (x.edges e).map (renameEdgeDatum φ (flip e))) (v w : V) :
    (snapshotSkeleton y).Adj (φ v) (φ w) ↔ (snapshotSkeleton x).Adj v w := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [φ.injective.ne_iff]
  exact and_congr_right (fun _ => hasDatum_rename φ ψ flip h _ _
    (fun e z => datumSkeleton_rename φ (flip e) z v w))
theorem snapshotBlowup_rename {V E : Type*} {k : ℕ} {Q : Type*}
    {x y : NamedLocalView V E k Q} (φ : V ≃ V) (ψ : E ≃ E) (flip : E → Bool)
    (h : ∀ e, y.edges (ψ e) = (x.edges e).map (renameEdgeDatum φ (flip e)))
    (v w : V × Fin k) :
    (snapshotBlowup y).Adj (cliqueVertexRename k φ v) (cliqueVertexRename k φ w) ↔
      (snapshotBlowup x).Adj v w := by
  change ((φ v.1 = φ w.1 ∧ v.2 ≠ w.2) ∨
    (φ v.1 ≠ φ w.1 ∧ hasDatum y (fun z => datumCross z (φ v.1,v.2) (φ w.1,w.2)))) ↔ _
  simp only [φ.injective.eq_iff,φ.injective.ne_iff]
  exact or_congr Iff.rfl (and_congr_right (fun _ => hasDatum_rename φ ψ flip h _ _
    (fun e z => datumCross_rename φ (flip e) z v w)))
def datumBlockString {V : Type*} (m : ℕ) (v : V) (z : EdgeDatum V (2*m)) :
    Fin m × Fin m → ZMod 2 := fun p =>
  (if z.1 = v then bitGroupEquiv (z.2.2 (directedBlockPosition m (false,p))) else 0) +
    (if z.2.1 = v then bitGroupEquiv (z.2.2 (directedBlockPosition m (true,p))) else 0)
theorem datumBlockString_rename {V : Type*} (m : ℕ) (φ : V ≃ V) (b : Bool)
    (v : V) (z : EdgeDatum V (2*m)) :
    datumBlockString m (φ v) (renameEdgeDatum φ b z) = datumBlockString m v z := by
  funext p
  cases b <;> simp [datumBlockString,renameEdgeDatum,transposeMatrix,
    directedBlockPosition,add_comm]
def snapshotBlockStrings {V E : Type*} [Fintype E] (m : ℕ) {Q : Type*}
    (x : NamedLocalView V E (2*m) Q) (v : V) : Fin m × Fin m → ZMod 2 :=
  ∑ e, (x.edges e).elim 0 (datumBlockString m v)
theorem snapshotBlockStrings_rename {V E : Type*} [Fintype E] (m : ℕ) {Q : Type*}
    {x y : NamedLocalView V E (2*m) Q} (φ : V ≃ V) (ψ : E ≃ E) (flip : E → Bool)
    (h : ∀ e, y.edges (ψ e) = (x.edges e).map (renameEdgeDatum φ (flip e))) (v : V) :
    snapshotBlockStrings m y (φ v) = snapshotBlockStrings m x v := by
  unfold snapshotBlockStrings
  rw [← ψ.sum_comp (fun e => (y.edges e).elim 0 (datumBlockString m (φ v)))]
  apply Finset.sum_congr rfl
  intro e _
  rw [h e]
  cases x.edges e with
  | none => rfl
  | some z => exact datumBlockString_rename m φ (flip e) v z
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
variable {Ω : Type*} [Fintype Ω] (μ : FiniteProb Ω)
theorem collision_probability_le {ID : Type*} [Fintype ID]
    (X Y : Ω → ID) (c : ℝ)
    (hind : ∀ a b, μ.prob (fun ω => X ω = a ∧ Y ω = b) =
      μ.prob (fun ω => X ω = a) * μ.prob (fun ω => Y ω = b))
    (hpoint : ∀ a, μ.prob (fun ω => X ω = a) ≤ c) :
    μ.prob (fun ω => X ω = Y ω) ≤ c := by
  have heq : μ.prob (fun ω => X ω = Y ω) =
      ∑ a, μ.prob (fun ω => X ω = a ∧ Y ω = a) := by
    unfold FiniteProb.prob
    rw [← μ.expect_sum]
    apply μ.expect_congr
    intro ω
    by_cases h : X ω = Y ω
    · simp [bit, h]
    · have hh (a : ID) : ¬(X ω = a ∧ Y ω = a) := by
        rintro ⟨hx, hy⟩
        exact h (hx.trans hy.symm)
      simp [bit, h, hh]
  have hsum : (∑ a, μ.prob (fun ω => Y ω = a)) = 1 := by
    unfold FiniteProb.prob
    rw [← μ.expect_sum]
    simp [bit]
  rw [heq]
  calc
    _ = ∑ a, μ.prob (fun ω => X ω = a) * μ.prob (fun ω => Y ω = a) := by
      simp only [hind]
    _ ≤ ∑ a, c * μ.prob (fun ω => Y ω = a) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_right (hpoint a) (μ.prob_nonneg _)
    _ = c := by rw [← Finset.mul_sum, hsum, mul_one]
theorem local_collision_bound {I ID : Type*} [Fintype I]
    (X : I → Ω → ID) (n : ℕ) (hn : 0 < n)
    (hpair : ∀ i j, i ≠ j → μ.prob (fun ω => X i ω = X j ω) ≤ 2 / (n : ℝ)) :
    μ.prob (fun ω => ¬Function.Injective (fun i => X i ω)) ≤
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) / (n : ℝ) := by
  let pairs : Finset (I × I) := Finset.univ.offDiag
  have hpoint (ω : Ω) :
      2 * bit (¬Function.Injective (fun i => X i ω)) ≤
        ∑ p ∈ pairs, bit (X p.1 ω = X p.2 ω) := by
    by_cases hinj : Function.Injective (fun i => X i ω)
    · simp only [bit, not_true_eq_false, hinj, if_false, mul_zero]
      exact Finset.sum_nonneg (fun p _ => bit_nonneg _)
    · obtain ⟨i, j, heq, hne⟩ : ∃ i j, X i ω = X j ω ∧ i ≠ j := by
        unfold Function.Injective at hinj
        push_neg at hinj
        exact hinj
      have hp : (i, j) ≠ (j, i) := by
        intro h
        exact hne (congrArg Prod.fst h)
      have hsub : ({(i, j), (j, i)} : Finset (I × I)) ⊆ pairs := by
        intro p hp'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
        rcases hp' with rfl | rfl <;> simp [pairs, hne, hne.symm]
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => bit_nonneg (X p.1 ω = X p.2 ω))
      have hsmall : (∑ p ∈ ({(i, j), (j, i)} : Finset (I × I)),
          bit (X p.1 ω = X p.2 ω)) = 2 := by
        rw [Finset.sum_pair hp]
        simp only [Prod.fst, Prod.snd, bit, if_pos heq, if_pos heq.symm]
        norm_num
      rw [hsmall] at hs
      simpa only [bit, if_pos hinj, mul_one] using hs
  have hmean := μ.expect_mono hpoint
  rw [μ.expect_mul, μ.expect_sum] at hmean
  have hsum : (∑ p ∈ pairs, μ.prob (fun ω => X p.1 ω = X p.2 ω)) ≤
      (pairs.card : ℝ) * (2 / (n : ℝ)) := by
    calc
      _ ≤ ∑ _p ∈ pairs, 2 / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact hpair p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      _ = _ := by simp
  have hcast : (pairs.card : ℝ) =
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) := by
    have hle : Fintype.card I ≤ Fintype.card I * Fintype.card I := Nat.le_mul_self _
    simp only [pairs, Finset.offDiag_card, Finset.card_univ, Nat.cast_sub hle,
      Nat.cast_mul]
    ring
  rw [hcast] at hsum
  change 2 * μ.prob (fun ω => ¬Function.Injective (fun i => X i ω)) ≤ _ at hmean
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := hmean.trans hsum
  rw [← mul_div_assoc] at h
  have hh := (le_div_iff₀ hn').mp h
  apply (le_div_iff₀ hn').mpr
  nlinarith
theorem local_collision_bound_of_pairwise_independent {I ID : Type*}
    [Fintype I] [Fintype ID] (X : I → Ω → ID) (n : ℕ) (hn : 0 < n)
    (hind : ∀ i j, i ≠ j → ∀ a b,
      μ.prob (fun ω => X i ω = a ∧ X j ω = b) =
        μ.prob (fun ω => X i ω = a) * μ.prob (fun ω => X j ω = b))
    (hpoint : ∀ i a, μ.prob (fun ω => X i ω = a) ≤ 2 / (n : ℝ)) :
    μ.prob (fun ω => ¬Function.Injective (fun i => X i ω)) ≤
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) / (n : ℝ) := by
  apply local_collision_bound μ X n hn
  intro i j hij
  exact collision_probability_le μ (X i) (X j) (2 / (n : ℝ))
    (hind i j hij) (hpoint i)
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def wordIdentifierEquiv (b : ℕ) : (Fin b → ZMod 2) ≃ Fin (2^b) :=
  Fintype.equivOfCardEq (by simp [ZMod.card])
def readIdentifierBits {V : Type*} {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m)) :
    (V → Fin m × Fin m → ZMod 2) →+ ((V × Fin (2*m)) → Fin b → ZMod 2) where
  toFun x va t := x va.1 (pack (va.2,t))
  map_zero' := rfl
  map_add' _ _ := rfl
theorem readIdentifierBits_surjective {V : Type*} {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m)) :
    Function.Surjective (readIdentifierBits (V := V) pack) := by
  intro y
  refine ⟨fun v => Function.extend pack (fun pair => y (v,pair.1) pair.2) (fun _ => 0),?_⟩
  funext va t
  change Function.extend pack (fun pair => y (va.1,pair.1) pair.2) (fun _ => 0) (pack (va.2,t)) = _
  exact pack.injective.extend_apply _ _ _
def wordsIdentifierEquiv {X : Type*} (b : ℕ) :
    (X → Fin b → ZMod 2) ≃ (X → Fin (2^b)) :=
  Equiv.piCongrRight (fun _ => wordIdentifierEquiv b)
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m b : ℕ} (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
def extractedIdentifiers (M : G.edgeSet → EdgeMatrix (2*m)) :
    (V × Fin (2*m)) → Fin (2^b) :=
  wordsIdentifierEquiv b (readIdentifierBits pack (extractedBlockStrings G m M))
theorem extractedIdentifiers_jointly_uniform (hdegree : ∀ v, 0 < G.degree v) :
    (FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin (2*m) × Fin (2*m)))).map
      (extractedIdentifiers G pack) = FiniteProb.uniform ((V × Fin (2*m)) → Fin (2^b)) := by
  let μ := FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin (2*m) × Fin (2*m)))
  calc
    μ.map (extractedIdentifiers G pack) =
        ((μ.map (extractedBlockStrings G m)).map (readIdentifierBits pack)).map
          (wordsIdentifierEquiv b) := by rw [FiniteProb.map_comp,FiniteProb.map_comp]; rfl
    _ = _ := by
      rw [extractedBlockStrings_jointly_uniform G m hdegree,
        FiniteProb.uniform_map_surjective_addHom _ (readIdentifierBits_surjective pack),
        FiniteProb.uniform_map_equiv]
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
theorem inBall_equiv {V : Type*} (G H : SimpleGraph V) (φ : V ≃ V)
    (h : ∀ v w, H.Adj (φ v) (φ w) ↔ G.Adj v w) (t : ℕ) (v w : V) :
    InBall H t (φ v) (φ w) ↔ InBall G t v w := by
  induction t generalizing v w with
  | zero => exact φ.injective.eq_iff
  | succ t ih =>
    constructor
    · rintro (hw | ⟨z,hvz,hzw⟩)
      · exact Or.inl (φ.injective hw)
      · have hz : H.Adj (φ v) (φ (φ.symm z)) := by simpa using hvz
        have hb : InBall H t (φ (φ.symm z)) (φ w) := by simpa using hzw
        exact Or.inr ⟨φ.symm z,(h v _).mp hz,(ih _ _).mp hb⟩
    · rintro (hw | ⟨z,hvz,hzw⟩)
      · exact Or.inl (congrArg φ hw)
      · exact Or.inr ⟨φ z,(h v z).mpr hvz,(ih z w).mpr hzw⟩
theorem repair_equiv {V : Type*} (G H : SimpleGraph V) (φ : V ≃ V)
    (S S' : Set V) (hG : ∀ v w, H.Adj (φ v) (φ w) ↔ G.Adj v w)
    (hS : ∀ v, φ v ∈ S' ↔ v ∈ S) (v : V) :
    φ v ∈ repair H S' ↔ v ∈ repair G S := by
  constructor
  · rintro ⟨hv,hn⟩
    exact ⟨(hS v).mp hv,fun w hw hsw => hn (φ w) ((hG v w).mpr hw) ((hS w).mpr hsw)⟩
  · rintro ⟨hv,hn⟩
    refine ⟨(hS v).mpr hv,fun w hw hsw => ?_⟩
    have ha : H.Adj (φ v) (φ (φ.symm w)) := by simpa using hw
    have hs : φ (φ.symm w) ∈ S' := by simpa using hsw
    exact hn (φ.symm w) ((hG v _).mp ha) ((hS _).mp hs)
def chooseLabel {k : ℕ} (P : Fin k → Prop) : Option (Fin k) :=
  if h : ∃ a, P a then some h.choose else none
theorem chooseLabel_congr {k : ℕ} {P Q : Fin k → Prop}
    (h : ∀ a, P a ↔ Q a) : chooseLabel P = chooseLabel Q := by
  have he : P = Q := funext (fun a => propext (h a))
  rw [he]
theorem chooseLabel_mem {k : ℕ} {P : Fin k → Prop} {a : Fin k}
    (h : chooseLabel P = some a) : P a := by
  unfold chooseLabel at h
  split_ifs at h with hp
  · exact (Option.some.inj h) ▸ hp.choose_spec
theorem chooseLabel_nonempty {k : ℕ} (P : Fin k → Prop) :
    chooseLabel P ≠ none ↔ ∃ a, P a := by
  unfold chooseLabel
  split_ifs <;> simp_all
variable {V E : Type*} [Fintype V] [Fintype E] {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
def snapshotIdentifiers (x : NamedLocalView V E (2*m) Unit) :
    (V × Fin (2*m)) → Fin (2^b) := fun va =>
  wordIdentifierEquiv b (fun t => snapshotBlockStrings m x va.1 (pack (va.2,t)))
omit [Fintype V] in
theorem snapshotIdentifiers_rename {x y : NamedLocalView V E (2*m) Unit}
    (φ : V ≃ V) (ψ : E ≃ E) (flip : E → Bool)
    (h : ∀ e, y.edges (ψ e) = (x.edges e).map (renameEdgeDatum φ (flip e)))
    (va : V × Fin (2*m)) :
    snapshotIdentifiers pack y (cliqueVertexRename (2*m) φ va) = snapshotIdentifiers pack x va := by
  change wordIdentifierEquiv b (fun t => snapshotBlockStrings m y (φ va.1) (pack (va.2,t))) = _
  rw [snapshotBlockStrings_rename m φ ψ flip h]
  rfl
def snapshotUnique (T : ℕ) (x : NamedLocalView V E (2*m) Unit) (v : V) : Prop :=
  Set.InjOn (snapshotIdentifiers pack x) {z | InBall (snapshotSkeleton x) (T+1) v z.1}
omit [Fintype V] in
theorem snapshotUnique_rename (T : ℕ) {x y : NamedLocalView V E (2*m) Unit}
    (φ : V ≃ V) (ψ : E ≃ E) (flip : E → Bool)
    (h : ∀ e, y.edges (ψ e) = (x.edges e).map (renameEdgeDatum φ (flip e))) (v : V) :
    snapshotUnique pack T y (φ v) ↔ snapshotUnique pack T x v := by
  let Φ := cliqueVertexRename (2*m) φ
  have hid := snapshotIdentifiers_rename pack φ ψ flip h
  have hb (z : V × Fin (2*m)) :
      InBall (snapshotSkeleton y) (T+1) (φ v) (Φ z).1 ↔
        InBall (snapshotSkeleton x) (T+1) v z.1 :=
    inBall_equiv _ _ φ (snapshotSkeleton_rename φ ψ flip h) (T+1) v z.1
  constructor
  · intro hu z hz w hw he
    have hids : snapshotIdentifiers pack y (Φ z) = snapshotIdentifiers pack y (Φ w) := by
      rw [hid z,hid w]; exact he
    exact Φ.injective (hu ((hb z).mpr hz) ((hb w).mpr hw) hids)
  · intro hu z hz w hw he
    have hzb := (hb (Φ.symm z)).mp (by simpa [Φ] using hz)
    have hwb := (hb (Φ.symm w)).mp (by simpa [Φ] using hw)
    have hids : snapshotIdentifiers pack x (Φ.symm z) = snapshotIdentifiers pack x (Φ.symm w) := by
      rw [← hid (Φ.symm z),← hid (Φ.symm w)]
      simpa [Φ] using he
    exact Φ.symm.injective (hu hzb hwb hids)
variable {Tape State : Type*} (A : UniformLocalProtocol (2^b) Tape State)
    (W : Fin (2^b) → Tape) (T : ℕ)
def snapshotCandidates (x : NamedLocalView V E (2*m) Unit) : Set (V × Fin (2*m)) :=
  {z | snapshotUnique pack T x z.1 ∧
    z ∈ A.candidates (snapshotBlowup x) (snapshotIdentifiers pack x) W T}
theorem snapshotCandidates_rename {x y : NamedLocalView V E (2*m) Unit}
    (φ : V ≃ V) (ψ : E ≃ E) (flip : E → Bool)
    (h : ∀ e, y.edges (ψ e) = (x.edges e).map (renameEdgeDatum φ (flip e)))
    (z : V × Fin (2*m)) :
    cliqueVertexRename (2*m) φ z ∈ snapshotCandidates pack A W T y ↔
      z ∈ snapshotCandidates pack A W T x := by
  apply and_congr (snapshotUnique_rename pack T φ ψ flip h z.1)
  apply Iff.symm
  apply A.candidates_transport _ _ (cliqueVertexRename (2*m) φ)
  · intro u _; exact (snapshotIdentifiers_rename pack φ ψ flip h u).symm
  · intro u _ w; exact (snapshotBlowup_rename φ ψ flip h u w).symm
def snapshotRepairedLabel (x : NamedLocalView V E (2*m) Unit) : Option (Fin (2*m)) :=
  chooseLabel (fun a => (x.root,a) ∈ repair (snapshotBlowup x) (snapshotCandidates pack A W T x))
theorem snapshotRepairedLabel_rename {x y : NamedLocalView V E (2*m) Unit}
    (h : LocalViewRenaming x y) :
    snapshotRepairedLabel pack A W T x = snapshotRepairedLabel pack A W T y := by
  obtain ⟨φ,ψ,flip,hr,_,he⟩ := h
  apply chooseLabel_congr
  intro a
  have hrep := repair_equiv (snapshotBlowup x) (snapshotBlowup y)
    (cliqueVertexRename (2*m) φ) _ _ (snapshotBlowup_rename φ ψ flip he)
    (snapshotCandidates_rename pack A W T φ ψ flip he) (x.root,a)
  simpa only [hr,cliqueVertexRename,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map] using hrep.symm
def localAnonymousRule : AnonymousRule V E (2*m) Unit :=
  Quot.lift (snapshotRepairedLabel pack A W T) (fun _ _ h =>
    snapshotRepairedLabel_rename pack A W T h)
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem inBall_trans {V : Type*} (G : SimpleGraph V) {s t : ℕ} {v w u : V}
    (hvw : InBall G s v w) (hwu : InBall G t w u) : InBall G (s+t) v u := by
  induction t generalizing s w with
  | zero => simpa using hwu ▸ hvw
  | succ t ih =>
    rcases hwu with hwu | ⟨z,hwz,hzu⟩
    · subst u; exact inBall_mono G (by omega) hvw
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (inBall_append G s hvw hwz) hzu
theorem inBall_map_le {V : Type*} {G H : SimpleGraph V} (h : G ≤ H)
    (t : ℕ) (v u : V) (hb : InBall G t v u) : InBall H t v u := by
  induction t generalizing v u with
  | zero => exact hb
  | succ t ih =>
    rcases hb with he | ⟨w,hvw,hwu⟩
    · exact Or.inl he
    · exact Or.inr ⟨w,h hvw,ih w u hwu⟩
theorem inBall_local_rows {V : Type*} (G H : SimpleGraph V) (t : ℕ) (v u : V)
    (hrows : ∀ w, InBall G t v w → ∀ z, G.Adj w z ↔ H.Adj w z)
    (hb : InBall G t v u) : InBall H t v u := by
  induction t generalizing v u with
  | zero => exact hb
  | succ t ih =>
    rcases hb with he | ⟨w,hvw,hwu⟩
    · exact Or.inl he
    · exact Or.inr ⟨w,(hrows v (inBall_self G (t+1) v) w).mp hvw,
        ih w u (fun z hz => hrows z (Or.inr ⟨w,hvw,hz⟩)) hwu⟩
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
def edgeSnapshot (M : G.edgeSet → EdgeMatrix k) (S : Finset G.edgeSet) (v : V) :
    NamedLocalView V G.edgeSet k Unit where
  root := v
  coin := ()
  edges e := if e ∈ S then some (edgeLeft G e,edgeRight G e,M e) else none
def fullEdgeSnapshot (M : G.edgeSet → EdgeMatrix k) (v : V) :
    NamedLocalView V G.edgeSet k Unit := edgeSnapshot G M Finset.univ v
omit [Fintype V] [DecidableRel G.Adj] in
theorem snapshotSkeleton_le (M : G.edgeSet → EdgeMatrix k) (S : Finset G.edgeSet) (v : V) :
    snapshotSkeleton (edgeSnapshot G M S v) ≤ G := by
  rintro a b ⟨_,e,z,he,hz⟩
  have hes : e ∈ S := by
    by_contra hn
    simp [edgeSnapshot,hn] at he
  have hez : (edgeLeft G e,edgeRight G e,M e) = z := by
    simpa [edgeSnapshot,hes] using he
  subst z
  rcases hz with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [← ha,← hb]; exact endpoint_adj G e
  · rw [← ha,← hb]; exact (endpoint_adj G e).symm
theorem fullSnapshotSkeleton (M : G.edgeSet → EdgeMatrix k) (v : V) :
    snapshotSkeleton (fullEdgeSnapshot G M v) = G := by
  apply le_antisymm (snapshotSkeleton_le G M Finset.univ v)
  intro a b hab
  let e : G.edgeSet := ⟨s(a,b),hab⟩
  have hp : s(edgeLeft G e,edgeRight G e) = s(a,b) := edge_endpoints G e
  refine ⟨hab.ne,e,(edgeLeft G e,edgeRight G e,M e),?_,?_⟩
  · simp [fullEdgeSnapshot,edgeSnapshot]
  · rcases Sym2.eq_iff.mp hp with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2,h.1⟩
theorem fullSnapshotBlowup (M : G.edgeSet → EdgeMatrix k) (v : V) :
    snapshotBlowup (fullEdgeSnapshot G M v) = cliqueBlowup G M := by
  ext x y
  constructor
  · rintro (h | ⟨_,e,z,he,hz⟩)
    · exact Or.inl h
    · have hez : (edgeLeft G e,edgeRight G e,M e) = z := by
        simpa [fullEdgeSnapshot,edgeSnapshot] using he
      subst z
      exact Or.inr ⟨e,hz⟩
  · rintro (h | ⟨e,hz⟩)
    · exact Or.inl h
    · have ha := crossCliqueAdj_skeleton G M (show crossCliqueAdj G M x y from ⟨e,hz⟩)
      exact Or.inr ⟨ha.ne,e,(edgeLeft G e,edgeRight G e,M e),
        by simp [fullEdgeSnapshot,edgeSnapshot],hz⟩
theorem snapshotSkeleton_row (M : G.edgeSet → EdgeMatrix k) (S : Finset G.edgeSet)
    (root v : V) (hsee : ∀ e, edgeIncident (edgeLeft G) (edgeRight G) v e → e ∈ S) (w : V) :
    (snapshotSkeleton (edgeSnapshot G M S root)).Adj v w ↔ G.Adj v w := by
  constructor
  · exact fun h => snapshotSkeleton_le G M S root h
  · intro hvw
    have ha : (snapshotSkeleton (fullEdgeSnapshot G M root)).Adj v w := by
      rw [fullSnapshotSkeleton G M root]; exact hvw
    obtain ⟨hne,e,z,he,hz⟩ := ha
    have hez : (edgeLeft G e,edgeRight G e,M e) = z := by
      simpa [fullEdgeSnapshot,edgeSnapshot] using he
    subst z
    have hi : edgeIncident (edgeLeft G) (edgeRight G) v e :=
      hz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    exact ⟨hne,e,(edgeLeft G e,edgeRight G e,M e),by simp [edgeSnapshot,hsee e hi],hz⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem snapshotBlowup_row (M : G.edgeSet → EdgeMatrix k) (S : Finset G.edgeSet)
    (root : V) (v : V × Fin k)
    (hsee : ∀ e, edgeIncident (edgeLeft G) (edgeRight G) v.1 e → e ∈ S)
    (w : V × Fin k) :
    (snapshotBlowup (edgeSnapshot G M S root)).Adj v w ↔ (cliqueBlowup G M).Adj v w := by
  constructor
  · rintro (h | ⟨_,e,z,he,hz⟩)
    · exact Or.inl h
    · have hes : e ∈ S := by by_contra hn; simp [edgeSnapshot,hn] at he
      have hez : (edgeLeft G e,edgeRight G e,M e) = z := by simpa [edgeSnapshot,hes] using he
      subst z
      exact Or.inr ⟨e,hz⟩
  · rintro (h | ⟨e,hz⟩)
    · exact Or.inl h
    · have hi : edgeIncident (edgeLeft G) (edgeRight G) v.1 e :=
        hz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have ha := crossCliqueAdj_skeleton G M (show crossCliqueAdj G M v w from ⟨e,hz⟩)
      exact Or.inr ⟨ha.ne,e,(edgeLeft G e,edgeRight G e,M e),
        by simp [edgeSnapshot,hsee e hi],hz⟩
omit [DecidableEq V] in
theorem ball_incident_seen {r : ℕ} {root v : V} (hb : InBall G r root v)
    (e : G.edgeSet) (hi : edgeIncident (edgeLeft G) (edgeRight G) v e) :
    e ∈ seen G (r+1) root :=
  (seen_ball G r root e).mpr ⟨v,(incident_iff_mem G v e).mp hi,hb⟩
theorem snapshotBlockStrings_agrees {m : ℕ} (M : G.edgeSet → EdgeMatrix (2*m))
    (S : Finset G.edgeSet) (root v : V)
    (hsee : ∀ e, edgeIncident (edgeLeft G) (edgeRight G) v e → e ∈ S) :
    snapshotBlockStrings m (edgeSnapshot G M S root) v =
      snapshotBlockStrings m (fullEdgeSnapshot G M root) v := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ S
  · simp [edgeSnapshot,fullEdgeSnapshot,he]
  · have hl : edgeLeft G e ≠ v := fun h => he (hsee e (Or.inl h))
    have hr : edgeRight G e ≠ v := fun h => he (hsee e (Or.inr h))
    funext p
    simp [edgeSnapshot,fullEdgeSnapshot,he,datumBlockString,hl,hr]
theorem fullSnapshotBlockStrings {m : ℕ} (M : G.edgeSet → EdgeMatrix (2*m)) (root v : V) :
    snapshotBlockStrings m (fullEdgeSnapshot G M root) v = extractedBlockStrings G m M v := by
  funext p
  simp only [snapshotBlockStrings,fullEdgeSnapshot,edgeSnapshot,Finset.mem_univ,if_true,
    Option.elim_some,Finset.sum_apply,extractedBlockStrings,vertexBlockSum,AddMonoidHom.comp_apply,
    endpointSum,blockRestriction,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Fintype.sum_prod_type,
    Fintype.sum_bool,outgoingEndpoint,if_true,Bool.false_eq_true,if_false,matrixBitGroupEquiv,
    datumBlockString,Pi.zero_apply]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Finset.sum_apply,Pi.zero_apply,Pi.add_apply]
  by_cases hl : edgeLeft G e = v <;> by_cases hr : edgeRight G e = v <;>
    simp [hl,hr,matrixBitGroupEquiv,add_comm]
theorem fullSnapshotIdentifiers {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
    (M : G.edgeSet → EdgeMatrix (2*m)) (root : V) :
    snapshotIdentifiers pack (fullEdgeSnapshot G M root) = extractedIdentifiers G pack M := by
  funext va
  unfold snapshotIdentifiers
  rw [fullSnapshotBlockStrings G M root va.1]
  rfl
theorem snapshotIdentifiers_agrees {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
    (M : G.edgeSet → EdgeMatrix (2*m)) (S : Finset G.edgeSet) (root : V)
    (va : V × Fin (2*m))
    (hsee : ∀ e, edgeIncident (edgeLeft G) (edgeRight G) va.1 e → e ∈ S) :
    snapshotIdentifiers pack (edgeSnapshot G M S root) va =
      snapshotIdentifiers pack (fullEdgeSnapshot G M root) va := by
  unfold snapshotIdentifiers
  rw [snapshotBlockStrings_agrees G M S root va.1 hsee]
theorem snapshot_ball_agrees (M : G.edgeSet → EdgeMatrix k) (R c s : ℕ) (root v u : V)
    (hc : InBall G c root v) (hcs : c+s ≤ R) :
    InBall (snapshotSkeleton (edgeSnapshot G M (seen G (R+1) root) root)) s v u ↔
      InBall G s v u := by
  constructor
  · exact inBall_map_le (snapshotSkeleton_le G M (seen G (R+1) root) root) s v u
  · apply inBall_local_rows G _ s v u
    intro w hw z
    exact (snapshotSkeleton_row G M (seen G (R+1) root) root w
      (fun e he => ball_incident_seen G (inBall_mono G hcs (inBall_trans G hc hw)) e he) z).symm
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
theorem repair_local_graph {X : Type*} (G H : SimpleGraph X) (S S' : Set X) (v : X)
    (hrow : ∀ w, G.Adj v w ↔ H.Adj v w) (hv : v ∈ S ↔ v ∈ S')
    (hn : ∀ w, G.Adj v w → (w ∈ S ↔ w ∈ S')) :
    v ∈ repair G S ↔ v ∈ repair H S' := by
  constructor
  · rintro ⟨hs,hns⟩
    refine ⟨hv.mp hs,fun w hw hsw => ?_⟩
    have hg := (hrow w).mpr hw
    exact hns w hg ((hn w hg).mpr hsw)
  · rintro ⟨hs,hns⟩
    exact ⟨hv.mpr hs,fun w hw hsw => hns w ((hrow w).mp hw) ((hn w hw).mp hsw)⟩
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m b : ℕ} (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
    {Tape State : Type*} (A : UniformLocalProtocol (2^b) Tape State)
    (W : Fin (2^b) → Tape) (T : ℕ)
theorem snapshotUnique_agrees (M : G.edgeSet → EdgeMatrix (2*m)) (R c : ℕ) (root v : V)
    (hc : InBall G c root v) (hR : c+(T+1) ≤ R) :
    snapshotUnique pack T (edgeSnapshot G M (seen G (R+1) root) root) v ↔
      snapshotUnique pack T (fullEdgeSnapshot G M root) v := by
  let x := edgeSnapshot G M (seen G (R+1) root) root
  let y := fullEdgeSnapshot G M root
  have hb (z : V × Fin (2*m)) :
      InBall (snapshotSkeleton x) (T+1) v z.1 ↔ InBall (snapshotSkeleton y) (T+1) v z.1 := by
    dsimp [x,y]
    rw [fullSnapshotSkeleton G M root]
    exact snapshot_ball_agrees G M R c (T+1) root v z.1 hc hR
  have hi (z : V × Fin (2*m)) (hz : InBall (snapshotSkeleton y) (T+1) v z.1) :
      snapshotIdentifiers pack x z = snapshotIdentifiers pack y z := by
    rw [fullSnapshotSkeleton G M root] at hz
    exact snapshotIdentifiers_agrees G pack M _ root z (fun e he =>
      ball_incident_seen G (inBall_mono G hR (inBall_trans G hc hz)) e he)
  constructor
  · intro hu z hz w hw he
    apply hu ((hb z).mpr hz) ((hb w).mpr hw)
    rw [hi z hz,hi w hw]
    exact he
  · intro hu z hz w hw he
    apply hu ((hb z).mp hz) ((hb w).mp hw)
    rw [← hi z ((hb z).mp hz),← hi w ((hb w).mp hw)]
    exact he
theorem snapshotCandidates_agrees (M : G.edgeSet → EdgeMatrix (2*m)) (R c : ℕ)
    (root : V) (z : V × Fin (2*m)) (hc : InBall G c root z.1) (hR : c+(T+1) ≤ R) :
    z ∈ snapshotCandidates pack A W T (edgeSnapshot G M (seen G (R+1) root) root) ↔
      z ∈ snapshotCandidates pack A W T (fullEdgeSnapshot G M root) := by
  apply and_congr (snapshotUnique_agrees G pack T M R c root z.1 hc hR)
  let H := cliqueBlowup G M
  let x := edgeSnapshot G M (seen G (R+1) root) root
  let y := fullEdgeSnapshot G M root
  have hi (u : V × Fin (2*m)) (hu : InBall H (T+1) z u) :
      snapshotIdentifiers pack y u = snapshotIdentifiers pack x u := by
    exact (snapshotIdentifiers_agrees G pack M _ root u (fun e he =>
      ball_incident_seen G (inBall_mono G hR (inBall_trans G hc
        (blowup_ball_skeleton G M (T+1) z u hu))) e he)).symm
  have hr (u : V × Fin (2*m)) (hu : InBall H T z u) (w : V × Fin (2*m)) :
      H.Adj u w ↔ (snapshotBlowup x).Adj u w := by
    apply Iff.symm
    apply snapshotBlowup_row G M _ root u
    intro e he
    exact ball_incident_seen G (inBall_mono G (by omega) (inBall_trans G hc
      (blowup_ball_skeleton G M T z u hu))) e he
  have h := A.candidates_transport H (snapshotBlowup x) (Equiv.refl _)
    (snapshotIdentifiers pack y) (snapshotIdentifiers pack x) W T z hi hr
  dsimp only [H] at h
  rw [← fullSnapshotBlowup G M root] at h
  exact h.symm
theorem snapshotRepair_agrees (M : G.edgeSet → EdgeMatrix (2*m)) (root : V) (a : Fin (2*m)) :
    (root,a) ∈ repair (snapshotBlowup (edgeSnapshot G M (seen G (T+3) root) root))
      (snapshotCandidates pack A W T (edgeSnapshot G M (seen G (T+3) root) root)) ↔
    (root,a) ∈ repair (cliqueBlowup G M)
      (snapshotCandidates pack A W T (fullEdgeSnapshot G M root)) := by
  apply repair_local_graph
  · intro w
    exact snapshotBlowup_row G M _ root (root,a)
      (fun e he => ball_incident_seen G (inBall_self G (T+2) root) e he) w
  · exact snapshotCandidates_agrees G pack A W T M (T+2) 0 root (root,a) rfl (by omega)
  · intro w hw
    have ha : (cliqueBlowup G M).Adj (root,a) w :=
      (snapshotBlowup_row G M _ root (root,a)
        (fun e he => ball_incident_seen G (inBall_self G (T+2) root) e he) w).mp hw
    have hb : InBall G 1 root w.1 := by
      rcases blowup_adj_skeleton G M ha with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨w.1,h,rfl⟩
    exact snapshotCandidates_agrees G pack A W T M (T+2) 1 root w hb (by omega)
theorem snapshotCandidates_root_irrelevant (M : G.edgeSet → EdgeMatrix (2*m)) (v w : V) :
    snapshotCandidates pack A W T (fullEdgeSnapshot G M v) =
      snapshotCandidates pack A W T (fullEdgeSnapshot G M w) := rfl
theorem localAnonymousRule_representation
    (ω : ∀ i, matrixPrivateType G (2*m) (fun _ => Unit) i) (root : V) :
    runAnonymous G (localAnonymousRule pack A W T) (T+3) root ω =
      repairedLabel G (fun e => ω (Sum.inl e))
        (snapshotCandidates pack A W T (fullEdgeSnapshot G (fun e => ω (Sum.inl e)) root)) root := by
  change snapshotRepairedLabel pack A W T (namedLocalView G (T+3) root ω) = _
  have hv : namedLocalView G (T+3) root ω =
      edgeSnapshot G (fun e => ω (Sum.inl e)) (seen G (T+3) root) root := by
    have hc : ω (Sum.inr root) = () := @Subsingleton.elim Unit _ _ _
    simp only [namedLocalView,edgeSnapshot,hc]
  rw [hv]
  apply chooseLabel_congr
  exact snapshotRepair_agrees G pack A W T _ root
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {Q : Type} [Fintype Q]
def orientationFlip {K L : Set V} (a : G.induce K ≃g G.induce L) (i : G.edgeSet) : Bool :=
  decide (regionPermutation G a (edgeLeft G i) ≠ edgeLeft G (edgePermutation G a i))
def anonymousInputRelabeling {K L : Set V} (a : G.induce K ≃g G.induce L)
    (R : FiniteProb Q) : InputRelabeling (matrixPrivateProbability G k (fun _ => R)) where
  coordinate := Equiv.sumCongr (edgePermutation G a) (regionPermutation G a)
  value i := match i with
    | Sum.inl i => matrixFlip k (orientationFlip G a i)
    | Sum.inr _ => Equiv.refl Q
  weight i x := by
    cases i with
    | inl i => rfl
    | inr v => rfl
theorem anonymousInput_raw {K L : Set V} (a : G.induce K ≃g G.induce L)
    (R : FiniteProb Q) (ω : ∀ i, matrixPrivateType G k (fun _ => Q) i) (i : G.edgeSet) :
    (anonymousInputRelabeling (k := k) G a R).input ω (Sum.inl (edgePermutation G a i)) =
      matrixFlip k (orientationFlip G a i) (ω (Sum.inl i)) := by
  exact Equiv.piCongr_apply_apply _ _ ω (Sum.inl i)
theorem anonymousInput_coin {K L : Set V} (a : G.induce K ≃g G.induce L)
    (R : FiniteProb Q) (ω : ∀ i, matrixPrivateType G k (fun _ => Q) i) (v : V) :
    (anonymousInputRelabeling (k := k) G a R).input ω (Sum.inr (regionPermutation G a v)) =
      ω (Sum.inr v) := by
  exact Equiv.piCongr_apply_apply _ _ ω (Sum.inr v)
omit [DecidableRel G.Adj] in
theorem orientation_datum {K L : Set V} (a : G.induce K ≃g G.induce L)
    {i : G.edgeSet} (hi : i ∈ internalEdges G K) (M : EdgeMatrix k) :
    (edgeLeft G (edgePermutation G a i),edgeRight G (edgePermutation G a i),
      matrixFlip k (orientationFlip G a i) M) =
    renameEdgeDatum (regionPermutation G a) (orientationFlip G a i)
      (edgeLeft G i,edgeRight G i,M) := by
  have hp := edgePermutation_val G a hi
  rw [← edge_endpoints G i, Sym2.map_pair_eq,
    ← edge_endpoints G (edgePermutation G a i)] at hp
  have hpair := Sym2.eq_iff.mp hp.symm
  rcases hpair with hpair | hpair
  · have hflip : orientationFlip G a i = false := by simp [orientationFlip, hpair.1]
    simp only [hflip, matrixFlip, Bool.false_eq_true, if_false, renameEdgeDatum,
      hpair.1, hpair.2]
    rfl
  · have hn : regionPermutation G a (edgeLeft G i) ≠ edgeLeft G (edgePermutation G a i) := by
      rw [hpair.1]
      exact (endpoint_adj G (edgePermutation G a i)).ne.symm
    have hflip : orientationFlip G a i = true := by simp [orientationFlip, hn]
    simp only [hflip, matrixFlip, if_true, renameEdgeDatum, hpair.1, hpair.2]
    rfl
theorem anonymous_view_renaming {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) (R : FiniteProb Q)
    (ω : ∀ i, matrixPrivateType G k (fun _ => Q) i) :
    LocalViewRenaming (namedLocalView G r (orientedRoot G e b) ω)
      (namedLocalView G r (orientedRoot G f c) ((anonymousInputRelabeling (k := k) G a.iso R).input ω)) := by
  refine ⟨regionPermutation G a.iso,edgePermutation G a.iso,orientationFlip G a.iso,
    (regionPermutation_root G a).symm,?_,?_⟩
  · change (anonymousInputRelabeling (k := k) G a.iso R).input ω (Sum.inr (orientedRoot G f c)) = _
    rw [← regionPermutation_root G a]
    exact anonymousInput_coin G a.iso R ω _
  · intro i
    have hs := edgePermutation_seen G a (Nat.le_refl r) i
    by_cases hi : i ∈ seen G r (orientedRoot G e b)
    · have ht := hs.mpr hi
      simp only [namedLocalView, ht, hi, if_true, Option.map_some]
      rw [anonymousInput_raw G a.iso R ω i]
      exact congrArg some (orientation_datum G a.iso (seen_internal G (Nat.le_refl r) hi) _)
    · have ht : edgePermutation G a.iso i ∉ seen G r (orientedRoot G f c) := fun h => hi (hs.mp h)
      simp only [namedLocalView, ht, hi, if_false, Option.map_none]
      try rfl
theorem runAnonymous_transport {e f : G.edgeSet} {b c : Bool} {r : ℕ}
    (a : OrientedRegionIso G e f b c r) (R : FiniteProb Q)
    (A : AnonymousRule V G.edgeSet k Q) (ω : ∀ i, matrixPrivateType G k (fun _ => Q) i) :
    runAnonymous G A r (orientedRoot G f c) ((anonymousInputRelabeling (k := k) G a.iso R).input ω) =
      runAnonymous G A r (orientedRoot G e b) ω := by
  exact congrArg A (Quot.sound (anonymous_view_renaming G a R ω)).symm
theorem anonymous_coordinate_seen {e f : G.edgeSet} {b c : Bool} {r t : ℕ}
    (a : OrientedRegionIso G e f b c r) (R : FiniteProb Q) (ht : t ≤ r)
    (i : G.edgeSet ⊕ V) :
    (anonymousInputRelabeling (k := k) G a.iso R).coordinate i ∈
      rawView (V := V) (seen G t (orientedRoot G f c)) ↔
      i ∈ rawView (V := V) (seen G t (orientedRoot G e b)) := by
  cases i with
  | inl i => simpa [anonymousInputRelabeling, rawView] using edgePermutation_seen G a ht i
  | inr v => simp [anonymousInputRelabeling, rawView]
theorem anonymous_coordinate_shared {e f : G.edgeSet} {b c : Bool} {r t : ℕ}
    (a : OrientedRegionIso G e f b c r) (R : FiniteProb Q) (ht : t ≤ r)
    (i : G.edgeSet ⊕ V) :
    (anonymousInputRelabeling (k := k) G a.iso R).coordinate i ∈
      rawView (V := V) (sharedEdges G t f) ↔
      i ∈ rawView (V := V) (sharedEdges G t e) := by
  cases i with
  | inl i => simpa [anonymousInputRelabeling, rawView] using edgePermutation_shared G a ht i
  | inr v => simp [anonymousInputRelabeling, rawView]
theorem anonymous_homogeneous {D r : ℕ}
    (hreg : ∀ v, G.degree v = D)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e r)).IsTree)
    (R : FiniteProb Q) (A : AnonymousRule V G.edgeSet k Q) :
    ViewHomogeneous (FiniteProb.pi (matrixPrivateProbability G k (fun _ => R)))
      (runAnonymous G A r)
      (fun j v => observeInputs (rawView (V := V) (seen G (r-j) v)))
      (fun j e => observeInputs (rawView (V := V) (sharedEdges G (r-j) e)))
      (edgeLeft G) (edgeRight G) := by
  let iso := fun (s t : G.edgeSet × Bool) => regularRegionIso G hreg r ht s.1 t.1 s.2 t.2
  apply viewHomogeneous_of_input_relabelings _ _ _ _ _ _
    (fun s t => anonymousInputRelabeling (k := k) G (iso s t).iso R)
  · intro s t ω
    exact runAnonymous_transport G (iso s t) R A ω
  · intro s t ω
    exact runAnonymous_transport G ((iso s t).flip G) R A ω
  · intro s t j i
    exact anonymous_coordinate_seen (k := k) G (iso s t) R (Nat.sub_le r j) i
  · intro s t j i
    exact anonymous_coordinate_seen (k := k) G ((iso s t).flip G) R (Nat.sub_le r j) i
  · intro s t j i
    exact anonymous_coordinate_shared (k := k) G (iso s t) R (Nat.sub_le r j) i
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
theorem anonymous_graph_occupancy {d n k : ℕ}
    (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (n+1))).IsTree)
    {Q : Type} [Fintype Q] (R : FiniteProb Q)
    (A : AnonymousRule V G.edgeSet k Q) (e₀ : G.edgeSet)
    (hzero : (FiniteProb.pi (matrixPrivateProbability G k (fun _ => R))).prob (fun ω =>
      selectedConflict (fun M a b => M (a,b)=true)
        (ω (Sum.inl e₀),runAnonymous G A (n+1) (edgeLeft G e₀) ω,
          runAnonymous G A (n+1) (edgeRight G e₀) ω)) = 0)
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ k)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log (k:ℝ))
    (hupper : Real.log (k:ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (FiniteProb.pi (matrixPrivateProbability G k (fun _ => R))).prob
      (fun ω => runAnonymous G A (n+1) (edgeLeft G e₀) ω ≠ none) ≤
        occupancyCap (n+1) ((d+1:ℕ):ℝ) :=
  graph_occupancy G hreg ht (fun _ => R) (runAnonymous G A (n+1))
    (runAnonymous_local G A (n+1)) (anonymous_homogeneous G hreg ht R A)
    e₀ hzero hD hk hlower hupper
end TreeGeometry
end
end MISLocal
end
section
open scoped BigOperators
open MeasureTheory
namespace MISLocal
noncomputable section
theorem average_fixed_tape_bound
    {Ω W : Type*} [Fintype Ω] [MeasurableSpace W]
    (μ : FiniteProb Ω) (ν : Measure W) [IsProbabilityMeasure ν]
    (B : Ω → Set W) (hB : ∀ g, MeasurableSet (B g)) (β : ℝ)
    (hfixed : ∀ w, μ.prob (fun g => w ∈ B g) ≤ β) :
    μ.expect (fun g => ν.real (B g)) ≤ β := by
  classical
  have hI (g : Ω) : Integrable (fun w => bit (w ∈ B g)) ν := by
    refine ((integrable_const (1 : ℝ) : Integrable (fun _ : W => (1 : ℝ)) ν).indicator (hB g)).congr ?_
    exact Filter.Eventually.of_forall (fun w => by simp [bit, Set.indicator])
  have hval (g : Ω) : (∫ w, bit (w ∈ B g) ∂ν) = ν.real (B g) := by
    simpa [bit, Set.indicator] using
      (integral_indicator_const (μ := ν) (1 : ℝ) (hB g))
  have hi : Integrable (fun w => μ.prob (fun g => w ∈ B g)) ν := by
    exact integrable_finsetSum _ (fun g _ => (hI g).const_mul (μ.weight g))
  have heq : (∫ w, μ.prob (fun g => w ∈ B g) ∂ν) =
      μ.expect (fun g => ν.real (B g)) := by
    unfold FiniteProb.prob FiniteProb.expect
    rw [integral_finsetSum _ (fun g _ => (hI g).const_mul (μ.weight g))]
    simp only [integral_const_mul, hval]
  rw [← heq]
  calc
    _ ≤ ∫ _ : W, β ∂ν := integral_mono hi (integrable_const β) hfixed
    _ = β := by simp
end
end MISLocal
end
section
open MeasureTheory
namespace MISLocal
noncomputable section
variable {Ω W V : Type*} [Fintype Ω] [MeasurableSpace W]
theorem occupancy_transfer
    (μ : FiniteProb Ω) (ν : Measure W) [IsProbabilityMeasure ν]
    (G : Ω → SimpleGraph V) (C : Set V)
    (output candidates : Ω → W → Set V) (uniqueIDs : Ω → Prop)
    (ε δ β : ℝ) (hε : 0 ≤ ε)
    (hcollision : μ.prob (fun g => ¬uniqueIDs g) ≤ δ)
    (hcorrect : ∀ g, ν.real {w | ¬(G g).IsIndepSet (output g w)} ≤ ε)
    (hsimulation : ∀ g, uniqueIDs g → ∀ w v, v ∈ C → ∀ x,
      x = v ∨ (G g).Adj v x → (x ∈ candidates g w ↔ x ∈ output g w))
    (hmeas : ∀ g, MeasurableSet {w | Occupies C (repair (G g) (candidates g w))})
    (hfixed : ∀ w,
      μ.prob (fun g => Occupies C (repair (G g) (candidates g w))) ≤ β) :
    μ.expect (fun g => ν.real {w | Occupies C (output g w)}) ≤ β + ε + δ := by
  classical
  let B : Ω → Set W := fun g => {w | Occupies C (repair (G g) (candidates g w))}
  have hpoint (g : Ω) : ν.real {w | Occupies C (output g w)} ≤
      ν.real (B g) + ε + bit (¬uniqueIDs g) := by
    by_cases hu : uniqueIDs g
    · have hsub : {w | Occupies C (output g w)} ⊆
          B g ∪ {w | ¬(G g).IsIndepSet (output g w)} := by
        intro w hw
        by_cases hi : (G g).IsIndepSet (output g w)
        · exact Or.inl ((repair_occupancy_agrees (G g) hi
            (hsimulation g hu w)).mpr hw)
        · exact Or.inr hi
      have hbound := (measureReal_mono (μ := ν) hsub).trans
        (measureReal_union_le (B g) {w | ¬(G g).IsIndepSet (output g w)})
      have hc := hcorrect g
      simp only [bit, not_true_eq_false, hu, if_false, add_zero]
      linarith
    · have hnonneg : 0 ≤ ν.real (B g) := measureReal_nonneg
      have hupper : ν.real {w | Occupies C (output g w)} ≤ 1 := measureReal_le_one
      simp only [bit, if_pos hu]
      linarith
  have hmean := μ.expect_mono hpoint
  rw [μ.expect_add, μ.expect_add, μ.expect_const] at hmean
  have hupper : μ.expect (fun g => ν.real (B g)) ≤ β :=
    average_fixed_tape_bound μ ν B hmeas β hfixed
  change μ.expect (fun g => ν.real {w | Occupies C (output g w)}) ≤
    μ.expect (fun g => ν.real (B g)) + ε + μ.prob (fun g => ¬uniqueIDs g) at hmean
  linarith
theorem finite_obstruction
    (μ : FiniteProb Ω) (ν : Measure W) [IsProbabilityMeasure ν]
    (G : Ω → SimpleGraph V) (C : Set V)
    (output candidates : Ω → W → Set V) (uniqueIDs : Ω → Prop)
    (ε δ γ β : ℝ) (hε : ε ≤ 1)
    (hcollision : μ.prob (fun g => ¬uniqueIDs g) ≤ δ)
    (hdomination : μ.prob (fun g => ExternallyDominatable (G g) C) ≤ γ)
    (hcorrect : ∀ g,
      1 - ε ≤ ν.real {w | Maximal (G g).IsIndepSet (output g w)})
    (hsimulation : ∀ g, uniqueIDs g → ∀ w v, v ∈ C → ∀ x,
      x = v ∨ (G g).Adj v x → (x ∈ candidates g w ↔ x ∈ output g w))
    (hmeas : ∀ g, MeasurableSet {w | Occupies C (repair (G g) (candidates g w))})
    (hfixed : ∀ w,
      μ.prob (fun g => Occupies C (repair (G g) (candidates g w))) ≤ β) :
    (1 - ε) * (1 - δ - γ) ≤ β := by
  classical
  let good : Ω → Prop := fun g => uniqueIDs g ∧ ¬ExternallyDominatable (G g) C
  let B : Ω → Set W := fun g => {w | Occupies C (repair (G g) (candidates g w))}
  have hlower : 1 - δ - γ ≤ μ.prob good := by
    have hi := μ.prob_and_lower uniqueIDs
      (fun g => ¬ExternallyDominatable (G g) C)
    rw [μ.prob_not] at hi
    have hu := μ.prob_not uniqueIDs
    dsimp [good]
    linarith
  have hpoint : ∀ g, (1 - ε) * bit (good g) ≤ ν.real (B g) := by
    intro g
    by_cases hg : good g
    · have hsub : {w | Maximal (G g).IsIndepSet (output g w)} ⊆ B g := by
        intro w hw
        have hoc : Occupies C (output g w) :=
          maximal_occupies_of_not_externally_dominatable (G g) hg.2 hw
        exact (repair_occupancy_agrees (G g) hw.1
          (hsimulation g hg.1 w)).mpr hoc
      simpa [bit, hg] using (hcorrect g).trans (measureReal_mono hsub)
    · simp [bit, hg, measureReal_nonneg]
  have hmean := μ.expect_mono hpoint
  rw [μ.expect_mul] at hmean
  have hupper : μ.expect (fun g => ν.real (B g)) ≤ β :=
    average_fixed_tape_bound μ ν B hmeas β hfixed
  calc
    (1 - ε) * (1 - δ - γ) ≤ (1 - ε) * μ.prob good :=
      mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hε)
    _ ≤ μ.expect (fun g => ν.real (B g)) := hmean
    _ ≤ β := hupper
end
end MISLocal
end
section
open MeasureTheory
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace W]
    {d n k : ℕ} {Q : V → Type} [∀ v, Fintype (Q v)]
theorem averaged_graph_occupancy
    (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (n+1))).IsTree)
    (R : ∀ v, FiniteProb (Q v)) (ν : Measure W) [IsProbabilityMeasure ν]
    (U : W → V → (∀ i, matrixPrivateType G k Q i) → Option (Fin k))
    (hlocal : ∀ w v, ReadsOnly (U w v) (privateReads (seen G (n+1)) v))
    (hhom : ∀ w, ViewHomogeneous (FiniteProb.pi (matrixPrivateProbability G k R)) (U w)
      (fun j v => observeInputs (rawView (V := V) (seen G (n+1-j) v)))
      (fun j e => observeInputs (rawView (V := V) (sharedEdges G (n+1-j) e)))
      (edgeLeft G) (edgeRight G))
    (e₀ : G.edgeSet)
    (hzero : ∀ w, (FiniteProb.pi (matrixPrivateProbability G k R)).prob (fun ω =>
      selectedConflict (fun M a b => M (a,b)=true)
        (ω (Sum.inl e₀),U w (edgeLeft G e₀) ω,U w (edgeRight G e₀) ω)) = 0)
    (hmeas : ∀ ω, MeasurableSet {w | U w (edgeLeft G e₀) ω ≠ none})
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ k)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log (k:ℝ))
    (hupper : Real.log (k:ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (FiniteProb.pi (matrixPrivateProbability G k R)).expect
      (fun ω => ν.real {w | U w (edgeLeft G e₀) ω ≠ none}) ≤
        occupancyCap (n+1) ((d+1:ℕ):ℝ) := by
  exact average_fixed_tape_bound _ ν _ hmeas _ (fun w =>
    graph_occupancy G hreg ht R (U w) (hlocal w) (hhom w) e₀ (hzero w) hD hk hlower hupper)
theorem graph_finite_obstruction {X : Type*}
    (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (n+1))).IsTree)
    (R : ∀ v, FiniteProb (Q v)) (ν : Measure W) [IsProbabilityMeasure ν]
    (H : (∀ i, matrixPrivateType G k Q i) → SimpleGraph X) (C : Set X)
    (output candidates : (∀ i, matrixPrivateType G k Q i) → W → Set X)
    (uniqueIDs : (∀ i, matrixPrivateType G k Q i) → Prop)
    (U : W → V → (∀ i, matrixPrivateType G k Q i) → Option (Fin k))
    (hlocal : ∀ w v, ReadsOnly (U w v) (privateReads (seen G (n+1)) v))
    (hhom : ∀ w, ViewHomogeneous (FiniteProb.pi (matrixPrivateProbability G k R)) (U w)
      (fun j v => observeInputs (rawView (V := V) (seen G (n+1-j) v)))
      (fun j e => observeInputs (rawView (V := V) (sharedEdges G (n+1-j) e)))
      (edgeLeft G) (edgeRight G))
    (e₀ : G.edgeSet)
    (hzero : ∀ w, (FiniteProb.pi (matrixPrivateProbability G k R)).prob (fun ω =>
      selectedConflict (fun M a b => M (a,b)=true)
        (ω (Sum.inl e₀),U w (edgeLeft G e₀) ω,U w (edgeRight G e₀) ω)) = 0)
    (hrep : ∀ ω w, Occupies C (repair (H ω) (candidates ω w)) ↔ U w (edgeLeft G e₀) ω ≠ none)
    (ε δ γ : ℝ) (hε : ε ≤ 1)
    (hcollision : (FiniteProb.pi (matrixPrivateProbability G k R)).prob (fun ω => ¬uniqueIDs ω) ≤ δ)
    (hdomination : (FiniteProb.pi (matrixPrivateProbability G k R)).prob
      (fun ω => ExternallyDominatable (H ω) C) ≤ γ)
    (hcorrect : ∀ ω, 1-ε ≤ ν.real {w | Maximal (H ω).IsIndepSet (output ω w)})
    (hsimulation : ∀ ω, uniqueIDs ω → ∀ w v, v ∈ C → ∀ x,
      x = v ∨ (H ω).Adj v x → (x ∈ candidates ω w ↔ x ∈ output ω w))
    (hmeas : ∀ ω, MeasurableSet {w | Occupies C (repair (H ω) (candidates ω w))})
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ k)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log (k:ℝ))
    (hupper : Real.log (k:ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (1-ε)*(1-δ-γ) ≤ occupancyCap (n+1) ((d+1:ℕ):ℝ) := by
  apply finite_obstruction (FiniteProb.pi (matrixPrivateProbability G k R)) ν H C output
    candidates uniqueIDs ε δ γ _ hε hcollision hdomination hcorrect hsimulation hmeas
  intro w
  rw [FiniteProb.prob_congr _ (fun ω => hrep ω w)]
  exact graph_occupancy G hreg ht R (U w) (hlocal w) (hhom w) e₀ (hzero w) hD hk hlower hupper
end TreeGeometry
end
end MISLocal
end
section
open MeasureTheory
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace W]
    {d n k : ℕ} {Q : Type} [Fintype Q]
theorem averaged_anonymous_graph_occupancy
    (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (n+1))).IsTree)
    (R : FiniteProb Q) (ν : Measure W) [IsProbabilityMeasure ν]
    (A : W → AnonymousRule V G.edgeSet k Q) (e₀ : G.edgeSet)
    (hzero : ∀ w, (FiniteProb.pi (matrixPrivateProbability G k (fun _ => R))).prob (fun ω =>
      selectedConflict (fun M a b => M (a,b)=true)
        (ω (Sum.inl e₀),runAnonymous G (A w) (n+1) (edgeLeft G e₀) ω,
          runAnonymous G (A w) (n+1) (edgeRight G e₀) ω)) = 0)
    (hmeas : ∀ ω, MeasurableSet {w | runAnonymous G (A w) (n+1) (edgeLeft G e₀) ω ≠ none})
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ k)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log (k:ℝ))
    (hupper : Real.log (k:ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (FiniteProb.pi (matrixPrivateProbability G k (fun _ => R))).expect
      (fun ω => ν.real {w | runAnonymous G (A w) (n+1) (edgeLeft G e₀) ω ≠ none}) ≤
        occupancyCap (n+1) ((d+1:ℕ):ℝ) :=
  average_fixed_tape_bound _ ν _ hmeas _ (fun w =>
    anonymous_graph_occupancy G hreg ht R (A w) e₀ (hzero w) hD hk hlower hupper)
theorem anonymous_graph_finite_obstruction {X : Type*}
    (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (n+1))).IsTree)
    (R : FiniteProb Q) (ν : Measure W) [IsProbabilityMeasure ν]
    (H : (∀ i, matrixPrivateType G k (fun _ => Q) i) → SimpleGraph X) (C : Set X)
    (output candidates : (∀ i, matrixPrivateType G k (fun _ => Q) i) → W → Set X)
    (uniqueIDs : (∀ i, matrixPrivateType G k (fun _ => Q) i) → Prop)
    (A : W → AnonymousRule V G.edgeSet k Q) (e₀ : G.edgeSet)
    (hzero : ∀ w, (FiniteProb.pi (matrixPrivateProbability G k (fun _ => R))).prob (fun ω =>
      selectedConflict (fun M a b => M (a,b)=true)
        (ω (Sum.inl e₀),runAnonymous G (A w) (n+1) (edgeLeft G e₀) ω,
          runAnonymous G (A w) (n+1) (edgeRight G e₀) ω)) = 0)
    (hrep : ∀ ω w, Occupies C (repair (H ω) (candidates ω w)) ↔
      runAnonymous G (A w) (n+1) (edgeLeft G e₀) ω ≠ none)
    (ε δ γ : ℝ) (hε : ε ≤ 1)
    (hcollision : (FiniteProb.pi (matrixPrivateProbability G k (fun _ => R))).prob
      (fun ω => ¬uniqueIDs ω) ≤ δ)
    (hdomination : (FiniteProb.pi (matrixPrivateProbability G k (fun _ => R))).prob
      (fun ω => ExternallyDominatable (H ω) C) ≤ γ)
    (hcorrect : ∀ ω, 1-ε ≤ ν.real {w | Maximal (H ω).IsIndepSet (output ω w)})
    (hsimulation : ∀ ω, uniqueIDs ω → ∀ w v, v ∈ C → ∀ x,
      x = v ∨ (H ω).Adj v x → (x ∈ candidates ω w ↔ x ∈ output ω w))
    (hmeas : ∀ ω, MeasurableSet {w | Occupies C (repair (H ω) (candidates ω w))})
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ k)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log (k:ℝ))
    (hupper : Real.log (k:ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (1-ε)*(1-δ-γ) ≤ occupancyCap (n+1) ((d+1:ℕ):ℝ) := by
  apply finite_obstruction (FiniteProb.pi (matrixPrivateProbability G k (fun _ => R))) ν H C
    output candidates uniqueIDs ε δ γ _ hε hcollision hdomination hcorrect hsimulation hmeas
  intro w
  rw [FiniteProb.prob_congr _ (fun ω => hrep ω w)]
  exact anonymous_graph_occupancy G hreg ht R (A w) e₀ (hzero w) hD hk hlower hupper
end TreeGeometry
end
end MISLocal
end


