-- Prove2me | solution 1 for ARTreeCover.Supplement.theorem_16
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:39:05.852734+00:00
-- url     : https://prove2.me/submissions/634db9b3-2dfe-41c2-aedd-cf4d3e923cf3

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_64.hex_16.Def_ARTreeCover_IsPairwiseCover
import Definitions.hex_e6.hex_8b.Def_ARTreeCover_Supplement_HasPathSep

open scoped ENNReal
open ARTreeCover ARTreeCover.Supplement

section Routes
variable {V : Type} (G : WGraph V)

private def Route (U : Set V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) ∧ G.walkWeight p ≤ r

private theorem route_min [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.distIn U a b ≤ r) (hr : r ≠ ∞) : Route G U a b r := by
  classical
  let P := Finset.univ.filter fun p : G.graph.Path a b => ∀ x ∈ p.val.support, x ∈ U
  have mem : ∀ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) → p.toPath ∈ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hp x (p.support_toPath_subset_support hx)⟩
  have hn : P.Nonempty := by
    by_contra he
    have htop : ∞ ≤ G.distIn U a b := le_iInf fun p => le_iInf fun hp => (he ⟨_, mem p hp⟩).elim
    exact hr (top_unique (htop.trans h))
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => G.walkWeight p.val) hn
  refine ⟨p.val, (Finset.mem_filter.mp hp).2, le_trans ?_ h⟩
  refine le_iInf fun q => le_iInf fun hq => (hmin _ (mem q hq)).trans ?_
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (G.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem route_le {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : G.distIn U a b ≤ r := by
  obtain ⟨p, hp, hw⟩ := h
  exact iInf_le_of_le p (iInf_le_of_le hp hw)

private theorem route_add {U : Set V} {a b c : V} {r s : ℝ≥0∞}
    (h : Route G U a b r) (h' : Route G U b c s) : Route G U a c (r + s) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hw'⟩ := h'
  refine ⟨p.append q, fun x hx => (p.mem_support_append_iff q |>.mp hx).elim (hp x) (hq x), ?_⟩
  simpa only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
    using add_le_add hw hw'

private theorem route_rev {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : Route G U b a r := by
  obtain ⟨p, hp, hw⟩ := h
  refine ⟨p.reverse, ?_, ?_⟩
  · simpa using hp
  · simpa [WGraph.walkWeight] using hw

private theorem graph_self (x : V) : G.dist x x = 0 := by
  exact le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) (bot_le)

private theorem route_ball [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.dist a b ≤ r) (hr : r ≠ ∞) (hu : ∀ x, G.dist a x ≤ r → x ∈ U) :
    Route G U a b r := by
  classical
  have hall : G.distIn Set.univ a b ≤ r := by simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hw⟩ := route_min G hall hr
  refine ⟨p, ?_, hw⟩
  intro x hx
  apply hu
  refine iInf_le_of_le (p.takeUntil x hx) (le_trans ?_ hw)
  have he := congrArg G.walkWeight (p.take_spec hx)
  simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
  exact (le_add_right le_rfl).trans_eq he

end Routes

private theorem complete_parts {V : Type} [DecidableEq V] [Fintype V] (P : Set (Finset V))
    (hne : ∀ B ∈ P, B.Nonempty)
    (huniq : ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, x ∈ B → A = B) :
    ∃ Q : Finpartition (Finset.univ : Finset V), (∀ B ∈ P, B ∈ Q.parts) ∧
      ∀ B ∈ Q.parts, B ∈ P ∨ ∃ x, B = {x} := by
  classical
  let Q := Finset.univ.filter fun B : Finset V => B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A
  have mem : ∀ B, B ∈ Q ↔ B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A := by simp [Q]
  have hn : ∅ ∉ Q := by
    intro h
    rcases (mem _).mp h with he | ⟨x, he, _⟩
    · exact (hne _ he).ne_empty rfl
    · simp at he
  have hex : ∀ x ∈ (Finset.univ : Finset V), ∃! B, B ∈ Q ∧ x ∈ B := by
    intro x _
    by_cases h : ∃ A ∈ P, x ∈ A
    · obtain ⟨A, ha, hx⟩ := h
      refine ⟨A, ⟨(mem _).mpr (Or.inl ha), hx⟩, ?_⟩
      rintro B ⟨hb, hx'⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, hy⟩
      · exact huniq B hb' A ha _ hx' hx
      obtain rfl := Finset.mem_singleton.mp hx'
      exact (hy A ha hx).elim
    · push Not at h
      refine ⟨{x}, ⟨(mem _).mpr (Or.inr ⟨x, rfl, h⟩), by simp⟩, ?_⟩
      rintro B ⟨hb, hx⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, _⟩
      · exact (h B hb' hx).elim
      rw [Finset.mem_singleton.mp hx]
  refine ⟨Finpartition.ofExistsUnique Q (fun _ _ => Finset.subset_univ _) hex hn,
    fun B hb => (mem B).mpr (Or.inl hb), ?_⟩
  intro B hb
  exact ((mem B).mp hb).imp_right fun ⟨x, he, _⟩ => ⟨x, he⟩

private theorem singleton_radius {V : Type} (G : WGraph V) (x : V) (r : ℝ) :
    RadiusLE G true {x} r := by
  refine ⟨x, by simp, ?_⟩
  intro y hy
  obtain rfl := Finset.mem_singleton.mp hy
  exact route_le G ⟨SimpleGraph.Walk.nil, by simp, by simp [WGraph.walkWeight]⟩

section Footprints
variable {V : Type} (G : WGraph V)

private theorem route_sub {A B : Set V} (h : A ⊆ B) {x y : V} {r s : ℝ≥0∞} (hle : r ≤ s)
    (hx : Route G A x y r) : Route G B x y s := by
  obtain ⟨p, hp, hw⟩ := hx
  exact ⟨p, fun z hz => h (hp z hz), hw.trans hle⟩

private theorem footprint [Fintype V] [DecidableEq V] (x y : V) {Δ : ℝ}
    (h : G.dist x y ≤ ENNReal.ofReal Δ) :
    ∃ A : Finset V, x ∈ A ∧ y ∈ A ∧ ∀ a ∈ A, ∀ b ∈ A,
      Route G (↑A) a b (ENNReal.ofReal Δ) := by
  have hall : G.distIn Set.univ x y ≤ ENNReal.ofReal Δ := by
    simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hw⟩ := route_min G hall ENNReal.ofReal_ne_top
  refine ⟨p.support.toFinset, List.mem_toFinset.mpr p.start_mem_support,
    List.mem_toFinset.mpr p.end_mem_support, ?_⟩
  intro a ha b hb
  have aux : ∀ {u v : V} (w : G.graph.Walk u v), w.support ⊆ p.support →
      G.walkWeight w ≤ G.walkWeight p → ∀ z ∈ w.support,
      Route G (↑p.support.toFinset) u z (ENNReal.ofReal Δ) := by
    intro u v w hs hp z hz
    refine ⟨w.takeUntil z hz, fun t ht => List.mem_toFinset.mpr (hs (w.support_takeUntil_subset_support hz ht)), ?_⟩
    have he := congrArg G.walkWeight (w.take_spec hz)
    simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
    exact ((le_add_right le_rfl).trans_eq he).trans (hp.trans hw)
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have he := congrArg G.walkWeight (p.take_spec ha')
  simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
  have hm : b ∈ ((p.takeUntil a ha').append (p.dropUntil a ha')).support := by
    rw [p.take_spec ha']
    exact hb'
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hm with hl | hr
  · apply aux (p.takeUntil a ha').reverse _ _ b (by simpa using hl)
    · intro t ht
      exact p.support_takeUntil_subset_support ha' (by simpa using ht)
    · simpa [WGraph.walkWeight] using (le_add_right le_rfl).trans_eq he
  · apply aux (p.dropUntil a ha') _ _ b hr
    · exact p.support_dropUntil_subset_support ha'
    · exact (le_add_left le_rfl).trans_eq he

end Footprints

section Intrinsic
open SimpleGraph
variable {V : Type} (G : WGraph V)

private theorem weight_fin {x y : V} (p : G.graph.Walk x y) : G.walkWeight p ≠ ∞ := by
  induction p with
  | nil => simp [WGraph.walkWeight]
  | cons _ _ ih => simpa [WGraph.walkWeight, ENNReal.add_eq_top] using ih

private theorem intrinsic_tri (U : Set V) (x y z : V) :
    G.distIn U x z ≤ G.distIn U x y + G.distIn U y z := by
  unfold WGraph.distIn
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hp => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun hq => route_le G (route_add G ⟨p, hp, le_rfl⟩ ⟨q, hq, le_rfl⟩)

private theorem intrinsic_symm (U : Set V) (x y : V) : G.distIn U x y = G.distIn U y x := by
  have aux : ∀ a b, G.distIn U a b ≤ G.distIn U b a := fun a b =>
    le_iInf fun p => le_iInf fun hp => route_le G (route_rev G ⟨p, hp, le_rfl⟩)
  exact le_antisymm (aux x y) (aux y x)

private theorem intrinsic_self {U : Set V} {x : V} (hx : x ∈ U) : G.distIn U x x = 0 := by
  exact le_antisymm (route_le G ⟨Walk.nil, by simpa using hx, by simp [WGraph.walkWeight]⟩) bot_le

private theorem initial_shortest {U : Set V} {x y z : V} (p : G.graph.Walk x y)
    (q : G.graph.Walk y z) (h : ∀ a ∈ (p.append q).support, a ∈ U)
    (he : G.walkWeight (p.append q) = G.distIn U x z) :
    G.walkWeight p = G.distIn U x y ∧ G.walkWeight q = G.distIn U y z := by
  have hp : G.distIn U x y ≤ G.walkWeight p :=
    route_le G ⟨p, fun _ hx => h _ ((p.mem_support_append_iff q).mpr (.inl hx)), le_rfl⟩
  have hq : G.distIn U y z ≤ G.walkWeight q :=
    route_le G ⟨q, fun _ hx => h _ ((p.mem_support_append_iff q).mpr (.inr hx)), le_rfl⟩
  have heq : G.walkWeight p + G.walkWeight q ≤ G.distIn U x y + G.distIn U y z := by
    simpa [WGraph.walkWeight] using he.trans_le (intrinsic_tri G U x y z)
  exact ⟨le_antisymm ((ENNReal.add_le_add_iff_right (weight_fin G q)).mp
    (heq.trans (add_le_add le_rfl hq))) hp, le_antisymm
    ((ENNReal.add_le_add_iff_left (weight_fin G p)).mp (heq.trans (add_le_add hp le_rfl))) hq⟩

private theorem path_coordinates {U : Set V} {x y : V} (p : G.graph.Walk x y)
    (h : ∀ a ∈ p.support, a ∈ U) (he : G.walkWeight p = G.distIn U x y) :
    ∃ f : V → ℝ, ∀ u ∈ p.support, ∀ v ∈ p.support,
      G.distIn U u v = ENNReal.ofReal |f u - f v| := by
  classical
  let f := fun a => (G.distIn U x a).toReal
  have pair : ∀ {u v} (a : G.graph.Walk x u) (b : G.graph.Walk u v) (c : G.graph.Walk v y),
      (a.append b).append c = p → G.distIn U u v = ENNReal.ofReal |f u - f v| := by
    intro u v a b c hh
    have h₁ := (initial_shortest G (a.append b) c (by rw [hh]; exact h) (by rw [hh]; exact he)).1
    have h₂ := initial_shortest G a b (fun z hz => h z (hh ▸
      ((a.append b).mem_support_append_iff c).mpr (.inl hz))) h₁
    have h₃ : G.walkWeight (a.append b) = G.walkWeight a + G.walkWeight b := by
      simp [WGraph.walkWeight]
    unfold f
    rw [← h₂.1, ← h₂.2, ← h₁, h₃, ENNReal.toReal_add (weight_fin G a) (weight_fin G b),
      sub_add_cancel_left, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (weight_fin G b)]
  refine ⟨f, ?_⟩
  intro u hu v hv
  have hm : v ∈ ((p.takeUntil u hu).append (p.dropUntil u hu)).support := by rw [p.take_spec hu]; exact hv
  rcases (Walk.mem_support_append_iff _ _).mp hm with hl | hr
  · rw [intrinsic_symm, abs_sub_comm]
    exact pair ((p.takeUntil u hu).takeUntil v hl) ((p.takeUntil u hu).dropUntil v hl)
      (p.dropUntil u hu) (by rw [Walk.take_spec, Walk.take_spec])
  · exact pair (p.takeUntil u hu) ((p.dropUntil u hu).takeUntil v hr) ((p.dropUntil u hu).dropUntil v hr)
      (by rw [← Walk.append_assoc, Walk.take_spec, Walk.take_spec])

variable [Fintype V]

private noncomputable def disk (U : Set V) (r : ℝ) (c : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z => G.distIn U c z ≤ ENNReal.ofReal r

private theorem disk_mem (U : Set V) (r : ℝ) (c z : V) :
    z ∈ disk G U r c ↔ G.distIn U c z ≤ ENNReal.ofReal r := by
  classical
  simp [disk]

private theorem disk_sub (U : Set V) (r : ℝ) (c : V) : (↑(disk G U r c) : Set V) ⊆ U := by
  intro x hx
  obtain ⟨p, hp, _⟩ := route_min G ((disk_mem G U r c x).mp hx) ENNReal.ofReal_ne_top
  exact hp x p.end_mem_support

private theorem disk_route {U : Set V} {r : ℝ} {c x : V} (hx : x ∈ disk G U r c) :
    Route G (↑(disk G U r c)) c x (ENNReal.ofReal r) := by
  classical
  obtain ⟨p, hp, hw⟩ := route_min G ((disk_mem G U r c x).mp hx) ENNReal.ofReal_ne_top
  refine ⟨p, ?_, hw⟩
  intro y hy
  apply (disk_mem G U r c y).mpr
  have h := congrArg G.walkWeight (p.take_spec hy)
  simp only [WGraph.walkWeight, Walk.edges_append, List.map_append, List.sum_append] at h
  exact route_le G ⟨p.takeUntil y hy, fun z hz => hp z (p.support_takeUntil_subset_support hy hz),
    ((le_add_right le_rfl).trans_eq h).trans hw⟩

private theorem disk_radius {U : Set V} (r : ℝ) {c : V} (hc : c ∈ U) :
    RadiusLE G true (disk G U r c) r :=
  ⟨c, (disk_mem G U r c c).mpr (by rw [intrinsic_self G hc]; exact bot_le),
    fun _ h => route_le G (disk_route G h)⟩

end Intrinsic

section Clusters
variable {V : Type} [Fintype V] (G : WGraph V)

private def Batch (U : Set V) (r : ℝ) (P : Set (Finset V)) :=
  (∀ C ∈ P, (↑C : Set V) ⊆ U ∧ RadiusLE G true C r) ∧
  ∀ B ∈ P, ∀ C ∈ P, ∀ x ∈ B, x ∈ C → B = C

private def Tight (Δ : ℝ) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, Route G (↑A) x y (ENNReal.ofReal Δ)

private def Captures {I : Type} (F : I → Set (Finset V)) (A : Finset V) :=
  ∃ i, ∃ B ∈ F i, A ⊆ B

private theorem batch_empty (U : Set V) (r : ℝ) : Batch G U r ∅ := by simp [Batch]

private theorem batch_pad {I : Type} (U : Set V) (r : ℝ) (F : I → Set (Finset V))
    (hF : ∀ i, Batch G U r (F i)) {j : ℕ} (e : I ↪ Fin j) :
    ∃ H : Fin j → Set (Finset V), (∀ i, Batch G U r (H i)) ∧
      ∀ A, Captures F A → Captures H A := by
  let H := fun i => {B | ∃ a, e a = i ∧ B ∈ F a}
  refine ⟨H, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rintro B ⟨a, _, h⟩
      exact (hF a).1 B h
    rintro B ⟨a, ha, h⟩ C ⟨b, hb, h'⟩ x hx hx'
    obtain rfl := e.injective (ha.trans hb.symm)
    exact (hF a).2 B h C h' x hx hx'
  · rintro A ⟨a, B, hb, hs⟩
    exact ⟨e a, B, ⟨a, rfl, hb⟩, hs⟩

private theorem near_centers {U Q : Set V} {ρ : Option V} (h : IsShortestPathSet G U Q ρ)
    (w : ℝ) (hw : 0 < w) :
    ∃ (f : V → ℝ) (z : ℤ → V),
      (∀ x ∈ Q, ∀ y ∈ Q, G.distIn U x y = ENNReal.ofReal |f x - f y|) ∧
      Q ⊆ U ∧ ∀ x ∈ Q, z ⌊f x / w⌋ ∈ Q ∧
        ⌊f (z ⌊f x / w⌋) / w⌋ = ⌊f x / w⌋ ∧ G.distIn U (z ⌊f x / w⌋) x ≤ ENNReal.ofReal w := by
  classical
  obtain ⟨a,b,p,_,hs,he,rfl,_⟩ := h
  obtain ⟨f,hf⟩ := path_coordinates G p hs he
  let _ : Nonempty V := ⟨a⟩
  have hex : ∀ j : ℤ, (∃ x ∈ p.support, ⌊f x / w⌋ = j) → ∃ x ∈ p.support, ⌊f x / w⌋ = j := fun _ h => h
  choose! z hz heq using hex
  refine ⟨f,z,hf,fun x hx => hs x hx, ?_⟩
  intro x hx
  let j := ⌊f x / w⌋
  have h₀ : ∃ y ∈ p.support, ⌊f y / w⌋ = j := ⟨x, hx, rfl⟩
  refine ⟨hz j h₀, heq j h₀, ?_⟩
  rw [hf _ (hz j h₀) _ hx]
  apply ENNReal.ofReal_le_ofReal
  have lo : ∀ y, ⌊f y / w⌋ = j → (j : ℝ) * w ≤ f y := by
    intro y hy
    exact (le_div_iff₀ hw).mp (by rw [← hy]; exact Int.floor_le _)
  have hi : ∀ y, ⌊f y / w⌋ = j → f y < ((j : ℝ) + 1) * w := by
    intro y hy
    exact (div_lt_iff₀ hw).mp (by rw [← hy]; exact Int.lt_floor_add_one _)
  have h₁ := lo x rfl
  have h₂ := hi x rfl
  have h₃ := lo _ (heq j h₀)
  have h₄ := hi _ (heq j h₀)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem bin_unique {a b w R : ℝ} (hw : 0 < w) {m : ℕ} (hwide : 2 * R ≤ ((m : ℝ) - 1) * w)
    (he : ⌊a / w⌋ ≡ ⌊b / w⌋ [ZMOD (m : ℤ)]) (h : |a - b| ≤ 2 * R) : ⌊a / w⌋ = ⌊b / w⌋ := by
  have aux : ∀ a b : ℝ, ⌊a / w⌋ ≡ ⌊b / w⌋ [ZMOD (m : ℤ)] → b - a ≤ 2 * R → ⌊b / w⌋ ≤ ⌊a / w⌋ := by
    intro x y he hxy
    by_contra! hlt
    have hmod := Int.le_of_dvd (sub_pos.mpr hlt) he.dvd
    have hgap : (m : ℝ) ≤ (⌊y / w⌋ : ℝ) - ⌊x / w⌋ := by exact_mod_cast hmod
    have lo := (le_div_iff₀ hw).mp (Int.floor_le (y / w))
    have hi := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x / w))
    linarith only [hxy, lo, hi, hwide, mul_le_mul_of_nonneg_right hgap hw.le]
  exact le_antisymm (aux b a he.symm (abs_le.mp h).2) (aux a b he (by linarith [(abs_le.mp h).1]))

private theorem path_batches {U Q : Set V} {ρ : Option V} (h : IsShortestPathSet G U Q ρ)
    (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) :
    ∃ F : Fin (⌈4 / ε⌉₊ + 3) → Set (Finset V),
      (∀ i, Batch G U ((1 + ε / 2) * Δ) (F i)) ∧
      ∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → (∃ x ∈ A, x ∈ Q) → Captures F A := by
  classical
  let m := ⌈4 / ε⌉₊ + 3
  let w := ε / 2 * Δ
  let R := (1 + ε / 2) * Δ
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < R := by unfold R; positivity
  have hm : (0 : ℤ) < m := by unfold m; omega
  have hwide : 2 * R ≤ ((m : ℝ) - 1) * w := by
    have hceil := (div_le_iff₀ he).mp (Nat.le_ceil (4 / ε))
    unfold m R w
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hceil hΔ.le]
  obtain ⟨f,z,hf,hsub,hz⟩ := near_centers G h w hw
  let F := fun i : Fin m => {B | ∃ x ∈ Q, ⌊f x / w⌋ % m = i.val ∧ B = disk G U R (z ⌊f x / w⌋)}
  refine ⟨F, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rintro B ⟨x,hx,_,rfl⟩
      exact ⟨disk_sub G _ _ _, disk_radius G R (hsub (hz _ hx).1)⟩
    rintro B ⟨x,hx,hi,rfl⟩ C ⟨y,hy,hj,rfl⟩ u hu hv
    let a := z ⌊f x / w⌋
    let b := z ⌊f y / w⌋
    have hab : G.distIn U a b ≤ ENNReal.ofReal (2 * R) := by
      rw [two_mul, ENNReal.ofReal_add hr.le hr.le]
      refine (intrinsic_tri G U a u b).trans (add_le_add ((disk_mem G U R a u).mp hu) ?_)
      rw [intrinsic_symm]
      exact (disk_mem G U R b u).mp hv
    rw [hf a (hz x hx).1 b (hz y hy).1] at hab
    have hmod : ⌊f a / w⌋ ≡ ⌊f b / w⌋ [ZMOD (m : ℤ)] := by
      unfold a b Int.ModEq
      rw [(hz x hx).2.1, (hz y hy).2.1, hi, hj]
    have hbin := bin_unique hw hwide hmod ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hab)
    unfold a b at hbin
    rw [(hz x hx).2.1, (hz y hy).2.1] at hbin
    rw [hbin]
  · rintro A hA hT ⟨x,hx,hq⟩
    let j := ⌊f x / w⌋ % m
    have hj := Int.emod_lt_of_pos ⌊f x / w⌋ hm
    have hj' := Int.emod_nonneg ⌊f x / w⌋ hm.ne'
    refine ⟨⟨j.toNat, by unfold j; omega⟩, disk G U R (z ⌊f x / w⌋),
      ⟨x,hq,(Int.toNat_of_nonneg hj').symm,rfl⟩, ?_⟩
    intro y hy
    apply (disk_mem G U R _ _).mpr
    have heq : R = w + Δ := by unfold R w; ring
    rw [heq, ENNReal.ofReal_add hw.le hΔ.le]
    exact (intrinsic_tri G U _ x _).trans (add_le_add (hz _ hq).2.2
      (route_le G (route_sub G hA le_rfl (hT _ hx _ hy))))

end Clusters

section Region
open SimpleGraph
variable {V : Type} [Fintype V] (G : WGraph V)

private def region (U : Set V) : WGraph V where
  graph := {
    Adj x y := G.graph.Adj x y ∧ x ∈ U ∧ y ∈ U
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  w := G.w
  w_pos := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      exact G.w_pos _ (G.graph.mem_edgeSet.mpr he.1)

private theorem region_sub (U : Set V) : IsSubgraph G U (region G U) :=
  ⟨fun _ _ h => h.1, fun _ _ h => h.2, fun _ _ => rfl⟩

private theorem region_edges {U : Set V} {x y : V} (p : G.graph.Walk x y)
    (h : ∀ z ∈ p.support, z ∈ U) : ∀ e ∈ p.edges, e ∈ (region G U).graph.edgeSet := by
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro he
    exact ⟨p.edges_subset_edgeSet he, h _ (p.fst_mem_support_of_mem_edges he),
      h _ (p.snd_mem_support_of_mem_edges he)⟩

private theorem region_tight {U : Set V} {A : Finset V} {Δ : ℝ}
    (hA : (↑A : Set V) ⊆ U) (ht : Tight G Δ A) : Tight (region G U) Δ A := by
  intro x hx y hy
  obtain ⟨p, hp, hw⟩ := ht _ hx _ hy
  have he := region_edges G p (fun z hz => hA (hp z hz))
  refine ⟨p.transfer _ he, by rwa [Walk.support_transfer], ?_⟩
  rw [WGraph.walkWeight, Walk.edges_transfer]
  exact hw

private theorem region_batch {U : Set V} {P : Set (Finset V)} {r : ℝ}
    (h : Batch (region G U) U r P) : Batch G U r P := by
  refine ⟨?_, h.2⟩
  intro B hb
  obtain ⟨hs,c,hc,hr⟩ := h.1 B hb
  refine ⟨hs,c,hc,?_⟩
  intro x hx
  obtain ⟨p,hp,hw⟩ := route_min _ (hr _ hx) ENNReal.ofReal_ne_top
  refine route_le G ⟨p.mapLe (region_sub G U).1, ?_, ?_⟩
  · rwa [Walk.support_mapLe_eq_support]
  · rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges]
    exact hw

private def component (U : Set V) (x : V) : Set V :=
  {y | ∃ p : G.graph.Walk x y, ∀ z ∈ p.support, z ∈ U}

private theorem comp_sub (U : Set V) (x : V) : component G U x ⊆ U := by
  rintro y ⟨p,hp⟩
  exact hp _ p.end_mem_support

private theorem comp_eq {U : Set V} {x y a : V} (hx : a ∈ component G U x) (hy : a ∈ component G U y) :
    component G U x = component G U y := by
  have aux : ∀ x y, a ∈ component G U x → a ∈ component G U y → component G U x ⊆ component G U y := by
    rintro x y ⟨p,hp⟩ ⟨q,hq⟩ z ⟨r,hr⟩
    refine ⟨q.append (p.reverse.append r), ?_⟩
    intro b hb
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hb
    exact hb.elim (hq b) (fun h => h.elim (hp b) (hr b))
  exact Set.Subset.antisymm (aux _ _ hx hy) (aux _ _ hy hx)

private theorem balanced_back {U S : Set V} (h : IsBalancedSep (region G U).graph U S) :
    IsBalancedSep G.graph U S := by
  refine ⟨h.1, ?_⟩
  intro x hx
  refine le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_)) (h.2 _ hx)
  rintro y ⟨p,hp⟩
  exact ⟨p.transfer _ (region_edges G p (fun z hz => (hp z hz).1)), by rwa [Walk.support_transfer]⟩

end Region

private def LocalCut {V : Type} [Fintype V] (G : WGraph V) (Δ r : ℝ) (m : ℕ) :=
  ∀ U : Set V, ∃ S, IsBalancedSep G.graph U S ∧ ∃ P : Fin m → Set (Finset V),
    (∀ i, Batch G U r (P i)) ∧
    ∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → (∃ x ∈ A, x ∈ S) → Captures P A

private theorem via_batches {V : Type} [Fintype V] {G : WGraph V} {U : Set V}
    {ℓ : ℕ} {c : Fin ℓ → ℕ} {tree : Bool} (h : HasPathSep G U ℓ c tree)
    (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) {p : ℕ} (hp : ∑ i, c i ≤ p) :
    ∃ S, IsBalancedSep G.graph U S ∧ ∃ F : Fin ((⌈4 / ε⌉₊ + 3) * p) → Set (Finset V),
      (∀ i, Batch G U ((1 + ε / 2) * Δ) (F i)) ∧
      ∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → (∃ x ∈ A, x ∈ S) → Captures F A := by
  classical
  obtain ⟨Q,hq,hs⟩ := h
  let W := fun i : Fin ℓ => U \ ⋃ (i' : Fin ℓ) (_ : i' < i), ⋃ j, Q i' j
  let b := ⌈4 / ε⌉₊ + 3
  choose ρ hpaths using hq
  choose F hF hcov using fun i j => path_batches G (hpaths i j).1 Δ ε hΔ he
  let I := Fin b × (Σ i, Fin (c i))
  let P := fun a : I => F a.2.1 a.2.2 a.1
  have hsize : Fintype.card I ≤ b * p := by
    simp only [I, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hp
  let e : I ↪ Fin (b * p) := ⟨fun i => Fin.castLE hsize (Fintype.equivFin _ i),
    (Fin.castLE_injective hsize).comp (Fintype.equivFin _).injective⟩
  have hP : ∀ i, Batch G U ((1 + ε / 2) * Δ) (P i) := by
    rintro ⟨a,i,j⟩
    exact ⟨fun B hb => ⟨fun _ hx => ((hF i j a).1 B hb).1 hx |>.1, ((hF i j a).1 B hb).2⟩,
      (hF i j a).2⟩
  obtain ⟨T,ht,hl⟩ := batch_pad G U _ P hP e
  refine ⟨_,hs,T,ht,?_⟩
  rintro A hA hT ⟨x,hx,hx'⟩
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨i,j,hij⟩ := hx'
  let J := Finset.univ.filter fun k : Fin ℓ => ∃ l, ∃ y ∈ A, y ∈ Q k l
  have hn : J.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, x, hx, hij⟩⟩
  let k := J.min' hn
  obtain ⟨l,hmeet⟩ := (Finset.mem_filter.mp (J.min'_mem hn)).2
  have hw : (↑A : Set V) ⊆ W k := by
    intro y hy
    refine ⟨hA hy, ?_⟩
    simp only [Set.mem_iUnion]
    rintro ⟨i,hi,j,hj⟩
    exact hi.not_ge (J.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, y, hy, hj⟩))
  obtain ⟨a,B,hb,hsub⟩ := hcov k l A hw hT hmeet
  exact hl A ⟨(a,⟨k,l⟩),B,hb,hsub⟩

private theorem descend {V : Type} [Fintype V] {G : WGraph V} {Δ r : ℝ} {m : ℕ}
    (h : LocalCut G Δ r m) (j : ℕ) (U : Set V) (hu : U.ncard < 2 ^ (j + 1)) :
    ∃ P : Fin j × Fin m → Set (Finset V), (∀ i, Batch G U r (P i)) ∧
      ∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → 2 ≤ A.card → Captures P A := by
  classical
  induction j generalizing U with
  | zero =>
    refine ⟨fun _ => ∅, fun _ => batch_empty G _ _, ?_⟩
    intro A hA _ ha
    have hx := Set.ncard_le_ncard hA
    rw [Set.ncard_coe_finset] at hx
    change U.ncard < 2 at hu
    omega
  | succ j ih =>
    obtain ⟨S,hs,P,hp,hcov⟩ := h U
    let C := {B | ∃ x ∈ U \ S, B = component G (U \ S) x}
    have hC : ∀ B : ↥C, B.val ⊆ U ∧ B.val.ncard < 2 ^ (j + 1) := by
      rintro ⟨B, x, hx, rfl⟩
      refine ⟨fun _ h => (comp_sub G _ x h).1, ?_⟩
      have hsmall : 2 * (component G (U \ S) x).ncard ≤ U.ncard := hs.2 x hx
      rw [pow_succ] at hu
      change (component G (U \ S) x).ncard < _
      omega
    choose F hF hcover using fun B : ↥C => ih B.val (hC B).2
    let R := fun i => {D | ∃ B : ↥C, D ∈ F B i}
    have hR : ∀ i, Batch G U r (R i) := by
      intro i
      refine ⟨?_, ?_⟩
      · rintro D ⟨B,hb⟩
        exact ⟨((hF B i).1 _ hb).1.trans (hC B).1, ((hF B i).1 _ hb).2⟩
      rintro D ⟨B,hb⟩ E ⟨B',hb'⟩ x hx hx'
      have h₁ : x ∈ B.val := ((hF B i).1 _ hb).1 hx
      have h₂ : x ∈ B'.val := ((hF B' i).1 _ hb').1 hx'
      have he : B = B' := by
        apply Subtype.ext
        obtain ⟨a,_,ha⟩ := B.property
        obtain ⟨b,_,hb⟩ := B'.property
        rw [ha] at h₁ ⊢
        rw [hb] at h₂ ⊢
        exact comp_eq G h₁ h₂
      subst B'
      exact (hF B i).2 D hb E hb' x hx hx'
    let T : Fin (j + 1) × Fin m → Set (Finset V) := fun i =>
      Fin.cases (P i.2) (fun l => R (l,i.2)) i.1
    refine ⟨T, ?_, ?_⟩
    · rintro ⟨i,a⟩
      cases i using Fin.cases with
      | zero => exact hp a
      | succ l => exact hR (l,a)
    intro A hA ht ha
    by_cases hm : ∃ x ∈ A, x ∈ S
    · obtain ⟨i,D,hD,hsub⟩ := hcov A hA ht hm
      exact ⟨(0,i), D, hD, hsub⟩
    push Not at hm
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    let B : ↥C := ⟨component G (U \ S) x, x, ⟨hA hx, hm x hx⟩, rfl⟩
    have hxB : (↑A : Set V) ⊆ B.val := by
      intro y hy
      obtain ⟨p,hp,_⟩ := ht x hx y hy
      exact ⟨p, fun z hz => ⟨hA (hp z hz), hm _ (hp z hz)⟩⟩
    obtain ⟨⟨l,i⟩,D,hD,hsub⟩ := hcover B A hxB ht ha
    exact ⟨(l.succ,i), D, ⟨B,hD⟩, hsub⟩

private theorem cuts_to_layers {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V}
    {Δ r : ℝ} {m : ℕ} (hΔ : 0 < Δ) (h : LocalCut G Δ r m) :
    ∃ s : ℕ, (s : ℝ) ≤ m * logL (Fintype.card V) ∧
      ∃ P : Fin s → Finpartition (Finset.univ : Finset V), LayeredRadiusLE G true P r ∧
        ∀ A : Finset V, A.Nonempty → Tight G Δ A → ∃ i, ∃ B ∈ (P i).parts, A ⊆ B := by
  classical
  let j := max 1 (Nat.log 2 (Fintype.card V))
  have hj : (j : ℝ) ≤ logL (Fintype.card V) := by
    unfold j logL
    push_cast
    exact max_le_max le_rfl (by simpa using Real.natLog_le_logb (Fintype.card V) 2)
  have hsize : (Set.univ : Set V).ncard < 2 ^ (j + 1) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_right _ _)))
  obtain ⟨F,hF,hcov⟩ := descend h j Set.univ hsize
  have hne : ∀ i, ∀ B ∈ F i, B.Nonempty := by
    intro i B hb
    obtain ⟨c,hc,_⟩ := ((hF i).1 B hb).2
    exact ⟨c,hc⟩
  choose Q hQ hparts using fun i => complete_parts (F i) (hne i) (hF i).2
  let e := Fintype.equivFin (Fin j × Fin m)
  refine ⟨_, ?_, fun i => Q (e.symm i), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hj (by positivity)
  · intro i C hc
    rcases hparts _ C hc with hC | ⟨x,rfl⟩
    · exact ((hF _).1 C hC).2
    exact singleton_radius _ _ _
  · intro A hA ht
    by_cases ha : 2 ≤ A.card
    · obtain ⟨i,B,hb,hs⟩ := hcov _ (Set.subset_univ _) ht ha
      exact ⟨e i,B,by simpa using hQ i B hb,hs⟩
    obtain ⟨x,hx⟩ := hA
    obtain ⟨S,hs,P,_,hp⟩ := h {x}
    have hxS : x ∈ S := by
      by_contra hn
      have hx' : x ∈ ({x} : Set V) \ S := ⟨rfl,hn⟩
      have hsmall := hs.2 x hx'
      have hpos : 0 < (component G ({x} \ S) x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨x,SimpleGraph.Walk.nil,by simpa using hx'⟩
      change 2 * (component G ({x} \ S) x).ncard ≤ _ at hsmall
      rw [Set.ncard_singleton] at hsmall
      omega
    have hsing : A = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx,
      fun y hy => Finset.card_le_one.mp (show A.card ≤ 1 by omega) y hy x hx⟩
    obtain ⟨i,_⟩ := hp A (by simp [hsing]) ht ⟨x,hx,hxS⟩
    let l : Fin j := ⟨0, by unfold j; omega⟩
    obtain ⟨C,hc,hm⟩ := (Q (l,i)).exists_mem (Finset.mem_univ x)
    exact ⟨e (l,i), C, by simpa using hc, by simpa [hsing] using hm⟩

private theorem from_tight {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V} {Δ α : ℝ}
    (hΔ : 0 < Δ) {s : ℕ} {P : Fin s → Finpartition (Finset.univ : Finset V)}
    (hr : LayeredRadiusLE G true P (α * Δ))
    (ht : ∀ A : Finset V, A.Nonempty → Tight G Δ A → ∃ i, ∃ B ∈ (P i).parts, A ⊆ B) :
    IsPairwiseCover G true Δ α P ∧ IsNeighborhoodCover G true (Δ / 2) (2 * α) P := by
  classical
  refine ⟨⟨hr, ?_⟩, ⟨by rw [show 2 * α * (Δ / 2) = α * Δ by ring]; exact hr, ?_⟩⟩
  · intro x y hxy
    obtain ⟨A,hx,hy,ha⟩ := footprint G x y hxy
    obtain ⟨i,B,hb,hh⟩ := ht A ⟨x,hx⟩ ha
    exact ⟨i,B,hb,hh hx,hh hy⟩
  · intro x
    let A := Finset.univ.filter fun y => G.dist x y ≤ ENNReal.ofReal (Δ / 2)
    have hm : ∀ y, y ∈ A ↔ G.dist x y ≤ ENNReal.ofReal (Δ / 2) := by simp [A]
    have hy : ∀ y ∈ A, Route G (↑A) x y (ENNReal.ofReal (Δ / 2)) := fun y hy =>
      route_ball G ((hm y).mp hy) ENNReal.ofReal_ne_top (fun z hz => (hm z).mpr hz)
    have ha : Tight G Δ A := by
      intro a ha b hb
      have h := route_add G (route_rev G (hy _ ha)) (hy _ hb)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h
      exact h
    obtain ⟨i,B,hb,hh⟩ := ht A ⟨x,(hm x).mpr (by simp [graph_self])⟩ ha
    exact ⟨i,B,hb,fun y h => hh ((hm y).mpr h)⟩

theorem solution (V : Type) [Fintype V] [DecidableEq V] (G : WGraph V) (p : ℕ) (Δ ε : ℝ)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hG : IsPPathSeparable G p false) :
    ∃ s : ℕ, (s : ℝ) ≤ ((⌈4 / ε⌉₊ : ℝ) + 3) * p * logL (Fintype.card V) ∧
      ∃ Pi : Fin s → Finpartition (Finset.univ : Finset V),
        IsPairwiseCover G true Δ (1 + ε / 2) Pi ∧
          IsNeighborhoodCover G true (Δ / 2) (2 + ε) Pi := by
  classical
  have hcut : LocalCut G Δ ((1 + ε / 2) * Δ) ((⌈4 / ε⌉₊ + 3) * p) := by
    intro U
    obtain ⟨ℓ,c,hc,hsep⟩ := hG U (region G U) (region_sub G U)
    obtain ⟨S,hs,F,hF,hcov⟩ := via_batches hsep Δ ε hΔ hε hc
    exact ⟨S,balanced_back G hs,F,fun i => region_batch G (hF i),
      fun A hA ht => hcov A hA (region_tight G hA ht)⟩
  obtain ⟨s,hs,P,hr,ht⟩ := cuts_to_layers hΔ hcut
  obtain ⟨hp,hn⟩ := from_tight hΔ hr ht
  rw [show 2 * (1 + ε / 2) = 2 + ε by ring] at hn
  exact ⟨s,by simpa using hs,P,hp,hn⟩
