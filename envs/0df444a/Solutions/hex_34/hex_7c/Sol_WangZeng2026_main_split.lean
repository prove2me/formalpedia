-- Prove2me | solution 1 for WangZeng2026.main_split
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-19T06:38:49.676578+00:00
-- url     : https://prove2.me/submissions/9c03b21b-723e-4151-ba7f-e4aa97768b98

import Theorems.hex_81.hex_f5.Thm_WangZeng2026_extend_two
import Theorems.hex_d5.hex_58.Thm_WangZeng2026_closed_complement

/-! Wang and Zeng, arXiv:2612.24977, Theorem 1.
A step in the auxiliary relation represents a positive walk whose arc heads
lie in one proper closed set. We minimize the number of these steps. -/

open Finset Relation WangZeng2026

namespace DigraphSplit

variable {V : Type*}

private def Walk (R : V → V → Prop) (n : ℕ) (u v : V) : Prop :=
  ∃ x : ℕ → V, x 0 = u ∧ x n = v ∧ ∀ i < n, R (x i) (x (i+1))

section
variable {R : V → V → Prop} {n m : ℕ} {a b c : V}

private lemma append (p : Walk R n a b) (q : Walk R m b c) :
    Walk R (n + m) a c := by
  obtain ⟨x, x0, xn, hx⟩ := p
  obtain ⟨y, y0, ym, hy⟩ := q
  let z := fun i => if i < n then x i else y (i - n)
  have left (i) (hi : i ≤ n) : z i = x i := by
    rcases hi.eq_or_lt with rfl | h
    · simp [z, y0, xn]
    · simp [z, h]
  have right (i) (hi : n ≤ i) : z i = y (i-n) := if_neg (not_lt.mpr hi)
  refine ⟨z, (left 0 (by omega)).trans x0, ?_, ?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left, ym]
  intro i hi
  by_cases h : i < n
  · rw [left _ (by omega), left _ (by omega)]
    exact hx i h
  · rw [right _ (by omega), right _ (by omega),
        show i+1-n = (i-n)+1 by omega]
    exact hy _ (by omega)

private lemma one (p : R a b) : Walk R 1 a b := by
  refine ⟨fun i => if i = 0 then a else b, rfl, rfl, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  exact p

private lemma subwalk {x : ℕ → V} (h : ∀ i < n, R (x i) (x (i+1)))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : Walk R (j-i) (x i) (x j) := by
  refine ⟨fun d => x (i+d), rfl, by simp only [Nat.add_sub_of_le hij], ?_⟩
  intro d hd
  simp only [← Nat.add_assoc]
  exact h _ (by omega)

private def Loop (R : V → V → Prop) (n : ℕ) := 0 < n ∧ ∃ x, Walk R n x x

private lemma shortest [Finite V] [Nonempty V] (h : ∀ x, ∃ y, R x y) :
    ∃ t : ℕ, 0 < t ∧ ∃ x : ℕ → V, x t = x 0 ∧
      (∀ i < t, R (x i) (x (i+1))) ∧ ∀ m, Loop R m → t ≤ m := by
  classical
  choose f hf using h
  let y (i : ℕ) := f^[i] (Classical.arbitrary V)
  have step (i : ℕ) : R (y i) (y (i+1)) := by
    unfold y
    rw [Function.iterate_succ_apply']
    exact hf _
  have make (i j : ℕ) (hlt : i < j) (heq : y i = y j) : ∃ n, Loop R n := by
    have q := subwalk (n := j) (fun d _ => step d) hlt.le le_rfl
    rw [← heq] at q
    exact ⟨j-i, by omega, y i, q⟩
  have ex : ∃ n, Loop R n := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite y
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact make i j hlt heq
    · exact make j i hgt heq.symm
  obtain ⟨ht, a, x, h0, hx, hs⟩ := Nat.find_spec ex
  exact ⟨_, ht, x, hx.trans h0.symm, hs, fun _ h' => Nat.find_min' ex h'⟩

/-- Only three positions can be reached from position i in at most three steps
(counting the destination by its incoming segment). -/
private lemma shortcut {t i j : ℕ} {x : ℕ → V}
    (hx : x t = x 0) (hs : ∀ d < t, R (x d) (x (d+1)))
    (hm : ∀ m, Loop R m → t ≤ m) (hi : i < t) (hj : j < t)
    (p : Walk R n (x i) (x (j+1))) (hp : 0 < n) (hn : n ≤ 3) :
    (if i ≤ j then j else j+t) ≤ i+2 := by
  split
  next hij =>
    have q := subwalk hs (show j+1 ≤ t by omega) le_rfl
    rw [hx] at q
    have u := append (append p q) (subwalk hs (Nat.zero_le i) hi.le)
    have := hm _ ⟨by omega, x i, u⟩
    omega
  next hij =>
    have u := append p (subwalk hs (show j+1 ≤ i by omega) hi.le)
    have := hm _ ⟨by omega, x i, u⟩
    omega

end

variable [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D] {k : ℕ}

private def ClosedPiece (D : V → V → Prop) [DecidableRel D] (k : ℕ) (A : Finset V) : Prop :=
  (∃ z, z ∉ A) ∧ ∀ u ∉ A, outIn D u A ≤ k

private def Into (D : V → V → Prop) (A : Finset V) (x y : V) := D x y ∧ y ∈ A

private def Step (D : V → V → Prop) [DecidableRel D] (k : ℕ) (x y : V) : Prop :=
  ∃ A, ClosedPiece D k A ∧ TransGen (Into D A) x y

/-- A nonempty set supporting a walk of indefinite length. -/
private def Live (D : V → V → Prop) (Z : Finset V) : Prop :=
  Z.Nonempty ∧ ∀ u ∈ Z, ∃ v ∈ Z, D u v

private lemma incompatible (hk : 1 ≤ k) (hd : MinOutGE D univ (4*k))
    (hno : ¬ HasPartition D k 1) {Z H : Finset V}
    (hz : Live D Z) (hne : H.Nonempty) (hdis : Disjoint H Z) (he : MinOutGE D H k) :
    False := by
  have h1 : MinOutGE D Z 1 := by
    intro u hu
    obtain ⟨v, hv, huv⟩ := hz.2 u hu
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, huv⟩⟩
  have hd' : MinOutGE D univ (k+1-1) := by
    intro v hv
    exact le_trans (by omega) (hd v hv)
  obtain ⟨R, hR, hdis', hr, hb⟩ := extend_two D k 1 hk le_rfl hd' H Z hdis he h1
  obtain ⟨z, h⟩ := hz.1
  exact hno ⟨R, hne.mono hR, ⟨z, mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdis'.symm h⟩⟩,
    hr, hb⟩

private lemma outside (hk : 1 ≤ k) (hd : MinOutGE D univ (4*k))
    (hno : ¬ HasPartition D k 1) {Z A : Finset V}
    (hz : Live D Z) (ha : ClosedPiece D k A) : ∃ v ∈ Z, v ∉ A := by
  by_contra! h
  obtain ⟨w, hw⟩ := ha.1
  have hm := closed_complement D k (4*k) A ha.2 hd
  refine incompatible hk hd hno hz (H := univ \ A)
    ⟨w, mem_sdiff.mpr ⟨mem_univ _, hw⟩⟩ ?_ ?_
  · exact disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv).2 (h _ hv')
  · exact fun v hv => le_trans (by omega) (hm v hv)

omit [Fintype V] in
/-- Assign ranks in reverse order of deletion. Only the vertices outside S have
rank zero. At each vertex of S fewer than k arcs to S fail to increase rank. -/
private lemma ranks (S : Finset V)
    (h : ∀ H ⊆ S, H.Nonempty → ¬ MinOutGE D H k) :
    ∃ r : V → ℕ, (∀ v ∉ S, r v = 0) ∧ (∀ v ∈ S, 0 < r v ∧ r v ≤ S.card) ∧
      ∀ v ∈ S, outIn D v (S.filter fun w => r w ≤ r v) < k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, by simp⟩
    have low := h S (Subset.refl _) hs
    unfold MinOutGE at low
    push Not at low
    obtain ⟨u, hu, hlu⟩ := low
    have her := erase_ssubset hu
    obtain ⟨r, hr0, hr, hrk⟩ := ih (S.erase u) her
      (fun H hH => h H (hH.trans (erase_subset _ _)))
    let f := fun v => if v = u then S.card else r v
    have hcard := card_lt_card her
    refine ⟨f, ?_, ?_, ?_⟩
    · intro v hv
      have ne : v ≠ u := by rintro rfl; contradiction
      exact (if_neg ne).trans (hr0 v fun h' => hv (mem_of_mem_erase h'))
    · intro v hv
      by_cases he : v = u
      · simp [f, he, card_pos.mpr hs]
      · have hb := hr v (mem_erase.mpr ⟨he,hv⟩)
        simp only [f, if_neg he]
        omega
    · intro v hv
      by_cases he : v = u
      · subst v
        refine lt_of_le_of_lt (card_le_card ?_) hlu
        exact filter_subset_filter _ (filter_subset _ _)
      · have hv' := mem_erase.mpr ⟨he, hv⟩
        refine lt_of_le_of_lt (card_le_card ?_) (hrk v hv')
        apply filter_subset_filter
        intro w hw
        obtain ⟨hw, hwv⟩ := mem_filter.mp hw
        have hn : w ≠ u := by
          intro e
          have hrv := (hr v hv').2
          simp only [f, if_neg he, if_pos e] at hwv
          omega
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn, hw⟩, by simpa [f, he, hn] using hwv⟩

section Forest

variable {G : V → V → Prop} {W Z : Finset V} {r : V → ℕ}

omit [Fintype V] in
/-- Follow the earliest available predecessor. No vertex of W has arcs of G
to two different heads of this path (Wang and Zeng, Lemma 5). -/
private lemma sparse_path
    (forward : ∀ u v, G u v → v ∉ Z → r u < r v)
    (parent : ∀ v ∈ W, v ∉ Z → ∃ u ∈ W, G u v)
    (v : V) (hv : v ∈ W) (hn : v ∉ Z) :
    ∃ c ∈ Z, ∃ T : Finset V, TransGen (Into G T) c v ∧
      (∀ y ∈ T, y ∉ Z ∧ r y ≤ r v) ∧
      ∀ w ∈ W, ∀ a ∈ T, ∀ b ∈ T, G w a → G w b → a = b := by
  classical
  induction v using (measure r).wf.induction with
  | h v ih =>
    obtain ⟨p, hp, hpv⟩ := parent v hv hn
    obtain ⟨u, hu', hmin⟩ :=
      (W.filter (fun z => G z v)).exists_min_image r ⟨p, mem_filter.mpr ⟨hp, hpv⟩⟩
    obtain ⟨hu, huv⟩ := mem_filter.mp hu'
    have hlt := forward u v huv hn
    by_cases hz : u ∈ Z
    · refine ⟨u, hz, {v}, .single ⟨huv, mem_singleton_self v⟩, ?_, ?_⟩
      · simpa using hn
      · simp
    obtain ⟨c, hc, T, path, bounds, sparse⟩ := ih u hlt hu hz
    have old : TransGen (Into G (insert v T)) c u :=
      TransGen.mono (fun _ _ h' => ⟨h'.1, mem_insert_of_mem h'.2⟩) _ _ path
    refine ⟨c, hc, insert v T, .tail old ⟨huv, mem_insert_self _ _⟩, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨hn, le_rfl⟩
      · exact ⟨(bounds y hy).1, (bounds y hy).2.trans hlt.le⟩
    · intro w hw a ha b hb ha' hb'
      have excl (h : G w v) (y) (hy : y ∈ T) (hwy : G w y) : False := by
        have hmin' := hmin w (mem_filter.mpr ⟨hw, h⟩)
        have hlt' := forward w y hwy (bounds y hy).1
        exact (not_lt.mpr ((bounds y hy).2.trans hmin')) hlt'
      rcases mem_insert.mp ha with h | h <;> rcases mem_insert.mp hb with g | g
      · exact h.trans g.symm
      · exact (excl (h ▸ ha') b g hb').elim
      · exact (excl (g ▸ hb') a h ha').elim
      · exact sparse w hw a h b g ha' hb'

/-- The deletion order gives a subgraph on W containing Z. At most k-1 arcs
per tail are lost, and each other vertex lies one auxiliary step from Z. -/
private lemma forest (hk : 1 ≤ k)
    (deg : ∀ H ⊆ univ \ Z, H.Nonempty → ¬ MinOutGE D H k) :
    ∃ (W : Finset V) (r : V → ℕ) (G : V → V → Prop),
      Z ⊆ W ∧
      (∀ v ∈ W, ∃ c ∈ Z, c = v ∨ Step D k c v) ∧
      (∀ u ∈ W, ∀ v, G u v → D u v ∧ v ∈ W ∧ (v ∈ Z ∨ r u < r v)) ∧
      ∀ u ∈ W, ∃ E : Finset V, E.card < k ∧ ∀ v, D u v → v ∉ E → G u v := by
  classical
  let S := univ \ Z
  obtain ⟨r, hr0, hr, hrk⟩ := ranks S deg
  let G := fun u v => D u v ∧ (v ∈ Z ∨ r u < r v)
  let W := univ.filter (fun v => ∃ c ∈ Z, ReflTransGen G c v)
  have root : Z ⊆ W := fun v hv =>
    mem_filter.mpr ⟨mem_univ _, v, hv, .refl⟩
  have move (u) (hu : u ∈ W) (v) (huv : G u v) : v ∈ W := by
    obtain ⟨_, c, hc, path⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_univ _, c, hc, path.tail huv⟩
  have parent (v) (hv : v ∈ W) (hn : v ∉ Z) : ∃ u ∈ W, G u v := by
    obtain ⟨_, c, hc, path⟩ := mem_filter.mp hv
    rcases (ReflTransGen.cases_tail_iff _ _ _).mp path with he | ⟨u, hcu, huv⟩
    · exact (hn (he.symm ▸ hc)).elim
    · exact ⟨u, mem_filter.mpr ⟨mem_univ _, c, hc, hcu⟩, huv⟩
  have loss (u : V) : ∃ E : Finset V, E.card < k ∧ ∀ v, D u v → v ∉ E → G u v := by
    let T := S.filter fun w => r w ≤ r u
    refine ⟨T.filter (D u), ?_, ?_⟩
    · by_cases hu : u ∈ S
      · exact hrk u hu
      · have empty : T = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro w hw
          obtain ⟨hw, hw'⟩ := mem_filter.mp hw
          exact (hr w hw).1.not_ge (hw'.trans (hr0 u hu).le)
        simpa [empty] using (show 0 < k from hk)
    · intro v huv hne
      refine ⟨huv, or_iff_not_imp_left.mpr fun hn => ?_⟩
      exact lt_of_not_ge fun hle => hne (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hn⟩, hle⟩, huv⟩)
  refine ⟨W, r, G, root, ?_, fun u hu v h => ⟨h.1, move u hu v h, h.2⟩, fun u _ => loss u⟩
  intro v hv
  by_cases hn : v ∈ Z
  · exact ⟨v, hn, .inl rfl⟩
  obtain ⟨c, hc, T, path, bounds, sparse⟩ :=
    sparse_path (r := r) (fun u v h hn' => h.2.resolve_left hn') parent v hv hn
  let A := (univ \ W) ∪ T
  refine ⟨c, hc, .inr ⟨A, ⟨⟨c, ?_⟩, ?_⟩, ?_⟩⟩
  · intro hm
    rcases mem_union.mp hm with hm | hm
    · exact (mem_sdiff.mp hm).2 (root hc)
    · exact (bounds c hm).1 hc
  · intro u hu
    have hw : u ∈ W := by
      by_contra hh
      exact hu (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, hh⟩))
    obtain ⟨E, hE, hG⟩ := loss u
    have thin : (T.filter (G u)).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      exact sparse u hw a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have sub : A.filter (D u) ⊆ E ∪ T.filter (G u) := by
      intro w hm
      obtain ⟨hw', hd⟩ := mem_filter.mp hm
      by_cases he : w ∈ E
      · exact mem_union_left _ he
      have g := hG w hd he
      refine mem_union_right _ (mem_filter.mpr ⟨?_, g⟩)
      exact (mem_union.mp hw').resolve_left fun h => (mem_sdiff.mp h).2 (move u hw w g)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
  · exact TransGen.mono (fun _ _ h => ⟨h.1.1, mem_union_right _ h.2⟩) _ _ path

end Forest

omit [Fintype V] in
/-- Trim a closed set to the vertices that can reach the endpoint y. Record
separately the heads that also occur on a walk starting from x. -/
private lemma trim {x y : V} (h : Step D k x y) :
    ∃ B P : Finset V, ClosedPiece D k B ∧
      (∀ u v, D u v → v ∈ B → Step D k u y) ∧
      P ⊆ B ∧ y ∈ P ∧ (∃ z ∈ P, D x z) ∧
      (∀ c ∈ P, Step D k x c) ∧ ∀ c ∈ P, c = y ∨ ∃ z ∈ P, D c z := by
  classical
  obtain ⟨A, ⟨⟨a, ha⟩, hA⟩, hxy⟩ := h
  let B := A.filter fun v => ReflTransGen (Into D A) v y
  let P := B.filter fun v => TransGen (Into D A) x v
  have ha' : a ∉ B := fun h' => ha (mem_filter.mp h').1
  have good : ClosedPiece D k A := ⟨⟨a, ha⟩, hA⟩
  have hy : y ∈ A := by
    obtain ⟨_, _, h'⟩ := TransGen.tail'_iff.mp hxy
    exact h'.2
  obtain ⟨z, hxz, hzy⟩ := TransGen.head'_iff.mp hxy
  refine ⟨B, P, ⟨⟨a, ha'⟩, ?_⟩, ?_, filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases h : u ∈ A
    · have hnil : B.filter (D u) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv, huv⟩ := mem_filter.mp hv
        obtain ⟨hv, hvy⟩ := mem_filter.mp hv
        exact hu (mem_filter.mpr ⟨h, .head ⟨huv, hv⟩ hvy⟩)
      simp [outIn, hnil]
    · exact (card_le_card (filter_subset_filter (D u) (filter_subset _ A))).trans (hA u h)
  · intro u v huv hv
    obtain ⟨hv, hvy⟩ := mem_filter.mp hv
    exact ⟨A, good, .head' ⟨huv, hv⟩ hvy⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy, .refl⟩, hxy⟩
  · exact ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨hxz.2, hzy⟩, .single hxz⟩, hxz.1⟩
  · exact fun _ hc => ⟨A, good, (mem_filter.mp hc).2⟩
  · intro c hc
    obtain ⟨hc, hxc⟩ := mem_filter.mp hc
    rcases ReflTransGen.cases_head_iff.mp (mem_filter.mp hc).2 with e | ⟨w, hcw, hwy⟩
    · exact .inl e
    · exact .inr ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨hcw.2, hwy⟩,
        hxc.tail hcw⟩, hcw.1⟩

/-- All the recorded heads together form a live set. -/
private lemma pieces [Nonempty V] (hk : 1 ≤ k) (hl : Loopless D)
    (hd : MinOutGE D univ (4*k)) :
    ∃ (t : ℕ) (x : ℕ → V) (B : ℕ → Finset V) (Z : Finset V),
      x t = x 0 ∧ (∀ i < t, Step D k (x i) (x (i+1))) ∧
      (∀ m, Loop (Step D k) m → t ≤ m) ∧
      (∀ i < t, ClosedPiece D k (B i)) ∧
      (∀ j < t, ∀ u v, D u v → v ∈ B j → Step D k u (x (j+1))) ∧
      Live D Z ∧ ∀ c ∈ Z, ∃ i < t, c ∈ B i ∧ Step D k (x i) c := by
  classical
  have hex (v : V) : ∃ w, Step D k v w := by
    have hpos : 0 < outIn D v univ := lt_of_lt_of_le (by omega) (hd v (mem_univ _))
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have hvw := (mem_filter.mp hw).2
    have ne : v ≠ w := fun e => hl v (e.symm ▸ hvw)
    refine ⟨w, {w}, ⟨⟨v, by simpa⟩, ?_⟩, .single ⟨hvw, mem_singleton_self _⟩⟩
    intro u _
    exact (card_le_card (filter_subset (D u) {w})).trans (by simpa using hk)
  obtain ⟨t, ht, x, hx, hs, hm⟩ := shortest hex
  choose! B P piece using fun i hi => trim (hs i hi)
  let Z := (range t).biUnion P
  have inside (i) (hi : i < t) : P i ⊆ Z :=
    fun _ h => mem_biUnion.mpr ⟨i, mem_range.mpr hi, h⟩
  have go (i) (hi : i < t) : ∃ z ∈ Z, D (x i) z := by
    obtain ⟨z, hz, he⟩ := (piece i hi).2.2.2.2.1
    exact ⟨z, inside i hi hz, he⟩
  refine ⟨t, x, B, Z, hx, hs, hm, fun i hi => (piece i hi).1,
    fun j hj => (piece j hj).2.1, ⟨⟨x 1, inside 0 ht (piece 0 ht).2.2.2.1⟩, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    have h := mem_range.mp hi
    rcases (piece i h).2.2.2.2.2.2 v hvi with e | ⟨z, hz, hvz⟩
    · rw [e]
      rcases (show i + 1 ≤ t by omega).eq_or_lt with he | hlt
      · rw [he, hx]
        exact go 0 ht
      · exact go (i+1) hlt
    · exact ⟨z, inside i h hz, hvz⟩
  · intro c hc
    obtain ⟨i, hi, hci⟩ := mem_biUnion.mp hc
    have h := mem_range.mp hi
    exact ⟨i, h, (piece i h).2.2.1 hci, (piece i h).2.2.2.2.2.1 c hci⟩

/-- For a fixed starting position, the number of possible incoming segments
after a shortcut is at most three, including across the end of the walk. -/
private lemma three (i t : ℕ) (hi : i < t) :
    ((range t).filter fun j => (if i ≤ j then j else j+t) ≤ i+2).card ≤ 3 := by
  let f (j : ℕ) := if i ≤ j then j else j+t
  have bound : (Icc i (i+2)).card ≤ 3 := by rw [Nat.card_Icc]; omega
  refine le_trans (card_le_card_of_injOn f ?_ ?_) bound
  · intro j hj
    obtain ⟨_, hj'⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨by unfold f; split <;> omega, hj'⟩
  · intro a ha b hb he
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    unfold f at he
    split_ifs at he <;> omega

/-- Each outgoing arc entering a closed piece from outside pays for one
of the at most three possible destinations in the shortcut lemma. -/
private lemma safe {t : ℕ} {x : ℕ → V} {B : ℕ → Finset V}
    (hx : x t = x 0) (hs : ∀ i < t, Step D k (x i) (x (i+1)))
    (hm : ∀ m, Loop (Step D k) m → t ≤ m)
    (hc : ∀ i < t, ClosedPiece D k (B i))
    (enter : ∀ j < t, ∀ u v, D u v → v ∈ B j → Step D k u (x (j+1)))
    (hd : MinOutGE D univ (4*k)) {u c : V} {i : ℕ} (hi : i < t)
    (hxc : Step D k (x i) c) (hcu : c = u ∨ Step D k c u)
    {E : Finset V} (he : E.card < k) :
    ∃ v, D u v ∧ v ∉ E ∧ ∀ j < t, u ∉ B j → v ∉ B j := by
  classical
  let J := (range t).filter fun j => (if i ≤ j then j else j+t) ≤ i+2
  let F (j : ℕ) := if u ∈ B j then (∅ : Finset V) else (B j).filter (D u)
  have fbound (j) (hj : j ∈ J) : (F j).card ≤ k := by
    unfold F
    split
    · simp
    next hu => exact (hc j (mem_range.mp (mem_filter.mp hj).1)).2 u hu
  have small : (J.biUnion F).card ≤ 3*k := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul J (fun j => (F j).card) k fbound).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (three i t hi)
  have some : ¬ univ.filter (D u) ⊆ E ∪ J.biUnion F := by
    intro h
    have hle := (hd u (mem_univ _)).trans ((card_le_card h).trans (card_union_le _ _))
    omega
  obtain ⟨v, hv, hnot⟩ := not_subset.mp some
  have huv := (mem_filter.mp hv).2
  refine ⟨v, huv, fun h => hnot (mem_union_left _ h), ?_⟩
  intro j hj hu hvj
  have last := enter j hj u v huv hvj
  have hj' : j ∈ J := by
    refine mem_filter.mpr ⟨mem_range.mpr hj, ?_⟩
    rcases hcu with e | step
    · subst c
      exact shortcut hx hs hm hi hj (append (one hxc) (one last)) (by decide) (by decide)
    · exact shortcut hx hs hm hi hj
        (append (append (one hxc) (one step)) (one last)) (by decide) (by decide)
  apply hnot
  refine mem_union_right _ (mem_biUnion.mpr ⟨j, hj', ?_⟩)
  simpa only [F, if_neg hu] using (mem_filter.mpr ⟨hvj, huv⟩ : v ∈ (B j).filter (D u))

/-- Successively discard the closed pieces. A safe successor can never enter
one of them from outside. This replaces extracting a cycle of selected arcs. -/
private lemma discard {W : Finset V} {G : V → V → Prop} {B : ℕ → Finset V} {t : ℕ}
    (hk : 1 ≤ k) (hd : MinOutGE D univ (4*k)) (hno : ¬ HasPartition D k 1)
    (hc : ∀ j < t, ClosedPiece D k (B j)) (hw : W.Nonempty)
    (next : ∀ u ∈ W, ∃ v ∈ W, G u v ∧ D u v ∧ ∀ j < t, u ∉ B j → v ∉ B j)
    (I : Finset ℕ) (hi : I ⊆ range t) :
    ∃ Y : Finset V, Y.Nonempty ∧ Y ⊆ W ∧ (∀ j ∈ I, ∀ v ∈ Y, v ∉ B j) ∧
      ∀ u ∈ Y, ∃ v ∈ Y, G u v ∧ D u v ∧ ∀ j < t, u ∉ B j → v ∉ B j := by
  induction I using Finset.induction_on with
  | empty => exact ⟨W, hw, Subset.refl _, by simp, next⟩
  | @insert j I _ ih =>
    obtain ⟨Y, hy, ys, avoid, succ⟩ := ih ((subset_insert j I).trans hi)
    have live : Live D Y := by
      refine ⟨hy, ?_⟩
      intro u hu
      obtain ⟨v, hv, _, huv, _⟩ := succ u hu
      exact ⟨v, hv, huv⟩
    have hj := mem_range.mp (hi (mem_insert_self _ _))
    obtain ⟨v, hv, hn⟩ := outside hk hd hno live (hc j hj)
    refine ⟨Y \ B j, ⟨v, mem_sdiff.mpr ⟨hv, hn⟩⟩, (sdiff_subset).trans ys, ?_, ?_⟩
    · intro l hl z hz
      rcases mem_insert.mp hl with rfl | hl
      · exact (mem_sdiff.mp hz).2
      · exact avoid l hl z (mem_sdiff.mp hz).1
    · intro u hu
      obtain ⟨hu, hn⟩ := mem_sdiff.mp hu
      obtain ⟨w, hw', hG, hD, h⟩ := succ u hu
      exact ⟨w, mem_sdiff.mpr ⟨hw', h j hj hn⟩, hG, hD, h⟩

end DigraphSplit

open DigraphSplit

theorem solution {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (k : ℕ) (hk : 1 ≤ k) (hl : Loopless D)
    (hd : MinOutGE D univ (4 * k)) : HasPartition D k 1 := by
  classical
  by_contra hno
  obtain ⟨t, x, B, Z, hx, hs, hm, hc, enter, hz, cover⟩ := pieces hk hl hd
  have deg : ∀ H ⊆ univ \ Z, H.Nonempty → ¬ MinOutGE D H k := by
    intro H hsub hn he
    exact incompatible hk hd hno hz hn
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hsub h)).2 h') he
  obtain ⟨W, r, G, roots, jump, up, loss⟩ := forest hk deg
  have next (u) (hu : u ∈ W) :
      ∃ v ∈ W, G u v ∧ D u v ∧ ∀ j < t, u ∉ B j → v ∉ B j := by
    obtain ⟨c, hcz, step⟩ := jump u hu
    obtain ⟨i, hi, _, hxc⟩ := cover c hcz
    obtain ⟨E, he, keep⟩ := loss u hu
    obtain ⟨v, huv, hv, h⟩ := safe hx hs hm hc enter hd hi hxc step he
    have g := keep v huv hv
    exact ⟨v, (up u hu v g).2.1, g, huv, h⟩
  obtain ⟨Y, hy, ys, avoid, succ⟩ :=
    discard hk hd hno hc (hz.1.mono roots) next (range t) (Subset.refl _)
  obtain ⟨u, hu, hmax⟩ := Y.exists_max_image r hy
  obtain ⟨v, hv, hg, _⟩ := succ u hu
  have hZ := (up u (ys hu) v hg).2.2.resolve_right (not_lt.mpr (hmax v hv))
  obtain ⟨i, hi, hvi, _⟩ := cover v hZ
  exact avoid i (mem_range.mpr hi) v hv hvi
