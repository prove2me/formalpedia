-- Prove2me | solution 1 for SupportDagIndex.nonempty_support_reachability
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T22:17:15.549442+00:00
-- url     : https://prove2.me/submissions/9a1fae66-cd3a-45af-91da-a4dfbac6bda7

import Definitions.hex_1a.hex_5c.Def_Def_SupportDagIndex
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange


namespace SupportDagIndex

private theorem edge_topo_lt {n s : ℕ} (g : Dag n s) {v w : Fin s}
    (h : child g v w) : g.topo v < g.topo w := by
  rcases h with h | h
  · exact g.left_increases v w h
  · exact g.right_increases v w h

private theorem path_topo_le {n s : ℕ} (g : Dag n s) {v w : Fin s}
    (h : Relation.ReflTransGen (child g) v w) : g.topo v ≤ g.topo w := by
  induction h with
  | refl => exact le_rfl
  | tail _ edge ih => exact ih.trans (Nat.le_of_lt (edge_topo_lt g edge))

private theorem heavy_edge {n s : ℕ} (g : Dag n s) {v w : Fin s}
    (h : heavy g v = some w) : child g v w := by
  unfold heavy at h
  cases hl : g.left v with
  | none => simp [hl] at h
  | some l =>
    cases hr : g.right v with
    | none => simp [hl, hr] at h
    | some r =>
      simp only [hl, hr] at h
      split at h
      · cases h; exact Or.inl hl
      · cases h; exact Or.inr hr

private theorem heavyIter_path {n s : ℕ} (g : Dag n s)
    (t : ℕ) (v w : Fin s) (h : heavyIter g t (some v) = some w) :
    Relation.ReflTransGen (child g) v w := by
  induction t generalizing w with
  | zero =>
      simp [heavyIter] at h
      subst w
      exact .refl
  | succ t ih =>
      simp only [heavyIter] at h
      cases hi : heavyIter g t (some v) with
      | none => simp [hi] at h
      | some u =>
          have huv := ih u hi
          simp only [hi, Option.bind_some] at h
          exact huv.tail (heavy_edge g h)

/-- Supported descendants of a common vertex lie on a single child path. -/
def SupportedComparable {n s : ℕ} (g : Dag n s) (x : Fin n) : Prop :=
  ∀ v a b : Fin s,
    Relation.ReflTransGen (child g) v a →
    Relation.ReflTransGen (child g) v b →
    x ∈ g.support a → x ∈ g.support b →
    Relation.ReflTransGen (child g) a b ∨ Relation.ReflTransGen (child g) b a

private theorem scanStep_preserves_target {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) (state : Fin s × ℕ) (k : Fin (Levels s))
    (hcomp : SupportedComparable g x) (ht : x ∈ g.support target)
    (hpath : Relation.ReflTransGen (child g) state.1 target) :
    Relation.ReflTransGen (child g) ((scanStep g j x target state k).1) target := by
  cases hj : j.jump state.1 k with
  | none => simpa only [scanStep, hj] using hpath
  | some w =>
    cases he : eligible g x target w with
    | false => simpa only [scanStep, hj, he, Bool.false_eq_true, ↓reduceIte] using hpath
    | true =>
      have hbits : x ∈ g.support w ∧ g.topo w ≤ g.topo target := by
        simpa [eligible] using he
      have hiter : heavyIter g (2 ^ k.val) (some state.1) = some w := by
        rw [← j.correct]
        exact hj
      have hwalk : Relation.ReflTransGen (child g) state.1 w := heavyIter_path g _ _ _ hiter
      simp only [scanStep, hj, he, ↓reduceIte]
      rcases hcomp state.1 w target hwalk hpath hbits.1 ht with hwt | htw
      · exact hwt
      · have htopo := path_topo_le g htw
        have heq : w = target := g.topo_injective (Nat.le_antisymm hbits.2 htopo)
        subst w
        exact .refl

theorem scan_preserves_target {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target v : Fin s) (tests : ℕ)
    (hcomp : SupportedComparable g x) (ht : x ∈ g.support target)
    (hpath : Relation.ReflTransGen (child g) v target) :
    Relation.ReflTransGen (child g) (scan g j x target v tests).1 target := by
  have hfold : ∀ (ks : List (Fin (Levels s))) (state : Fin s × ℕ),
      Relation.ReflTransGen (child g) state.1 target →
      Relation.ReflTransGen (child g)
        ((ks.foldl (scanStep g j x target) state).1) target := by
    intro ks
    induction ks with
    | nil => intro state h; exact h
    | cons k ks ih =>
        intro state h
        simp only [List.foldl_cons]
        exact ih _ (scanStep_preserves_target g j x target state k hcomp ht h)
  exact hfold _ (v, tests) hpath

end SupportDagIndex



namespace SupportDagIndex

/-- A point of the parent support can belong to at most one of its children. -/
theorem child_support_membership_unique {n s : ℕ} (g : Dag n s)
    (v l r : Fin s) (x : Fin n)
    (hl : g.left v = some l) (hr : g.right v = some r)
    (hx : x ∈ g.support l) (hy : x ∈ g.support r) : False := by
  have hchildren := g.child_supports v l r hl hr
  have hdisj : Disjoint (g.support l) (g.support r) := hchildren.2
  exact (Finset.disjoint_left.mp hdisj) hx hy

  
/-- Supports of direct children are included in the parent support. -/
theorem child_support_subset {n s : ℕ} (g : Dag n s) (v w : Fin s)
    (h : child g v w) : g.support w ⊆ g.support v := by
  rcases h with hl | hr
  · cases hh : g.right v with
    | none =>
      have hb := g.binary v
      simp [hl, hh] at hb
    | some r =>
      have hcs := g.child_supports v w r hl hh
      intro x hx
      rw [hcs.1]
      simp [hx]
  · cases hh : g.left v with
    | none =>
      have hb := g.binary v
      simp [hh, hr] at hb
    | some l =>
      have hcs := g.child_supports v l w hh hr
      intro x hx
      rw [hcs.1]
      simp [hx]

/-- Support membership propagates backwards along every child path. -/
theorem reachable_support_subset {n s : ℕ} (g : Dag n s)
    {v w : Fin s} (h : Relation.ReflTransGen (child g) v w) :
    g.support w ⊆ g.support v := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail hab hbc ih =>
    exact (child_support_subset g _ _ hbc).trans ih
  
/-- Two children carrying the same support element must be the same child. -/
theorem same_supported_child {n s : ℕ} (g : Dag n s)
    (v l r : Fin s) (x : Fin n)
    (hl : child g v l) (hr : child g v r)
    (hx : x ∈ g.support l) (hy : x ∈ g.support r) : l = r := by
  rcases hl with hll | hlr
  · rcases hr with hrl | hrr
    · exact Option.some.inj (hll.symm.trans hrl)
    · exact False.elim (child_support_membership_unique g v l r x hll hrr hx hy)
  · rcases hr with hrl | hrr
    · exact False.elim (child_support_membership_unique g v r l x hrl hlr hy hx)
    · exact Option.some.inj (hlr.symm.trans hrr)

/-- Descendants carrying a common support element lie on one branch. -/
theorem supported_descendants_comparable {n s : ℕ} (g : Dag n s)
    (x : Fin n) {v a : Fin s}
    (hva : Relation.ReflTransGen (child g) v a) :
    ∀ {b : Fin s}, Relation.ReflTransGen (child g) v b →
      x ∈ g.support a → x ∈ g.support b →
      Relation.ReflTransGen (child g) a b ∨
        Relation.ReflTransGen (child g) b a := by
  induction hva using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro b hvb _ _
    exact Or.inl hvb
  | head hvc hca ih =>
    intro b hvb hxa hxb
    rcases Relation.ReflTransGen.cases_head hvb with hroot | ⟨d, hvd, hdb⟩
    · subst b
      exact Or.inr (hca.head hvc)
    · have hxc : x ∈ g.support _ :=
        (reachable_support_subset g hca) hxa
      have hxd : x ∈ g.support d :=
        (reachable_support_subset g hdb) hxb
      have hcd := same_supported_child g _ _ _ x hvc hvd hxc hxd
      subst d
      exact ih hdb hxa hxb


/-- Every child edge lies no later than any of its descendants. -/
theorem reachable_topo_le {n s : ℕ} (g : Dag n s)
    {v w : Fin s} (h : Relation.ReflTransGen (child g) v w) :
    g.topo v ≤ g.topo w := by
  induction h with
  | refl => exact le_rfl
  | tail hab hedge ih =>
    rcases hedge with hl | hr
    · exact ih.trans (Nat.le_of_lt (g.left_increases _ _ hl))
    · exact ih.trans (Nat.le_of_lt (g.right_increases _ _ hr))

/-- At a non-target node on a target path, the selector chooses its unique
support-carrying child, which still reaches the target. -/
theorem nextEligible_preserves_target {n s : ℕ} (g : Dag n s)
    (x : Fin n) (target v : Fin s) (ht : x ∈ g.support target)
    (hpath : Relation.ReflTransGen (child g) v target) (hne : v ≠ target) :
    ∃ u, nextEligible g x target v = some u ∧
      Relation.ReflTransGen (child g) u target := by
  rcases Relation.ReflTransGen.cases_head hpath with heq | ⟨c, hvc, hct⟩
  · exact False.elim (hne heq)
  · have hxc : x ∈ g.support c := (reachable_support_subset g hct) ht
    have htop : g.topo c ≤ g.topo target := reachable_topo_le g hct
    have hcelig : eligible g x target c = true := by
      simp [eligible, hxc, htop]
    rcases hvc with hlc | hrc
    · cases hr : g.right v with
      | none =>
        have hb := g.binary v
        simp [hlc, hr] at hb
      | some r =>
        refine ⟨c, ?_, hct⟩
        simp [nextEligible, hlc, hr, hcelig]
    · cases hl : g.left v with
      | none =>
        have hb := g.binary v
        simp [hl, hrc] at hb
      | some l =>
        have hnot : eligible g x target l = false := by
          cases he : eligible g x target l with
          | false => rfl
          | true =>
            have hparts : x ∈ g.support l ∧ g.topo l ≤ g.topo target := by
              simpa [eligible] using he
            exact False.elim
              (child_support_membership_unique g v l c x hl hrc hparts.1 hxc)
        refine ⟨c, ?_, hct⟩
        simp [nextEligible, hl, hrc, hnot, hcelig]
/-- The selector only returns an eligible direct child. -/
theorem nextEligible_sound {n s : ℕ} (g : Dag n s) (x : Fin n)
    (target v u : Fin s) (h : nextEligible g x target v = some u) :
    child g v u ∧ eligible g x target u = true := by
  unfold nextEligible at h
  cases hl : g.left v with
  | none => simp [hl] at h
  | some l =>
    cases hr : g.right v with
    | none => simp [hl, hr] at h
    | some r =>
      by_cases hleft : eligible g x target l = true
      · simp [hl, hr, hleft] at h
        subst u
        exact ⟨Or.inl hl, hleft⟩
      · by_cases hright : eligible g x target r = true
        · simp [hl, hr, hleft, hright] at h
          subst u
          exact ⟨Or.inr hr, hright⟩
        · simp [hl, hr, hleft, hright] at h

/-- Eligibility never selects a vertex after the target in topological order. -/
theorem eligible_topo_le {n s : ℕ} (g : Dag n s) (x : Fin n)
    (target v : Fin s) (h : eligible g x target v = true) :
    g.topo v ≤ g.topo target := by
  simp [eligible] at h
  exact h.2

/-- Every child edge strictly increases topological order. -/
theorem child_topo_lt {n s : ℕ} (g : Dag n s) (v w : Fin s)
    (h : child g v w) : g.topo v < g.topo w := by
  rcases h with hl | hr
  · exact g.left_increases v w hl
  · exact g.right_increases v w hr

  
/-- Each successful heavy step is an edge of the original child relation. -/
theorem heavy_sound {n s : ℕ} (g : Dag n s) (v u : Fin s)
    (h : heavy g v = some u) : child g v u := by
  unfold heavy at h
  cases hl : g.left v with
  | none => simp [hl] at h
  | some l =>
    cases hr : g.right v with
    | none => simp [hl, hr] at h
    | some r =>
      by_cases hc : (g.support l).card ≥ (g.support r).card
      · simp [hl, hr, hc] at h
        cases h
        exact Or.inl hl
      · simp [hl, hr, hc] at h
        cases h
        exact Or.inr hr

/-- Heavy binary-lifting steps compose to an original child path. -/
theorem heavyIter_reachable {n s : ℕ} (g : Dag n s) :
    ∀ (t : ℕ) (v u : Fin s),
      heavyIter g t (some v) = some u →
      Relation.ReflTransGen (child g) v u := by
  intro t
  induction t with
  | zero =>
    intro v u h
    simp [heavyIter] at h
    cases h
    exact Relation.ReflTransGen.refl
  | succ t ih =>
    intro v u h
    simp only [heavyIter] at h
    cases hm : heavyIter g t (some v) with
    | none => simp [hm] at h
    | some w =>
      simp [hm] at h
      have hprev := ih v w hm
      have hedge := heavy_sound g w u h
      exact Relation.ReflTransGen.trans hprev
        (Relation.ReflTransGen.single hedge)
  
/-- A scan step either stays put or follows a valid heavy path. -/
theorem scanStep_reachable {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) (state : Fin s × ℕ)
    (k : Fin (Levels s)) :
    Relation.ReflTransGen (child g) state.1
      (scanStep g j x target state k).1 := by
  unfold scanStep
  cases hj : j.jump state.1 k with
  | none => simp [Relation.ReflTransGen.refl]
  | some w =>
    by_cases he : eligible g x target w = true
    · simp [he]
      apply heavyIter_reachable
      rw [← j.correct state.1 k]
      exact hj
    · simp [he, Relation.ReflTransGen.refl]

/-- Scanning never leaves the child-reachable component of its starting vertex. -/
theorem scan_reachable {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target v : Fin s) (tests : ℕ) :
    Relation.ReflTransGen (child g) v
      (scan g j x target v tests).1 := by
  change Relation.ReflTransGen (child g) v
    (((List.finRange (Levels s)).reverse).foldl
      (scanStep g j x target) (v, tests)).1
  have hfold : ∀ (ks : List (Fin (Levels s))) (v : Fin s) (tests : ℕ),
      Relation.ReflTransGen (child g) v
        (ks.foldl (scanStep g j x target) (v, tests)).1 := by
    intro ks
    induction ks with
    | nil =>
      intro v tests
      simp [List.foldl]
      exact Relation.ReflTransGen.refl
    | cons k ks ih =>
      intro v tests
      simp only [List.foldl_cons]
      cases hs : scanStep g j x target (v, tests) k with
      | mk w tests' =>
        have hstep := scanStep_reachable g j x target (v, tests) k
        have htail := ih w tests'
        rw [hs] at hstep
        exact Relation.ReflTransGen.trans hstep htail
  exact hfold _ v tests

/-- The support-disjointness invariant supplies the scan module's contract. -/
theorem supportedComparable_of_dag {n s : ℕ} (g : Dag n s) (x : Fin n) :
    SupportedComparable g x := by
  intro v a b hva hvb hxa hxb
  exact supported_descendants_comparable g x hva hvb hxa hxb
end SupportDagIndex



namespace SupportDagIndex

/-- A non-heavy child of a binary, disjoint-support gate has at most half
of its parent's support. This remains true when a gate has shared descendants. -/
theorem light_child_halves {n s : ℕ} (g : Dag n s) (v w : Fin s)
    (hw : child g v w) (hn : heavy g v ≠ some w) :
    2 * (g.support w).card ≤ (g.support v).card := by
  cases hl : g.left v with
  | none =>
      have hr : g.right v = none := by
        cases hr : g.right v with
        | none => rfl
        | some r => have hb := g.binary v; simp [hl, hr] at hb
      simp [child, hl, hr] at hw
  | some l =>
      cases hr : g.right v with
      | none =>
          have hb := g.binary v
          simp [hl, hr] at hb
      | some r =>
          obtain ⟨hunion, hdisj⟩ := g.child_supports v l r hl hr
          have hcard : (g.support v).card = (g.support l).card + (g.support r).card := by
            rw [hunion, Finset.card_union_of_disjoint hdisj]
          rcases hw with hleft | hright
          · have hw' : l = w := Option.some.inj (hl.symm.trans hleft)
            subst w
            have hgt : ¬ (g.support l).card ≥ (g.support r).card := by
              intro hle
              apply hn
              simp [heavy, hl, hr, hle]
            omega
          · have hw' : r = w := Option.some.inj (hr.symm.trans hright)
            subst w
            have hge : (g.support l).card ≥ (g.support r).card := by
              by_contra hlt
              apply hn
              simp [heavy, hl, hr, hlt]
            omega

/-- A light transition preserves the strict power-of-two fuel invariant. -/
theorem light_fuel_decreases (fuel parent child : ℕ)
    (hhalf : 2 * child ≤ parent) (hbound : parent < 2 ^ (fuel + 1)) :
    child < 2 ^ fuel := by
  rw [Nat.pow_succ] at hbound
  omega

/-- The advertised initial fuel exceeds the logarithm of every support. -/
theorem initial_fuel_bound (n : ℕ) :
    n < 2 ^ (Nat.log2 (n + 1) + 2) := by
  have h : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  have hp : 0 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.pow_pos (by omega)
  change n < 2 ^ ((Nat.log2 (n + 1) + 1) + 1)
  rw [Nat.pow_succ]
  omega

end SupportDagIndex



namespace SupportDagIndex

/-- After the binary-lifting scan, its endpoint cannot take another eligible
heavy edge. The separate binary-lifting lemma establishes this property. -/
def ScanSaturated {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) : Prop :=
  ∀ v tests u, heavy g (scan g j x target v tests).1 = some u →
    eligible g x target u ≠ true

/-- If a supported target is still ahead, the selector takes an eligible edge
on a path to it. This is supplied by support disjointness and reachability. -/
def TargetContinuable {n s : ℕ} (g : Dag n s)
    (x : Fin n) (target : Fin s) : Prop :=
  ∀ v, Relation.ReflTransGen (child g) v target → v ≠ target →
    ∃ u, nextEligible g x target v = some u ∧ child g v u ∧
      eligible g x target u = true ∧ Relation.ReflTransGen (child g) u target

theorem walk_complete_of_saturated {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s)
    (ht : x ∈ g.support target) (hcomp : SupportedComparable g x)
    (hsub : ∀ {v w : Fin s}, Relation.ReflTransGen (child g) v w →
      g.support w ⊆ g.support v)
    (hscan : ∀ v tests, Relation.ReflTransGen (child g) v
      (scan g j x target v tests).1)
    (hsat : ScanSaturated g j x target) (hnext : TargetContinuable g x target) :
    ∀ fuel v tests, Relation.ReflTransGen (child g) v target →
      (g.support v).card < 2 ^ fuel →
      (walk g j x target fuel v tests).1 = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro v tests hpath hbound
      have hx : x ∈ g.support v := (hsub hpath) ht
      have hp : 0 < (g.support v).card := Finset.card_pos.mpr ⟨x, hx⟩
      simp only [Nat.pow_zero] at hbound
      omega
  | succ fuel ih =>
      intro v tests hpath hbound
      by_cases hv : v = target
      · simp [walk, hv]
      · rw [walk]
        simp only [hv, ↓reduceIte]
        let scanned := scan g j x target v tests
        have hr : Relation.ReflTransGen (child g) v scanned.1 := hscan v tests
        have hp : Relation.ReflTransGen (child g) scanned.1 target :=
          scan_preserves_target g j x target v tests hcomp ht hpath
        have hc : (g.support scanned.1).card ≤ (g.support v).card :=
          Finset.card_le_card (hsub hr)
        change (if scanned.1 = target then (true, scanned.2) else
          match nextEligible g x target scanned.1 with
          | none => (false, scanned.2 + 4)
          | some u => walk g j x target fuel u (scanned.2 + 4)).1 = true
        by_cases hs : scanned.1 = target
        · simp [hs]
        · simp only [hs, ↓reduceIte]
          obtain ⟨u, hn, hedge, helig, hut⟩ := hnext scanned.1 hp hs
          have hlight : heavy g scanned.1 ≠ some u := by
            intro heq
            exact hsat v tests u heq helig
          have hhalf := light_child_halves g scanned.1 u hedge hlight
          have hbound' : (g.support scanned.1).card < 2 ^ (fuel + 1) := by
            omega
          have hu : (g.support u).card < 2 ^ fuel :=
            light_fuel_decreases fuel _ _ hhalf hbound'
          simp only [hn]
          exact ih u (scanned.2 + 4) hut hu

theorem query_complete_of_saturated {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (root target : Fin s)
    (ht : x ∈ g.support target) (hcomp : SupportedComparable g x)
    (hsub : ∀ {v w : Fin s}, Relation.ReflTransGen (child g) v w →
      g.support w ⊆ g.support v)
    (htopo : ∀ {v w : Fin s}, Relation.ReflTransGen (child g) v w →
      g.topo v ≤ g.topo w)
    (hscan : ∀ v tests, Relation.ReflTransGen (child g) v
      (scan g j x target v tests).1)
    (hsat : ScanSaturated g j x target) (hnext : TargetContinuable g x target)
    (hpath : Relation.ReflTransGen (child g) root target) :
    (query g j x root target).1 = true := by
  have hx : x ∈ g.support root := (hsub hpath) ht
  have he : eligible g x target root = true := by
    simp [eligible, hx, htopo hpath]
  have hcard : (g.support root).card ≤ n := by
    calc
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hb : (g.support root).card < 2 ^ (Nat.log2 (n + 1) + 2) :=
    lt_of_le_of_lt hcard (initial_fuel_bound n)
  unfold query
  simp only [he, ↓reduceIte]
  exact walk_complete_of_saturated g j x target ht hcomp hsub hscan hsat hnext
    (Nat.log2 (n + 1) + 2) root 2 hpath hb

end SupportDagIndex



namespace SupportDagIndex

private theorem scanStep_cost_le {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) (state : Fin s × ℕ) (k : Fin (Levels s)) :
    (scanStep g j x target state k).2 ≤ state.2 + 2 := by
  unfold scanStep
  split
  · simp
  · split <;> simp

theorem scan_cost_le {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target v : Fin s) (tests : ℕ) :
    (scan g j x target v tests).2 ≤ tests + 2 * Levels s := by
  unfold scan
  let step := scanStep g j x target
  have hstep : ∀ state k, (step state k).2 ≤ state.2 + 2 := by
    intro state k
    exact scanStep_cost_le g j x target state k
  have hfold : ∀ ks state, (List.foldl step state ks).2 ≤ state.2 + 2 * ks.length := by
    intro ks
    induction ks with
    | nil => intro state; simp
    | cons k ks ih =>
        intro state
        simp only [List.foldl_cons, List.length_cons]
        have hi := ih (step state k)
        have hk := hstep state k
        omega
  have := hfold ((List.finRange (Levels s)).reverse) (v, tests)
  simpa [step] using this

private theorem walk_cost_le {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) :
    ∀ fuel v tests, (walk g j x target fuel v tests).2 ≤
      tests + fuel * (2 * Levels s + 4) := by
  intro fuel
  induction fuel with
  | zero =>
      intro v tests
      simp [walk]
  | succ fuel ih =>
      intro v tests
      by_cases hroot : v = target
      · simp [walk, hroot]
      · rw [walk]
        simp only [hroot, ↓reduceIte]
        have hs := scan_cost_le g j x target v tests
        let scanned := scan g j x target v tests
        change (if scanned.1 = target then (true, scanned.2) else
          match nextEligible g x target scanned.1 with
          | none => (false, scanned.2 + 4)
          | some u => walk g j x target fuel u (scanned.2 + 4)).2 ≤ _
        simp only [Nat.succ_mul]
        have hscan : scanned.2 ≤ tests + 2 * Levels s := hs
        by_cases htarget : scanned.1 = target
        · simp only [htarget, if_true, Prod.snd]
          omega
        · simp only [htarget, if_false]
          cases hn : nextEligible g x target scanned.1 with
          | none =>
              simp only [hn, Prod.snd]
              omega
          | some u =>
              simp only [hn]
              have hw := ih u (scanned.2 + 4)
              simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add] at hw ⊢
              omega
theorem query_cost_le (n s : ℕ) (g : Dag n s) (j : JumpTable g)
    (root target : Fin s) (x : Fin n) :
    (query g j x root target).2 ≤
      2 + (Nat.log2 (n + 1) + 2) * (2 * Levels s + 4) := by
  unfold query
  split
  · exact walk_cost_le g j x target (Nat.log2 (n + 1) + 2) root 2
  · simp

end SupportDagIndex



namespace SupportDagIndex

private theorem heavy_is_child {n s : ℕ} (g : Dag n s) (v w : Fin s)
    (h : heavy g v = some w) : child g v w := by
  unfold heavy at h
  cases hl : g.left v with
  | none => simp [hl] at h
  | some l =>
    cases hr : g.right v with
    | none => simp [hl, hr] at h
    | some r =>
      simp only [hl, hr] at h
      split at h
      · cases h; exact Or.inl hl
      · cases h; exact Or.inr hr

private theorem sound_heavyIter_reachable {n s : ℕ} (g : Dag n s)
    (t : ℕ) (v w : Fin s) (h : heavyIter g t (some v) = some w) :
    Relation.ReflTransGen (child g) v w := by
  induction t generalizing w with
  | zero =>
      simp [heavyIter] at h
      subst w
      exact .refl
  | succ t ih =>
      simp only [heavyIter] at h
      cases hi : heavyIter g t (some v) with
      | none => simp [hi] at h
      | some u =>
          have huv := ih u hi
          simp only [hi, Option.bind_some] at h
          exact huv.tail (heavy_is_child g u w h)

private theorem sound_scanStep_reachable {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) (state : Fin s × ℕ) (k : Fin (Levels s)) :
    Relation.ReflTransGen (child g) state.1 ((scanStep g j x target state k).1) := by
  cases hj : j.jump state.1 k with
  | none =>
      simp only [scanStep, hj]
      exact .refl
  | some w =>
      cases he : eligible g x target w with
      | false =>
          simp only [scanStep, hj, he, Bool.false_eq_true, ↓reduceIte]
          exact .refl
      | true =>
          simp only [scanStep, hj, he, ↓reduceIte]
          apply sound_heavyIter_reachable g (2 ^ k.val) state.1 w
          rw [← j.correct]
          exact hj

private theorem fold_scan_reachable {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) (ks : List (Fin (Levels s))) (state : Fin s × ℕ) :
    Relation.ReflTransGen (child g) state.1
      ((ks.foldl (scanStep g j x target) state).1) := by
  induction ks generalizing state with
  | nil => exact .refl
  | cons k ks ih =>
      simp only [List.foldl_cons]
      exact (sound_scanStep_reachable g j x target state k).trans (ih _)

private theorem sound_scan_reachable {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target v : Fin s) (tests : ℕ) :
    Relation.ReflTransGen (child g) v (scan g j x target v tests).1 := by
  exact fold_scan_reachable g j x target _ (v, tests)

private theorem nextEligible_is_child {n s : ℕ} (g : Dag n s) (x : Fin n)
    (target v w : Fin s) (h : nextEligible g x target v = some w) : child g v w := by
  unfold nextEligible at h
  cases hl : g.left v with
  | none => simp [hl] at h
  | some l =>
    cases hr : g.right v with
    | none => simp [hl, hr] at h
    | some r =>
      simp only [hl, hr] at h
      split at h
      · cases h; exact Or.inl hl
      · split at h
        · cases h; exact Or.inr hr
        · simp at h

private theorem walk_sound {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) : ∀ fuel v tests,
    (walk g j x target fuel v tests).1 = true →
    Relation.ReflTransGen (child g) v target := by
  intro fuel
  induction fuel with
  | zero =>
      intro v tests h
      simp [walk] at h
      subst v
      exact .refl
  | succ fuel ih =>
      intro v tests h
      by_cases hv : v = target
      · subst v; exact .refl
      · rw [walk] at h
        simp only [hv, ↓reduceIte] at h
        let scanned := scan g j x target v tests
        have hscan : Relation.ReflTransGen (child g) v scanned.1 :=
          sound_scan_reachable g j x target v tests
        change (if scanned.1 = target then (true, scanned.2) else
          match nextEligible g x target scanned.1 with
          | none => (false, scanned.2 + 4)
          | some u => walk g j x target fuel u (scanned.2 + 4)).1 = true at h
        by_cases hs : scanned.1 = target
        · simpa [hs] using hscan
        · simp only [hs, ↓reduceIte] at h
          cases hn : nextEligible g x target scanned.1 with
          | none => simp [hn] at h
          | some u =>
              simp only [hn] at h
              exact (hscan.tail (nextEligible_is_child g x target scanned.1 u hn)).trans
                (ih u (scanned.2 + 4) h)

theorem query_sound (n s : ℕ) (g : Dag n s) (j : JumpTable g)
    (root target : Fin s) (x : Fin n)
    (h : (query g j x root target).1 = true) :
    Relation.ReflTransGen (child g) root target := by
  unfold query at h
  split at h
  · exact walk_sound g j x target _ _ _ h
  · simp at h

end SupportDagIndex



namespace SupportDagIndex

/-- The first k jump-table levels listed from largest to smallest, embedded in
an ambient table with L levels. -/
def descendingLevels (L k : ℕ) (hk : k ≤ L) : List (Fin L) :=
  (List.finRange k).reverse.map (Fin.castLE hk)

theorem descendingLevels_zero (L : ℕ) : descendingLevels L 0 (Nat.zero_le L) = [] := by
  simp [descendingLevels]

theorem descendingLevels_succ (L k : ℕ) (hk : k + 1 ≤ L) :
    descendingLevels L (k + 1) hk =
      (⟨k, by omega⟩ : Fin L) :: descendingLevels L k (by omega) := by
  unfold descendingLevels
  rw [List.finRange_succ_last]
  simp only [List.reverse_append, List.reverse_singleton, ← List.map_reverse,
    List.map_cons, List.map_map, List.singleton_append]
  congr 1

theorem descendingLevels_full (L : ℕ) :
    descendingLevels L L (Nat.le_refl L) = (List.finRange L).reverse := by
  simp [descendingLevels]

end SupportDagIndex



namespace SupportDagIndex

private theorem bound_heavy_is_child {n s : ℕ} (g : Dag n s) {v w : Fin s}
    (h : heavy g v = some w) : child g v w := by
  unfold heavy at h
  cases hl : g.left v with
  | none => simp [hl] at h
  | some l =>
    cases hr : g.right v with
    | none => simp [hl, hr] at h
    | some r =>
      simp only [hl, hr] at h
      split at h
      · cases h
        exact Or.inl hl
      · cases h
        exact Or.inr hr

theorem heavyIter_prefix_exists {n s : ℕ} (g : Dag n s) (v w : Fin s)
    {t i : ℕ} (h : heavyIter g t (some v) = some w) (hi : i ≤ t) :
    ∃ u, heavyIter g i (some v) = some u := by
  induction t generalizing i w with
  | zero =>
      have : i = 0 := by omega
      subst i
      simp only [heavyIter] at h ⊢
      exact ⟨v, rfl⟩
  | succ t ih =>
      by_cases hi' : i = t + 1
      · subst i
        exact ⟨w, h⟩
      · have hit : i ≤ t := by omega
        simp only [heavyIter] at h
        cases hp : heavyIter g t (some v) with
        | none => simp [hp] at h
        | some u =>
            have hu := ih u hp hit
            exact hu

private theorem heavy_edge_topo_lt {n s : ℕ} (g : Dag n s) {v w : Fin s}
    (h : heavy g v = some w) : g.topo v < g.topo w := by
  rcases bound_heavy_is_child g h with h | h
  · exact g.left_increases v w h
  · exact g.right_increases v w h

private theorem heavyIter_topo_strict {n s : ℕ} (g : Dag n s) (v w : Fin s)
    {t : ℕ} (h : heavyIter g (t + 1) (some v) = some w) :
    g.topo v < g.topo w := by
  induction t generalizing w with
  | zero =>
      exact heavy_edge_topo_lt g (by simpa [heavyIter] using h)
  | succ t ih =>
      change (heavyIter g (t + 1) (some v)).bind (heavy g) = some w at h
      cases hp : heavyIter g (t + 1) (some v) with
      | none => simp [hp] at h
      | some u =>
          have hlast : heavy g u = some w := by simpa [hp] using h
          exact (ih u hp).trans (heavy_edge_topo_lt g hlast)

private theorem bound_heavyIter_add {n s : ℕ} (g : Dag n s) (a b : ℕ)
    (x : Option (Fin s)) :
    heavyIter g (a + b) x =
      (heavyIter g a x).bind (fun v => heavyIter g b (some v)) := by
  induction b with
  | zero => simp [heavyIter]
  | succ b ih =>
      rw [Nat.add_succ, heavyIter]
      rw [ih]
      simp only [heavyIter]
      simp [Option.bind_assoc]

private noncomputable def pathNode {n s : ℕ} (g : Dag n s) (v : Fin s)
    (t : ℕ) (h : ∃ w, heavyIter g t (some v) = some w) (i : Fin (t + 1)) : Fin s :=
  Classical.choose (heavyIter_prefix_exists g v (Classical.choose h)
    (Classical.choose_spec h) (Nat.le_of_lt_succ i.isLt))

private theorem pathNode_spec {n s : ℕ} (g : Dag n s) (v : Fin s)
    (t : ℕ) (h : ∃ w, heavyIter g t (some v) = some w) (i : Fin (t + 1)) :
    heavyIter g i.val (some v) = some (pathNode g v t h i) :=
  Classical.choose_spec (heavyIter_prefix_exists g v (Classical.choose h)
    (Classical.choose_spec h) (Nat.le_of_lt_succ i.isLt))

private theorem pathNode_topo_strict {n s : ℕ} (g : Dag n s) (v : Fin s)
    (t : ℕ) (h : ∃ w, heavyIter g t (some v) = some w)
    (i j : Fin (t + 1)) (hij : i.val < j.val) :
    g.topo (pathNode g v t h i) < g.topo (pathNode g v t h j) := by
  let d := j.val - i.val
  have hd : i.val + d = j.val := by simp [d]; omega
  have hcompose := bound_heavyIter_add g i.val d (some v)
  rw [pathNode_spec g v t h i] at hcompose
  rw [hd] at hcompose
  rw [pathNode_spec g v t h j] at hcompose
  have hrun : heavyIter g d (some (pathNode g v t h i)) =
      some (pathNode g v t h j) := by
    simpa [Option.bind] using hcompose.symm
  have hdpos : 0 < d := by dsimp [d]; omega
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos) with ⟨d', hd'⟩
  rw [hd'] at hrun
  exact heavyIter_topo_strict g _ _ hrun

private theorem pathNode_injective {n s : ℕ} (g : Dag n s) (v : Fin s)
    (t : ℕ) (h : ∃ w, heavyIter g t (some v) = some w) :
    Function.Injective (pathNode g v t h) := by
  intro i j hij
  by_contra hne
  have hlt : i.val < j.val ∨ j.val < i.val := by omega
  rcases hlt with hlt | hlt
  · have htop := pathNode_topo_strict g v t h i j hlt
    rw [hij] at htop
    omega
  · have htop := pathNode_topo_strict g v t h j i hlt
    rw [hij] at htop
    omega

theorem heavyIter_length_lt {n s : ℕ} (g : Dag n s) (v w : Fin s) (t : ℕ)
    (h : heavyIter g t (some v) = some w) : t < s := by
  have hinj : Function.Injective (pathNode g v t ⟨w, h⟩) :=
    pathNode_injective g v t ⟨w, h⟩
  have hcard := Fintype.card_le_of_injective (pathNode g v t ⟨w, h⟩) hinj
  have hcards : t + 1 ≤ s := by simpa using hcard
  omega

theorem levels_bound (s : ℕ) : s < 2 ^ Levels s := by
  change s < 2 ^ (Nat.log2 (s + 1) + 1)
  have h : s + 1 < 2 ^ (Nat.log2 (s + 1) + 1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  omega

theorem heavyIter_high_level_none {n s : ℕ} (g : Dag n s) (v : Fin s) :
    heavyIter g (2 ^ Levels s) (some v) = none := by
  cases hiter : heavyIter g (2 ^ Levels s) (some v) with
  | none => rfl
  | some w =>
      have hlt := heavyIter_length_lt g v w (2 ^ Levels s) hiter
      have hbound := levels_bound s
      omega


end SupportDagIndex




namespace SupportDagIndex

/-- The endpoint after exactly `steps` heavy edges is absent or ineligible. -/
def NoEligibleJump {n s : ℕ} (g : Dag n s) (x : Fin n) (target v : Fin s)
    (steps : ℕ) : Prop :=
  match heavyIter g steps (some v) with
  | none => True
  | some w => eligible g x target w = false

private theorem heavyIter_add {n s : ℕ} (g : Dag n s) (a b : ℕ) (v : Option (Fin s)) :
    heavyIter g (a + b) v = heavyIter g b (heavyIter g a v) := by
  induction b generalizing v with
  | zero => simp [heavyIter]
  | succ b ih =>
      rw [Nat.add_succ, heavyIter, ih]
      simp [heavyIter]

/-- One scan step converts absence of an eligible endpoint at twice the tested
jump length into absence at the tested length from the resulting state. -/
theorem scanStep_noEligibleJump {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) (state : Fin s × ℕ) (k : Fin (Levels s))
    (havoid : NoEligibleJump g x target state.1 (2 ^ (k.val + 1))) :
    NoEligibleJump g x target (scanStep g j x target state k).1 (2 ^ k.val) := by
  cases hj : j.jump state.1 k with
  | none =>
      simp [NoEligibleJump, scanStep, ← j.correct, hj]
  | some w =>
      have hc : heavyIter g (2 ^ k.val) (some state.1) = some w := by
        rw [← j.correct]
        exact hj
      cases he : eligible g x target w with
      | false =>
          simp [NoEligibleJump, scanStep, hj, he, hc]
      | true =>
          simp only [scanStep, hj, he, ↓reduceIte]
          have h : NoEligibleJump g x target state.1
              (2 ^ k.val + 2 ^ k.val) := by
            have hpow : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by
              rw [Nat.pow_succ]
              omega
            rw [hpow] at havoid
            exact havoid
          change (match heavyIter g (2 ^ k.val + 2 ^ k.val) (some state.1) with
            | none => True
            | some v => eligible g x target v = false) at h
          rw [heavyIter_add, hc] at h
          simpa [NoEligibleJump] using h


/-- Folding the first `k` levels in descending order reduces the exact heavy
jump length from `2^k` to one heavy edge. -/
private theorem descending_fold_noEligibleJump {n s : ℕ} (g : Dag n s)
    (j : JumpTable g) (x : Fin n) (target : Fin s) (k : ℕ)
    (hk : k ≤ Levels s) (state : Fin s × ℕ)
    (havoid : NoEligibleJump g x target state.1 (2 ^ k)) :
    NoEligibleJump g x target
      ((descendingLevels (Levels s) k hk).foldl
        (scanStep g j x target) state).1 1 := by
  induction k generalizing state with
  | zero =>
      simpa only [descendingLevels_zero, List.foldl_nil, Nat.pow_zero] using havoid
  | succ k ih =>
      have hk' : k + 1 ≤ Levels s := hk
      have hlevel : k < Levels s := by omega
      rw [descendingLevels_succ (Levels s) k hk']
      simp only [List.foldl_cons]
      apply ih (by omega)
      exact scanStep_noEligibleJump g j x target state ⟨k, hlevel⟩ (by
        simpa using havoid)

/-- The reverse-level scan leaves no eligible endpoint one heavy edge out
of its resulting vertex. -/
theorem scan_noEligibleHeavySuccessor {n s : ℕ} (g : Dag n s)
    (j : JumpTable g) (x : Fin n) (target v : Fin s) (tests : ℕ) :
    NoEligibleJump g x target (scan g j x target v tests).1 1 := by
  have hhigh := heavyIter_high_level_none g v
  have havoid : NoEligibleJump g x target v (2 ^ Levels s) := by
    simp [NoEligibleJump, hhigh]
  have hfold := descending_fold_noEligibleJump g j x target
    (Levels s) (Nat.le_refl _) (v, tests) havoid
  simpa [scan, descendingLevels_full] using hfold
end SupportDagIndex



namespace SupportDagIndex

theorem query_full_of_saturation {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (root target : Fin s) (x : Fin n) (ht : x ∈ g.support target)
    (hsat : ScanSaturated g j x target) :
    ((query g j x root target).1 = true ↔ Relation.ReflTransGen (child g) root target) ∧
    (query g j x root target).2 ≤
      2 + (Nat.log2 (n + 1) + 2) * (2 * Levels s + 4) := by
  constructor
  · constructor
    · exact query_sound n s g j root target x
    · intro hpath
      have hnext : TargetContinuable g x target := by
        intro v hvt hv
        obtain ⟨u, hn, hut⟩ := nextEligible_preserves_target g x target v ht hvt hv
        obtain ⟨hc, he⟩ := nextEligible_sound g x target v u hn
        exact ⟨u, hn, hc, he, hut⟩
      exact query_complete_of_saturated g j x root target ht (supportedComparable_of_dag g x)
        (fun h => reachable_support_subset g h) (fun h => reachable_topo_le g h)
        (scan_reachable g j x target) hsat hnext hpath
  · exact query_cost_le n s g j root target x

end SupportDagIndex




namespace SupportDagIndex

theorem scan_is_saturated {n s : ℕ} (g : Dag n s) (j : JumpTable g)
    (x : Fin n) (target : Fin s) : ScanSaturated g j x target := by
  intro v tests u hu
  have h := scan_noEligibleHeavySuccessor g j x target v tests
  have hfalse : eligible g x target u = false := by
    simpa [NoEligibleJump, heavyIter, hu] using h
  intro htrue
  rw [htrue] at hfalse
  cases hfalse

theorem complete_nonempty_support_target : FullStatement := by
  intro n s g j root target x ht
  exact query_full_of_saturation g j root target x ht (scan_is_saturated g j x target)

end SupportDagIndex



theorem solution : SupportDagIndex.FullStatement := SupportDagIndex.complete_nonempty_support_target
#print axioms solution
