-- Prove2me | Definitions.hex_13.hex_7d.Def_CCT_SPC_U18
-- name    : CCT_SPC_U18
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:54.728051+00:00
-- url     : https://prove2.me/theorems/137dc32a-7cf7-500c-8611-4f27853ff28b
-- title:
--   Schedule-and-packing word program, support unit 18
-- statement:
--   Support unit 18 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPK1`, `SPK2`, `SPK3`, `SPK4`, `SPK5`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPK

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

variable {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ)

theorem spk_flatten : ∀ (xs cur : List α) (a b : ℕ),
    (packGo sz nB mB xs cur a b).flatten = cur.reverse ++ xs := by
  intro xs
  induction xs with
  | nil => intro cur a b; simp only [packGo]; split_ifs with h <;> simp [h]
  | cons x xs ih =>
    intro cur a b
    simp only [packGo]
    split_ifs
    · simp [ih]
    · rw [ih]; simp

theorem spk_le_foldr_max (l : List ℕ) (y : ℕ) (hy : y ∈ l) : y ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hy
  | cons z l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hy with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem spk_blocks : ∀ (xs cur : List α) (a b : ℕ),
    a = (cur.map fun x => (sz x).1).sum → b = (cur.map fun x => (sz x).2).sum → a < nB → b < mB →
    ∀ bl ∈ packGo sz nB mB xs cur a b, bl ≠ [] ∧
      (bl.map fun x => (sz x).1).sum < nB + (bl.map fun x => (sz x).1).foldr max 0 ∧
      (bl.map fun x => (sz x).2).sum < mB + (bl.map fun x => (sz x).2).foldr max 0 := by
  intro xs
  induction xs with
  | nil =>
    intro cur a b ha hb hna hmb bl hbl
    simp only [packGo] at hbl
    split_ifs at hbl with h
    · simp at hbl
    · simp only [List.mem_singleton] at hbl
      subst hbl
      refine ⟨by simpa using h, ?_, ?_⟩
      · rw [List.map_reverse, List.sum_reverse]; omega
      · rw [List.map_reverse, List.sum_reverse]; omega
  | cons x xs ih =>
    intro cur a b ha hb hna hmb bl hbl
    simp only [packGo] at hbl
    split_ifs at hbl with h
    · rcases List.mem_cons.1 hbl with h1 | h1
      · subst h1
        have hx : x ∈ (x :: cur).reverse := by simp
        have m1 := spk_le_foldr_max _ _ (List.mem_map_of_mem (f := fun x => (sz x).1) hx)
        have m2 := spk_le_foldr_max _ _ (List.mem_map_of_mem (f := fun x => (sz x).2) hx)
        refine ⟨by simp, ?_, ?_⟩
        · have : (((x :: cur).reverse).map fun x => (sz x).1).sum = (sz x).1 + a := by
            rw [List.map_reverse, List.sum_reverse, ha]; simp
          omega
        · have : (((x :: cur).reverse).map fun x => (sz x).2).sum = (sz x).2 + b := by
            rw [List.map_reverse, List.sum_reverse, hb]; simp
          omega
      · exact ih [] 0 0 rfl rfl (by omega) (by omega) bl h1
    · push Not at h
      exact ih (x :: cur) _ _ (by simp [ha]; ring) (by simp [hb]; ring) h.1 h.2 bl hbl

theorem spk_len : ∀ (xs cur : List α) (a b : ℕ), 1 ≤ nB → 1 ≤ mB →
    ((packGo sz nB mB xs cur a b).length : ℝ) ≤
      1 + ((a + (xs.map fun x => (sz x).1).sum : ℕ) : ℝ) / nB +
        ((b + (xs.map fun x => (sz x).2).sum : ℕ) : ℝ) / mB := by
  have hn : ∀ (u : ℕ), (0 : ℝ) ≤ (u : ℝ) / nB := fun u => by positivity
  have hm : ∀ (u : ℕ), (0 : ℝ) ≤ (u : ℝ) / mB := fun u => by positivity
  intro xs
  induction xs with
  | nil =>
    intro cur a b _ _
    simp only [packGo]
    have := hn a; have := hm b
    split_ifs <;> simp <;> linarith
  | cons x xs ih =>
    intro cur a b h1 h2
    have hnB : (0 : ℝ) < nB := by exact_mod_cast h1
    have hmB : (0 : ℝ) < mB := by exact_mod_cast h2
    simp only [packGo]
    split_ifs with h
    · have ih' := ih [] 0 0 h1 h2
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      simp only [zero_add] at ih'
      have key : (1 : ℝ) ≤ ((a + (sz x).1 : ℕ) : ℝ) / nB + ((b + (sz x).2 : ℕ) : ℝ) / mB := by
        rcases h with h | h
        · have : (1 : ℝ) ≤ ((a + (sz x).1 : ℕ) : ℝ) / nB := by
            rw [le_div_iff₀ hnB]; simp only [one_mul]; exact_mod_cast h
          have := hm (b + (sz x).2); linarith
        · have : (1 : ℝ) ≤ ((b + (sz x).2 : ℕ) : ℝ) / mB := by
            rw [le_div_iff₀ hmB]; simp only [one_mul]; exact_mod_cast h
          have := hn (a + (sz x).1); linarith
      push_cast at key ih' ⊢
      have e1 : ((a : ℝ) + ((sz x).1 + ((xs.map fun x => (sz x).1).sum : ℕ))) / nB =
          ((a : ℝ) + (sz x).1) / nB + (((xs.map fun x => (sz x).1).sum : ℕ) : ℝ) / nB := by
        rw [← add_div]; ring_nf
      have e2 : ((b : ℝ) + ((sz x).2 + ((xs.map fun x => (sz x).2).sum : ℕ))) / mB =
          ((b : ℝ) + (sz x).2) / mB + (((xs.map fun x => (sz x).2).sum : ℕ) : ℝ) / mB := by
        rw [← add_div]; ring_nf
      push_cast at e1 e2
      rw [e1, e2]; linarith
    · have := ih (x :: cur) (a + (sz x).1) (b + (sz x).2) h1 h2
      simp only [List.map_cons, List.sum_cons]
      push_cast at this ⊢
      have e1 : (a : ℝ) + (sz x).1 + ((xs.map fun x => (sz x).1).sum : ℕ) =
          a + ((sz x).1 + ((xs.map fun x => (sz x).1).sum : ℕ)) := by ring
      have e2 : (b : ℝ) + (sz x).2 + ((xs.map fun x => (sz x).2).sum : ℕ) =
          b + ((sz x).2 + ((xs.map fun x => (sz x).2).sum : ℕ)) := by ring
      push_cast at e1 e2
      rw [e1, e2] at this; exact this

theorem spk_count_final : PackCount := by
  intro α sz nB mB xs h1 h2
  refine ⟨?_, ?_, ?_⟩
  · unfold pack; rw [spk_flatten]; simp
  · exact spk_blocks sz nB mB xs [] 0 0 rfl rfl (by omega) (by omega)
  · have := spk_len sz nB mB xs [] 0 0 h1 h2
    simp only [zero_add] at this
    exact this

end ChenCapacityTerminals.Exact.SP.SPK


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPK

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

def jterm (N : ℕ) (X : Finset ℕ) (e : IntegerArc) : ℝ :=
  if e.tail ∈ Finset.range N \ X ∧ e.head ∈ X then (e.capacity : ℝ) else 0

theorem spk_cut_eq (I : IntegerInput) (X : Finset ℕ) :
    cut I.network X = (I.arcs.map (jterm I.n X)).sum := by
  simp only [cut, weight, IntegerInput.network, List.map_map]
  rfl

theorem spk_cmap_lt (Q : IntegerQuery) (off N x : ℕ) (hx : x < Q.graph.n) (hN : 2 ≤ N)
    (hoff : off + Q.graph.n ≤ N) : cmap Q off x < N := by
  unfold cmap; split_ifs <;> omega

theorem spk_term (Q : IntegerQuery) (off N : ℕ) (X : Finset ℕ) (hN : 2 ≤ N)
    (hoff : off + Q.graph.n ≤ N) (e : IntegerArc) (ht : e.tail < Q.graph.n)
    (hh : e.head < Q.graph.n) :
    jterm N X ⟨cmap Q off e.tail, cmap Q off e.head, e.capacity⟩ =
      jterm Q.graph.n (projShore Q off X) e := by
  have h1 := spk_cmap_lt Q off N _ ht hN hoff
  unfold jterm projShore
  by_cases a : cmap Q off e.tail ∈ X <;> by_cases b : cmap Q off e.head ∈ X <;>
    simp [a, b, h1, ht, hh]

theorem spk_sum : ∀ (qs : List IntegerQuery) (off N : ℕ) (X : Finset ℕ),
    (∀ Q ∈ qs, Q.Valid) → 2 ≤ N → off + (qs.map fun Q => Q.graph.n).sum ≤ N →
    ((joinArcs qs off).map (jterm N X)).sum =
      ((qs.zip (joinOffs qs off)).map fun p => cut p.1.graph.network (projShore p.1 p.2 X)).sum
  | [], _, _, _, _, _, _ => by simp [joinArcs, joinOffs]
  | Q :: qs, off, N, X, hv, hN, hs => by
    simp only [joinArcs, joinOffs, List.zip_cons_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_map]
    simp only [List.map_cons, List.sum_cons] at hs
    rw [spk_sum qs (off + Q.graph.n) N X (fun Q' h => hv Q' (List.mem_cons_of_mem _ h)) hN
      (by omega), spk_cut_eq]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    have hQ := (hv Q List.mem_cons_self).1.2 e he
    exact spk_term Q off N X hN (by omega) e hQ.1 hQ.2

theorem spk_zip_range : ∀ (qs : List IntegerQuery) (off : ℕ) (p : IntegerQuery × ℕ),
    p ∈ qs.zip (joinOffs qs off) →
    p.1 ∈ qs ∧ off ≤ p.2 ∧ p.2 + p.1.graph.n ≤ off + (qs.map fun Q => Q.graph.n).sum
  | [], _, _, h => by simp [joinOffs] at h
  | Q :: qs, off, p, h => by
    simp only [joinOffs, List.zip_cons_cons, List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with h | h
    · subst h; exact ⟨List.mem_cons_self, le_rfl, by simp⟩
    · obtain ⟨a, b, c⟩ := spk_zip_range qs (off + Q.graph.n) p h
      exact ⟨List.mem_cons_of_mem _ a, by omega, by omega⟩

theorem spk_zip_disj : ∀ (qs : List IntegerQuery) (off : ℕ), (∀ Q ∈ qs, Q.Valid) →
    ∀ p ∈ qs.zip (joinOffs qs off), ∀ p' ∈ qs.zip (joinOffs qs off), p ≠ p' →
      p.2 + p.1.graph.n ≤ p'.2 ∨ p'.2 + p'.1.graph.n ≤ p.2
  | [], _, _, p, h, _, _, _ => by simp [joinOffs] at h
  | Q :: qs, off, hv, p, hp, p', hp', hne => by
    simp only [joinOffs, List.zip_cons_cons, List.mem_cons] at hp hp'
    have hv' : ∀ Q' ∈ qs, Q'.Valid := fun Q' h => hv Q' (List.mem_cons_of_mem _ h)
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · exact absurd (hp.trans hp'.symm) hne
    · subst hp; left; exact (spk_zip_range qs _ p' hp').2.1
    · subst hp'; right; exact (spk_zip_range qs _ p hp).2.1
    · exact spk_zip_disj qs _ hv' p hp p' hp' hne

theorem spk_zip_nodup : ∀ (qs : List IntegerQuery) (off : ℕ), (∀ Q ∈ qs, Q.Valid) →
    (qs.zip (joinOffs qs off)).Nodup
  | [], _, _ => by simp [joinOffs]
  | Q :: qs, off, hv => by
    simp only [joinOffs, List.zip_cons_cons, List.nodup_cons]
    have hv' : ∀ Q' ∈ qs, Q'.Valid := fun Q' h => hv Q' (List.mem_cons_of_mem _ h)
    refine ⟨fun h => ?_, spk_zip_nodup qs _ hv'⟩
    have := (spk_zip_range qs _ _ h).2.1
    have := (hv Q List.mem_cons_self).1.1
    simp at *; omega

theorem spk_sum_le {β : Type} : ∀ (l : List β), l.Nodup → ∀ (p0 : β), p0 ∈ l →
    ∀ (f g : β → ℝ), (∀ p ∈ l, p ≠ p0 → f p = g p) → (l.map f).sum ≤ (l.map g).sum →
    f p0 ≤ g p0
  | [], _, _, h, _, _, _, _ => by simp at h
  | a :: l, hl, p0, hp0, f, g, hfg, hle => by
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons] at hle
    by_cases ha : a = p0
    · subst ha
      have : l.map f = l.map g := List.map_congr_left (fun p hp =>
        hfg p (List.mem_cons_of_mem _ hp) (fun h => hl.1 (h ▸ hp)))
      rw [this] at hle; linarith
    · have hp : p0 ∈ l := by
        rcases List.mem_cons.1 hp0 with h | h
        · exact absurd h.symm ha
        · exact h
      have := hfg a List.mem_cons_self ha
      exact spk_sum_le l hl.2 p0 hp f g (fun p hp' hne => hfg p (List.mem_cons_of_mem _ hp') hne)
        (by linarith)

def repl (p0 : IntegerQuery × ℕ) (X Y : Finset ℕ) : Finset ℕ :=
  X.filter (fun v => ¬ (p0.2 ≤ v ∧ v < p0.2 + p0.1.graph.n)) ∪
    (Y.filter (fun y => y ≠ p0.1.source ∧ y ≠ p0.1.sink)).image (fun y => p0.2 + y)

theorem spk_cmap_cases (Q : IntegerQuery) (off x : ℕ) :
    (x = Q.source ∧ cmap Q off x = 0) ∨ (x ≠ Q.source ∧ x = Q.sink ∧ cmap Q off x = 1) ∨
    (x ≠ Q.source ∧ x ≠ Q.sink ∧ cmap Q off x = off + x) := by
  unfold cmap; by_cases h1 : x = Q.source
  · left; simp [h1]
  · by_cases h2 : x = Q.sink
    · right; left; exact ⟨h1, h2, by rw [if_neg h1, if_pos h2]⟩
    · right; right; exact ⟨h1, h2, by rw [if_neg h1, if_neg h2]⟩

theorem spk_proj_main (qs : List IntegerQuery) (hv : ∀ Q ∈ qs, Q.Valid) (X : Finset ℕ)
    (hX : OptimalPair (joinQ qs).graph.network 0 1 X) :
    (joinQ qs).Valid ∧
    ∀ p ∈ qs.zip (joinOffs qs 2),
      OptimalPair p.1.graph.network p.1.source p.1.sink (projShore p.1 p.2 X) := by
  set N := joinN qs with hNdef
  have hN : N = 2 + (qs.map fun Q => Q.graph.n).sum := rfl
  have hsub : X ⊆ Finset.range N := hX.1.1.1
  have h0 : (0 : ℕ) ∉ X := hX.1.1.2.2
  have h1 : (1 : ℕ) ∈ X := hX.1.2

  have harcs : ∀ e ∈ joinArcs qs 2, e.tail < N ∧ e.head < N := by
    have gen : ∀ (qs' : List IntegerQuery) (off : ℕ), (∀ Q ∈ qs', Q.Valid) →
        off + (qs'.map fun Q => Q.graph.n).sum ≤ N →
        ∀ e ∈ joinArcs qs' off, e.tail < N ∧ e.head < N := by
      intro qs'
      induction qs' with
      | nil => intro off _ _ e he; simp [joinArcs] at he
      | cons Q qs' ih =>
        intro off hv' hs e he
        simp only [List.map_cons, List.sum_cons] at hs
        simp only [joinArcs, List.mem_append, List.mem_map] at he
        rcases he with ⟨e', he', rfl⟩ | he
        · have := (hv' Q List.mem_cons_self).1.2 e' he'
          exact ⟨spk_cmap_lt Q off N _ this.1 (by omega) (by omega),
            spk_cmap_lt Q off N _ this.2 (by omega) (by omega)⟩
        · exact ih _ (fun Q' h => hv' Q' (List.mem_cons_of_mem _ h)) (by omega) e he
    exact gen qs 2 hv (by omega)
  have hvalid : (joinQ qs).Valid := ⟨⟨by show 2 ≤ N; omega, harcs⟩,
    by show 0 < N; omega, by show 1 < N; omega, by show (0:ℕ) ≠ 1; decide⟩
  refine ⟨hvalid, fun p hp => ?_⟩
  obtain ⟨hpq, hp2, hpn⟩ := spk_zip_range qs 2 p hp
  have hQ := hv p.1 hpq
  have hsrc : cmap p.1 p.2 p.1.source = 0 := by simp [cmap]
  have hsnk : cmap p.1 p.2 p.1.sink = 1 := by simp [cmap, hQ.2.2.2.symm]
  have hcutJ : ∀ Z : Finset ℕ, cut (joinQ qs).graph.network Z =
      ((qs.zip (joinOffs qs 2)).map fun p => cut p.1.graph.network (projShore p.1 p.2 Z)).sum := by
    intro Z
    rw [spk_cut_eq]
    exact spk_sum qs 2 N Z hv (by omega) (by omega)

  have hside : PairSide p.1.graph.network p.1.source p.1.sink (projShore p.1 p.2 X) := by
    refine ⟨⟨?_, ⟨p.1.sink, ?_⟩, ?_⟩, ?_⟩
    · intro x hx; simp only [projShore, Finset.mem_filter] at hx
      show x ∈ Finset.range p.1.graph.n; exact hx.1
    · simp only [projShore, Finset.mem_filter, Finset.mem_range]; exact ⟨hQ.2.2.1, hsnk ▸ h1⟩
    · simp only [projShore, Finset.mem_filter]; rw [hsrc]; exact fun h => h0 h.2
    · simp only [projShore, Finset.mem_filter, Finset.mem_range]; exact ⟨hQ.2.2.1, hsnk ▸ h1⟩
  refine ⟨hside, fun Y hY => ?_⟩
  obtain ⟨⟨hYsub, -, hYsrc⟩, hYsnk⟩ := hY
  have hYlt : ∀ y ∈ Y, y < p.1.graph.n := fun y hy => by
    have := hYsub hy; simpa [IntegerInput.network] using this
  set X'' := repl p X Y with hX''
  have hdisj := spk_zip_disj qs 2 hv

  have hproj0 : projShore p.1 p.2 X'' = Y := by
    ext x
    simp only [projShore, Finset.mem_filter, Finset.mem_range, hX'', repl, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨hx, hmem⟩
      rcases spk_cmap_cases p.1 p.2 x with ⟨hx1, hc⟩ | ⟨hx1, hx2, hc⟩ | ⟨hx1, hx2, hc⟩
      · rw [hc] at hmem
        rcases hmem with ⟨h, -⟩ | ⟨y, -, hy⟩
        · exact absurd h h0
        · omega
      · subst hx2; exact hYsnk
      · rw [hc] at hmem
        rcases hmem with ⟨-, h⟩ | ⟨y, hy, hy'⟩
        · exact absurd ⟨by omega, by omega⟩ h
        · have : y = x := by omega
          subst this; exact hy.1
    · intro hxY
      refine ⟨hYlt x hxY, ?_⟩
      rcases spk_cmap_cases p.1 p.2 x with ⟨hx1, hc⟩ | ⟨hx1, hx2, hc⟩ | ⟨hx1, hx2, hc⟩
      · exact absurd (hx1 ▸ hxY) hYsrc
      · rw [hc]; left; exact ⟨h1, by omega⟩
      · rw [hc]; right; exact ⟨x, ⟨hxY, hx1, hx2⟩, rfl⟩
  have hprojO : ∀ p' ∈ qs.zip (joinOffs qs 2), p' ≠ p →
      projShore p'.1 p'.2 X'' = projShore p'.1 p'.2 X := by
    intro p' hp' hne
    obtain ⟨-, hp2', -⟩ := spk_zip_range qs 2 p' hp'
    have hd := hdisj p' hp' p hp hne
    ext x
    simp only [projShore, Finset.mem_filter, Finset.mem_range, hX'', repl, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨hx, hmem⟩
      refine ⟨hx, ?_⟩
      rcases spk_cmap_cases p'.1 p'.2 x with ⟨hx1, hc⟩ | ⟨hx1, hx2, hc⟩ | ⟨hx1, hx2, hc⟩
      · rw [hc] at hmem ⊢
        rcases hmem with ⟨h, -⟩ | ⟨y, -, hy⟩
        · exact h
        · omega
      · rw [hc]; exact h1
      · rw [hc] at hmem ⊢
        rcases hmem with ⟨h, -⟩ | ⟨y, hy, hy'⟩
        · exact h
        · have := hYlt y hy.1; omega
    · rintro ⟨hx, hmem⟩
      refine ⟨hx, ?_⟩
      left
      refine ⟨hmem, ?_⟩
      rcases spk_cmap_cases p'.1 p'.2 x with ⟨hx1, hc⟩ | ⟨hx1, hx2, hc⟩ | ⟨hx1, hx2, hc⟩
      · rw [hc]; omega
      · rw [hc]; omega
      · rw [hc]; omega

  have hside'' : PairSide (joinQ qs).graph.network 0 1 X'' := by
    have hjv : (joinQ qs).graph.network.vertices = Finset.range N := rfl
    refine ⟨⟨?_, ⟨1, ?_⟩, ?_⟩, ?_⟩
    · intro v hv'
      rw [hjv]
      simp only [hX'', repl, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hv'
      rcases hv' with ⟨h, -⟩ | ⟨y, hy, rfl⟩
      · exact hsub h
      · have := hYlt y hy.1; simp only [Finset.mem_range]; omega
    · simp only [hX'', repl, Finset.mem_union, Finset.mem_filter]; left; exact ⟨h1, by omega⟩
    · simp only [hX'', repl, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
      refine ⟨fun h => h0 h.1, ?_⟩
      rintro ⟨y, -, hy⟩; omega
    · simp only [hX'', repl, Finset.mem_union, Finset.mem_filter]; left; exact ⟨h1, by omega⟩
  have hle := hX.2 X'' hside''
  rw [hcutJ, hcutJ] at hle
  have := spk_sum_le _ (spk_zip_nodup qs 2 hv) p hp
    (fun p' => cut p'.1.graph.network (projShore p'.1 p'.2 X))
    (fun p' => cut p'.1.graph.network (projShore p'.1 p'.2 X''))
    (fun p' hp' hne => by beta_reduce; rw [hprojO p' hp' hne]) hle
  beta_reduce at this
  rw [hproj0] at this
  exact this

theorem spk_proj_final : PackProj := fun qs hv X hX => spk_proj_main qs hv X hX

end ChenCapacityTerminals.Exact.SP.SPK


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPK

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spk_cut_icut (I : IntegerInput) (Z : Finset ℕ) (h : ∀ e ∈ I.arcs, e.tail < I.n) :
    cut I.network Z = (icut I.arcs Z : ℝ) := by
  rw [spk_cut_eq]
  unfold icut
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have ht := h e he
  unfold jterm
  by_cases a : e.tail ∈ Z <;> by_cases b : e.head ∈ Z <;> simp [a, b, ht]

theorem spk_sum_filter {α : Type} (l : List α) (p : α → Bool) (g : α → ℕ) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x
    · simp [hx, ih]
    · simp [hx, ih]

def keptL (k : ℕ) (S : Finset ℕ) : List ℕ := (List.range k).filter (· ∈ S)

theorem spk_keptL_nodup (k : ℕ) (S : Finset ℕ) : (keptL k S).Nodup := (List.nodup_range).filter _

theorem spk_mem_keptL {k : ℕ} {S : Finset ℕ} {x : ℕ} : x ∈ keptL k S ↔ x < k ∧ x ∈ S := by
  simp [keptL]

theorem spk_keptL_rank {k : ℕ} {S : Finset ℕ} {x : ℕ} (hx : x < k) (hS : x ∈ S) :
    rankI S x < (keptL k S).length ∧ (keptL k S).getD (rankI S x) 0 = x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = x + (1 + m) := ⟨k - x - 1, by omega⟩
  have hsplit : keptL (x + (1 + m)) S = (List.range x).filter (· ∈ S) ++
      x :: ((List.range m).map (x + 1 + ·)).filter (· ∈ S) := by
    unfold keptL
    rw [List.range_add, List.range_add, List.filter_append]
    congr 1
    simp only [List.range_one, List.map_cons, List.cons_append, List.nil_append,
      List.map_map, List.filter_cons, Nat.add_zero, hS, decide_true, if_true]
    congr 2
    apply List.map_congr_left; intro i _; simp only [Function.comp]; omega
  unfold rankI
  rw [hsplit]
  refine ⟨by simp, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

theorem spk_keptL_getD {k : ℕ} {S : Finset ℕ} {i : ℕ} (hi : i < (keptL k S).length) :
    (keptL k S).getD i 0 < k ∧ (keptL k S).getD i 0 ∈ S ∧
      rankI S ((keptL k S).getD i 0) = i := by
  have hmem : (keptL k S).getD i 0 ∈ keptL k S := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨h1, h2⟩ := spk_mem_keptL.1 hmem
  refine ⟨h1, h2, ?_⟩
  obtain ⟨h3, h4⟩ := spk_keptL_rank h1 h2
  set x := (keptL k S).getD i 0 with hxdef
  have e : (keptL k S)[rankI S x] = (keptL k S)[i] := by
    rw [← List.getD_eq_getElem _ 0 h3, ← List.getD_eq_getElem _ 0 hi, h4]
  exact ((spk_keptL_nodup k S).getElem_inj_iff).1 e

theorem spk_rank_inj {k : ℕ} {S : Finset ℕ} {x y : ℕ} (hx : x < k) (hxS : x ∈ S) (hy : y < k)
    (hyS : y ∈ S) (h : rankI S x = rankI S y) : x = y := by
  have := (spk_keptL_rank hx hxS).2
  rw [h, (spk_keptL_rank hy hyS).2] at this
  exact this.symm

variable (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (J : List ℕ)

abbrev RR : Finset ℕ := regionS Gp.n r A

theorem spk_regionS_lt {v : ℕ} (hv : v ∈ regionS Gp.n r A) : v < Gp.n := by
  simp only [regionS, Finset.mem_filter, Finset.mem_range] at hv; exact hv.1

theorem spk_bRoot_k : (bRoot Gp r A J).k = (keptL Gp.n (RR Gp r A)).length + 1 := rfl
theorem spk_bRoot_rt : (bRoot Gp r A J).rt = (keptL Gp.n (RR Gp r A)).length := rfl
theorem spk_bRoot_arcs : (bRoot Gp r A J).arcs =
    (Gp.arcs.filter (fun e => e.head ∈ RR Gp r A ∧ e.head < Gp.n)).map (fun e =>
      ⟨if e.tail ∈ RR Gp r A ∧ e.tail < Gp.n then rankI (RR Gp r A) e.tail
        else (keptL Gp.n (RR Gp r A)).length, rankI (RR Gp r A) e.head, e.capacity⟩) := rfl

theorem spk_gNode_ph {x : ℕ} (hx : x < Gp.n) : (gNode Gp r).ph x = x := by
  show (List.range Gp.n).getD x 0 = x
  rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_range]

theorem spk_bRoot_ph {x : ℕ} (hx : x < (keptL Gp.n (RR Gp r A)).length) :
    (bRoot Gp r A J).ph x = (keptL Gp.n (RR Gp r A)).getD x 0 := by
  show ((keptL Gp.n (RR Gp r A)).map (gNode Gp r).ph ++ [(gNode Gp r).ph r]).getD x 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hx),
    List.getElem?_map, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hx]
  simp only [Option.map_some, Option.getD_some]
  have := (spk_keptL_getD hx).1
  rw [List.getD_eq_getElem _ _ hx] at this
  exact spk_gNode_ph Gp r this

theorem spk_bRoot_tails (_hG : ∀ e ∈ Gp.arcs, e.tail < Gp.n ∧ e.head < Gp.n) :
    ∀ e ∈ (bRoot Gp r A J).arcs, e.tail < (keptL Gp.n (RR Gp r A)).length + 1 ∧
      e.head < (keptL Gp.n (RR Gp r A)).length := by
  intro e he
  rw [spk_bRoot_arcs, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  rw [List.mem_filter] at he'
  have hh : e'.head ∈ RR Gp r A ∧ e'.head < Gp.n := by simpa using he'.2
  refine ⟨?_, (spk_keptL_rank hh.2 hh.1).1⟩
  dsimp only
  split_ifs with h
  · have := (spk_keptL_rank h.2 h.1).1; omega
  · omega

theorem spk_bcut (hG : ∀ e ∈ Gp.arcs, e.tail < Gp.n ∧ e.head < Gp.n) (X : Finset ℕ)
    (hX : X ⊆ RR Gp r A) :
    icut (bRoot Gp r A J).arcs (X.image (rankI (RR Gp r A))) = icut Gp.arcs X := by
  set R := RR Gp r A with hR
  have hmem : ∀ y, y < Gp.n → y ∈ R → (rankI R y ∈ X.image (rankI R) ↔ y ∈ X) := by
    intro y hy hyS
    constructor
    · intro h
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 h
      have hxR := hX hx
      have := spk_rank_inj (spk_regionS_lt Gp r A hxR) hxR hy hyS hxy
      exact this ▸ hx
    · intro h; exact Finset.mem_image_of_mem _ h
  have hlt : ∀ z ∈ X.image (rankI R), z < (keptL Gp.n R).length := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact (spk_keptL_rank (spk_regionS_lt Gp r A (hX hx)) (hX hx)).1
  unfold icut
  rw [spk_bRoot_arcs, List.map_map, spk_sum_filter]
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨ht, hh⟩ := hG e he
  show (if decide (e.head ∈ R ∧ e.head < Gp.n) = true then
      (if (if e.tail ∈ R ∧ e.tail < Gp.n then rankI R e.tail else (keptL Gp.n R).length) ∉
        X.image (rankI R) ∧ rankI R e.head ∈ X.image (rankI R) then e.capacity else 0) else 0) = _
  by_cases hp : e.head ∈ R ∧ e.head < Gp.n
  · rw [if_pos (by simpa using hp)]
    simp only [hmem e.head hp.2 hp.1]
    by_cases hq : e.tail ∈ R ∧ e.tail < Gp.n
    · simp only [if_pos hq, hmem e.tail hq.2 hq.1]
    · simp only [if_neg hq]
      have h1 : (keptL Gp.n R).length ∉ X.image (rankI R) := fun h => by
        have := hlt _ h; omega
      have h2 : e.tail ∉ X := fun h => hq ⟨hX h, ht⟩
      simp [h1, h2]
  · rw [if_neg (by simpa using hp)]
    have : e.head ∉ X := fun h => hp ⟨hX h, hh⟩
    simp [this]

end ChenCapacityTerminals.Exact.SP.SPK


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPK

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spk_list_range_sum (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ x ∈ Finset.range k, f x := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem spk_range_filter_ne (k : ℕ) : (List.range (k + 1)).filter (· ≠ k) = List.range k := by
  rw [List.range_succ, List.filter_append]
  have : (List.range k).filter (· ≠ k) = List.range k := by
    apply List.filter_eq_self.2
    intro x hx; simp at hx; simp; omega
  rw [this]; simp

theorem spk_icut_congr (arcs : List IntegerArc) (Z Z' : Finset ℕ)
    (h : ∀ e ∈ arcs, (e.tail ∈ Z ↔ e.tail ∈ Z') ∧ (e.head ∈ Z ↔ e.head ∈ Z')) :
    icut arcs Z = icut arcs Z' := by
  unfold icut
  congr 1
  apply List.map_congr_left
  intro e he
  have h1 := (h e he).1
  have h2 := (h e he).2
  by_cases a : e.tail ∈ Z <;> by_cases b : e.head ∈ Z <;> simp_all

theorem spk_icut_scale (arcs : List IntegerArc) (D : ℕ) (Z : Finset ℕ) :
    icut (arcs.map fun e => ⟨e.tail, e.head, D * e.capacity⟩) Z = D * icut arcs Z := by
  unfold icut
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split_ifs <;> simp

theorem spk_gp_arcs (Gp : IntegerInput) (r : ℕ) (hG : GpOK Gp r) :
    ∀ e ∈ Gp.arcs, e.tail < Gp.n ∧ e.head < Gp.n := by
  intro e he
  have := hG.1.1 ⟨e.tail, e.head, e.capacity⟩ (by
    simp only [IntegerInput.network]; exact List.mem_map_of_mem he)
  simp only [IntegerInput.network, Finset.mem_range] at this
  exact ⟨this.1, this.2.1⟩

theorem spk_amass_le (Gp : IntegerInput) (r v : ℕ) (hn : 1 ≤ Gp.n) :
    amass Gp r v ≤ Gp.n + 1 := by
  unfold amass normalizedMass
  split_ifs
  · omega
  · have hsz : Gp.network.size = Gp.n + Gp.arcs.length := by
      simp [Network.size, IntegerInput.network]
    have hcard : Gp.network.vertices.card = Gp.n := by simp [IntegerInput.network]
    have hind : indegree Gp.network v ≤ Gp.arcs.length := by
      unfold indegree
      have := List.length_filter_le (fun e : Arc => decide (e.head = v)) Gp.network.arcs
      simpa [IntegerInput.network] using this
    rw [hsz, hcard]
    have hpos : 0 < Gp.n + Gp.arcs.length := by omega
    have : (Gp.n * indegree Gp.network v + (Gp.n + Gp.arcs.length) - 1) / (Gp.n + Gp.arcs.length)
        < Gp.n + 1 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      have h1 := Nat.mul_le_mul_left Gp.n (show indegree Gp.network v ≤ Gp.n + Gp.arcs.length by omega)
      have e : (Gp.n + 1) * (Gp.n + Gp.arcs.length) = Gp.n * (Gp.n + Gp.arcs.length) +
          (Gp.n + Gp.arcs.length) := by ring
      rw [e]
      generalize Gp.n * indegree Gp.network v = P at h1 ⊢
      generalize Gp.n * (Gp.n + Gp.arcs.length) = Q at h1 ⊢
      omega
    omega

section test
variable (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ)

abbrev phiB (x : ℕ) : ℕ := (keptL Gp.n (RR Gp r A)).getD x 0

abbrev kbB : ℕ := (keptL Gp.n (RR Gp r A)).length

theorem spk_phi_props {x : ℕ} (hx : x < kbB Gp r A) :
    phiB Gp r A x ∈ RR Gp r A ∧ rankI (RR Gp r A) (phiB Gp r A x) = x :=
  ⟨(spk_keptL_getD hx).2.1, (spk_keptL_getD hx).2.2⟩

theorem spk_phi_surj {v : ℕ} (hv : v ∈ RR Gp r A) :
    rankI (RR Gp r A) v < kbB Gp r A ∧ phiB Gp r A (rankI (RR Gp r A) v) = v :=
  spk_keptL_rank (spk_regionS_lt Gp r A hv) hv

def origX (Z : Finset ℕ) : Finset ℕ :=
  ((Finset.range (kbB Gp r A)).filter (· ∈ Z)).image (phiB Gp r A)

theorem spk_origX_sub (Z : Finset ℕ) : origX Gp r A Z ⊆ RR Gp r A := by
  intro v hv
  simp only [origX, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hv
  obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hv
  exact (spk_phi_props Gp r A hx).1

theorem spk_mem_origX (Z : Finset ℕ) {v : ℕ} (hv : v ∈ RR Gp r A) :
    v ∈ origX Gp r A Z ↔ rankI (RR Gp r A) v ∈ Z := by
  obtain ⟨h1, h2⟩ := spk_phi_surj Gp r A hv
  simp only [origX, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨x, ⟨hx, hxZ⟩, rfl⟩
    rw [(spk_phi_props Gp r A hx).2]; exact hxZ
  · intro h; exact ⟨_, ⟨h1, h⟩, h2⟩

theorem spk_sdiff_origX (Z : Finset ℕ) :
    RR Gp r A \ origX Gp r A Z =
      ((Finset.range (kbB Gp r A)).filter (· ∉ Z)).image (phiB Gp r A) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hv, hvX⟩
    rw [spk_mem_origX Gp r A Z hv] at hvX
    obtain ⟨h1, h2⟩ := spk_phi_surj Gp r A hv
    exact ⟨_, ⟨h1, hvX⟩, h2⟩
  · rintro ⟨x, ⟨hx, hxZ⟩, rfl⟩
    have hp := spk_phi_props Gp r A hx
    refine ⟨hp.1, ?_⟩
    rw [spk_mem_origX Gp r A Z hp.1, hp.2]; exact hxZ

theorem spk_phi_injOn : Set.InjOn (phiB Gp r A) (Finset.range (kbB Gp r A) : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  rw [← (spk_phi_props Gp r A hx).2, ← (spk_phi_props Gp r A hy).2, hxy]

theorem spk_sink_sum (L : ℕ) (Z : Finset ℕ) :
    ∑ x ∈ (Finset.range (kbB Gp r A)).filter (· ∉ Z), L * amass Gp r (phiB Gp r A x) =
      L * mass (amass Gp r) (RR Gp r A \ origX Gp r A Z) := by
  rw [spk_sdiff_origX, mass, Finset.mul_sum, Finset.sum_image]
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range] at hx hy
  exact spk_phi_injOn Gp r A (by simpa using hx.1) (by simpa using hy.1) hxy

theorem spk_testQ_eq (d L : ℕ) : testQ Gp r A d L =
    ⟨⟨kbB Gp r A + 2, (bRoot Gp r A []).arcs.map (fun e => ⟨e.tail, e.head, testD Gp.n d * e.capacity⟩) ++
      (List.range (kbB Gp r A)).map (fun x => ⟨x, kbB Gp r A + 1, L * amass Gp r (phiB Gp r A x)⟩)⟩,
      kbB Gp r A, kbB Gp r A + 1⟩ := by
  unfold testQ
  simp only [spk_bRoot_k, spk_bRoot_rt]
  congr 3
  erw [spk_range_filter_ne]
  apply List.map_congr_left
  intro x hx
  simp only [List.mem_range] at hx
  rw [spk_bRoot_ph Gp r A [] hx]

theorem spk_test_icut (hG : GpOK Gp r) (d L : ℕ) (Z : Finset ℕ) (hkb : kbB Gp r A ∉ Z)
    (hsnk : kbB Gp r A + 1 ∈ Z) :
    icut (testQ Gp r A d L).graph.arcs Z =
      testD Gp.n d * icut Gp.arcs (origX Gp r A Z) +
        L * mass (amass Gp r) (RR Gp r A \ origX Gp r A Z) := by
  have hGa := spk_gp_arcs Gp r hG
  rw [spk_testQ_eq]
  have happ : ∀ l1 l2 : List IntegerArc, icut (l1 ++ l2) Z = icut l1 Z + icut l2 Z := by
    intro l1 l2; unfold icut; rw [List.map_append, List.sum_append]
  show icut (_ ++ _) Z = _
  rw [happ, spk_icut_scale]
  congr 1
  · congr 1
    rw [← spk_bcut Gp r A [] hGa _ (spk_origX_sub Gp r A Z)]
    apply spk_icut_congr
    intro e he
    obtain ⟨ht, hh⟩ := spk_bRoot_tails Gp r A [] hGa e he
    have key : ∀ y, y < kbB Gp r A + 1 →
        (y ∈ Z ↔ y ∈ (origX Gp r A Z).image (rankI (RR Gp r A))) := by
      intro y hy
      constructor
      · intro hyZ
        have hylt : y < kbB Gp r A := by
          rcases Nat.lt_or_ge y (kbB Gp r A) with h | h
          · exact h
          · exact absurd (show y = kbB Gp r A by omega ▸ hyZ) hkb
        have hp := spk_phi_props Gp r A hylt
        refine Finset.mem_image.2 ⟨phiB Gp r A y, ?_, hp.2⟩
        rw [spk_mem_origX Gp r A Z hp.1, hp.2]; exact hyZ
      · intro h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
        exact (spk_mem_origX Gp r A Z (spk_origX_sub Gp r A Z hv)).1 hv
    exact ⟨key _ ht, key _ (Nat.lt_succ_of_lt hh)⟩
  · unfold icut
    rw [List.map_map, spk_list_range_sum, ← spk_sink_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Function.comp, hsnk, and_true]

theorem spk_testTotal (L : ℕ) :
    testTotal Gp r A L = L * mass (amass Gp r) (RR Gp r A) := by
  have h := spk_sink_sum Gp r A L ∅
  have h0 : origX Gp r A ∅ = ∅ := by simp [origX]
  rw [h0, Finset.sdiff_empty] at h
  rw [← h]
  unfold testTotal
  simp only [spk_bRoot_k, spk_bRoot_rt]
  erw [spk_range_filter_ne]
  rw [spk_list_range_sum]
  rw [Finset.filter_true_of_mem (fun x _ => Finset.notMem_empty x)]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_range] at hx
  rw [spk_bRoot_ph Gp r A [] hx]

theorem spk_kb_lt (hG : GpOK Gp r) : kbB Gp r A < Gp.n := by
  have hsub : (keptL Gp.n (RR Gp r A)).toFinset ⊆ (Finset.range Gp.n).erase r := by
    intro x hx
    rw [List.mem_toFinset, spk_mem_keptL] at hx
    simp only [regionS, Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨hx.2.2.1, hx.1⟩
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (spk_keptL_nodup _ _), Finset.card_erase_of_mem
    (Finset.mem_range.2 hG.2), Finset.card_range] at h1
  have := hG.2
  show (keptL Gp.n (RR Gp r A)).length < Gp.n
  omega

theorem spk_tvalid_main (d L : ℕ) (hG : GpOK Gp r) :
    (testQ Gp r A d L).Valid ∧ (testQ Gp r A d L).graph.n ≤ Gp.n + 1 ∧
    (testQ Gp r A d L).graph.arcs.length ≤ msz Gp ∧
    ∀ e ∈ (testQ Gp r A d L).graph.arcs,
      e.capacity ≤ testD Gp.n d * tcap Gp + L * (Gp.n + 1) := by
  have hGa := spk_gp_arcs Gp r hG
  have hkb := spk_kb_lt Gp r A hG
  have hk : kbB Gp r A = (keptL Gp.n (RR Gp r A)).length := rfl
  rw [spk_testQ_eq]
  refine ⟨⟨⟨by show 2 ≤ kbB Gp r A + 2; omega, ?_⟩, by show kbB Gp r A < kbB Gp r A + 2; omega,
    by show kbB Gp r A + 1 < kbB Gp r A + 2; omega, by show kbB Gp r A ≠ kbB Gp r A + 1; omega⟩,
    by show kbB Gp r A + 2 ≤ Gp.n + 1; omega, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨x, hx, rfl⟩
    · have := spk_bRoot_tails Gp r A [] hGa e' he'
      exact ⟨by show e'.tail < kbB Gp r A + 2; omega, by show e'.head < kbB Gp r A + 2; omega⟩
    · exact ⟨by show x < kbB Gp r A + 2; omega, by show kbB Gp r A + 1 < kbB Gp r A + 2; omega⟩
  · show ((bRoot Gp r A []).arcs.map _ ++ (List.range (kbB Gp r A)).map _).length ≤ msz Gp
    simp only [List.length_append, List.length_map, List.length_range, msz]
    rw [spk_bRoot_arcs, List.length_map]
    have := List.length_filter_le (fun e : IntegerArc =>
      decide (e.head ∈ RR Gp r A ∧ e.head < Gp.n)) Gp.arcs
    omega
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨x, hx, rfl⟩
    · rw [spk_bRoot_arcs, List.mem_map] at he'
      obtain ⟨e'', he'', rfl⟩ := he'
      have hm := (List.mem_filter.1 he'').1
      have : e''.capacity ≤ tcap Gp := by
        unfold tcap; exact List.le_sum_of_mem (List.mem_map_of_mem hm)
      show testD Gp.n d * e''.capacity ≤ _
      have := Nat.mul_le_mul_left (testD Gp.n d) this
      omega
    · show L * amass Gp r (phiB Gp r A x) ≤ _
      have := Nat.mul_le_mul_left L (spk_amass_le Gp r (phiB Gp r A x) (by omega))
      omega

end test

theorem spk_tvalid_final : TestValid := fun Gp r A d L hG _ _ => spk_tvalid_main Gp r A d L hG

theorem spk_answer_opt (O : IntegerQuery → IntegerAnswer) (hO : LawfulWordOracle O)
    (Q : IntegerQuery) (hQ : Q.Valid) :
    PairSide Q.graph.network Q.source Q.sink (O Q).shore ∧
    ∀ Y, PairSide Q.graph.network Q.source Q.sink Y →
      icut Q.graph.arcs (O Q).shore ≤ icut Q.graph.arcs Y := by
  have hc := hO Q hQ
  have hopt := flowCutAnswer_optimal _ _ _ _ _ hc.2
  have ht : ∀ e ∈ Q.graph.arcs, e.tail < Q.graph.n := fun e he => (hQ.1.2 e he).1
  refine ⟨hopt.1, fun Y hY => ?_⟩
  have := hopt.2 Y hY
  rw [spk_cut_icut _ _ ht, spk_cut_icut _ _ ht] at this
  exact_mod_cast this

theorem spk_tsound_final : TestSound := by
  intro O Gp r A d L hO hG _ _ _ hpass X hX
  have hGa := spk_gp_arcs Gp r hG
  have hv := (spk_tvalid_main Gp r A d L hG).1
  obtain ⟨-, hopt⟩ := spk_answer_opt O hO _ hv
  set kb := kbB Gp r A
  set Zx : Finset ℕ := insert (kb + 1) (X.image (rankI (RR Gp r A))) with hZx
  have hrk : ∀ v ∈ X, rankI (RR Gp r A) v < kb := fun v hv' => (spk_phi_surj Gp r A (hX hv')).1
  have hkbZ : kb ∉ Zx := by
    simp only [hZx, Finset.mem_insert, Finset.mem_image, not_or]
    refine ⟨by omega, ?_⟩
    rintro ⟨v, hv', h⟩; have := hrk v hv'; omega
  have hsZ : kb + 1 ∈ Zx := Finset.mem_insert_self _ _
  have horig : origX Gp r A Zx = X := by
    ext v
    constructor
    · intro h
      have hvR := spk_origX_sub Gp r A Zx h
      rw [spk_mem_origX Gp r A Zx hvR] at h
      simp only [hZx, Finset.mem_insert, Finset.mem_image] at h
      rcases h with h | ⟨w, hw, hwv⟩
      · have := (spk_phi_surj Gp r A hvR).1; omega
      · have := spk_rank_inj (spk_regionS_lt Gp r A (hX hw)) (hX hw) (spk_regionS_lt Gp r A hvR)
          hvR hwv
        exact this ▸ hw
    · intro h
      rw [spk_mem_origX Gp r A Zx (hX h)]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
  have hside : PairSide (testQ Gp r A d L).graph.network (testQ Gp r A d L).source
      (testQ Gp r A d L).sink Zx := by
    rw [spk_testQ_eq]
    refine ⟨⟨?_, ⟨kb + 1, hsZ⟩, hkbZ⟩, hsZ⟩
    intro v hv'
    simp only [IntegerInput.network, Finset.mem_range]
    simp only [hZx, Finset.mem_insert, Finset.mem_image] at hv'
    rcases hv' with h | ⟨w, hw, rfl⟩
    · omega
    · have := hrk w hw; omega
  have h1 := hopt Zx hside
  rw [spk_test_icut Gp r A hG d L Zx hkbZ hsZ, horig] at h1
  have h2 : testTotal Gp r A L ≤ _ := hpass
  rw [spk_testTotal] at h2
  have hsplit : mass (amass Gp r) (RR Gp r A) =
      mass (amass Gp r) X + mass (amass Gp r) (RR Gp r A \ X) := by
    unfold mass; rw [← Finset.sum_sdiff hX]; ring
  have hn : L * mass (amass Gp r) X ≤ testD Gp.n d * icut Gp.arcs X := by
    rw [hsplit, Nat.mul_add] at h2; omega
  rw [spk_cut_icut Gp X (fun e he => (hGa e he).1)]
  exact_mod_cast hn

theorem spk_tcomplete_final : TestComplete := by
  intro O Gp r A d L hO hG _ _ _ hcond
  have hGa := spk_gp_arcs Gp r hG
  have hv := (spk_tvalid_main Gp r A d L hG).1
  obtain ⟨hside, -⟩ := spk_answer_opt O hO _ hv
  set Z := (O (testQ Gp r A d L)).shore
  have hkb : kbB Gp r A ∉ Z := by
    have := hside.1.2.2; rw [spk_testQ_eq] at this; exact this
  have hsnk : kbB Gp r A + 1 ∈ Z := by
    have := hside.2; rw [spk_testQ_eq] at this; exact this
  show testTotal Gp r A L ≤ icut (testQ Gp r A d L).graph.arcs Z
  rw [spk_test_icut Gp r A hG d L Z hkb hsnk, spk_testTotal]
  set X := origX Gp r A Z
  have hX := spk_origX_sub Gp r A Z
  have hc := hcond X hX
  rw [spk_cut_icut Gp X (fun e he => (hGa e he).1)] at hc
  have hc' : L * mass (amass Gp r) X ≤ testD Gp.n d * icut Gp.arcs X := by exact_mod_cast hc
  have hsplit : mass (amass Gp r) (RR Gp r A) =
      mass (amass Gp r) X + mass (amass Gp r) (RR Gp r A \ X) := by
    unfold mass; rw [← Finset.sum_sdiff hX]; ring
  rw [hsplit, Nat.mul_add]; omega

end ChenCapacityTerminals.Exact.SP.SPK


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPK

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spk_all : PackProj ∧ PackCount ∧ TestSound ∧ TestComplete ∧ TestValid :=
  ⟨spk_proj_final, spk_count_final, spk_tsound_final, spk_tcomplete_final, spk_tvalid_final⟩

end ChenCapacityTerminals.Exact.SP.SPK


end


