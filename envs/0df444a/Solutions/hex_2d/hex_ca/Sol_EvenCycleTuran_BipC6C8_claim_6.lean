-- Prove2me | solution 1 for EvenCycleTuran.BipC6C8.claim_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:34:29.114954+00:00
-- url     : https://prove2.me/submissions/769dac21-b7ce-4098-b859-6a50936b315d

import Mathlib
import Definitions.hex_d0.hex_a8.Def_EvenCycleTuran_BipC6C8_Setting
open Finset SimpleGraph

/-- Eight distinct vertices with consecutive (cyclic) adjacencies give a copy of `C₈`. -/
theorem bipc6c8_not_c8free {V : Type*} {G : SimpleGraph V} (u : Fin 8 → V)
    (hu : Function.Injective u) (hadj : ∀ i : Fin 8, G.Adj (u i) (u (i + 1))) :
    ¬ EvenCycleTuran.C4Count.CycleFree {8} G := by
  intro h
  apply h 8 rfl
  refine ⟨⟨⟨u, fun {i j} hij => ?_⟩, hu⟩⟩
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have : i = j + 1 := by rw [← hij]; abel
    subst this; exact (hadj j).symm
  · have : j = i + 1 := by rw [← hij]; abel
    subst this; exact hadj i

theorem bipc6c8_side {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B) {x y : V}
    (h : G.Adj x y) : x ∈ A ↔ y ∉ A := by
  rcases hAB.2.2 x y h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨fun _ hyA => Finset.disjoint_left.mp hAB.1 hyA hy, fun _ => hx⟩
  · exact ⟨fun hxA => (Finset.disjoint_left.mp hAB.1 hxA hx).elim, fun hn => (hn hy).elim⟩

/-- An 8-cycle `x₀ x₁ … x₇ x₀` on eight distinct vertices contradicts `C₈`-freeness. -/
theorem bipc6c8_cycle8 {V : Type*} {G : SimpleGraph V} (x0 x1 x2 x3 x4 x5 x6 x7 : V)
    (hn : [x0, x1, x2, x3, x4, x5, x6, x7].Nodup) (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2)
    (h23 : G.Adj x2 x3) (h34 : G.Adj x3 x4) (h45 : G.Adj x4 x5)
    (h56 : G.Adj x5 x6) (h67 : G.Adj x6 x7) (h70 : G.Adj x7 x0) :
    ¬ EvenCycleTuran.C4Count.CycleFree {8} G := by
  refine bipc6c8_not_c8free ![x0, x1, x2, x3, x4, x5, x6, x7] ?_ ?_
  · rw [← List.nodup_ofFn]; exact hn
  · intro i; fin_cases i <;> assumption

/-- Pick a vertex of a fat pair's common neighbourhood outside a 3-set. -/
theorem bipc6c8_fresh {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : Finset V} (hp : EvenCycleTuran.BipC6C8.IsFatPair G p) (a b c : V) :
    ∃ z ∈ EvenCycleTuran.BipC6C8.commonNbrs G p, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  have h3 : ({a, b, c} : Finset V).card < (EvenCycleTuran.BipC6C8.commonNbrs G p).card :=
    lt_of_le_of_lt Finset.card_le_three (by have := hp.2; omega)
  obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
  exact ⟨z, hz, hz'⟩

theorem bipc6c8_mem_commonNbrs {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b z : V}
    (h : z ∈ EvenCycleTuran.BipC6C8.commonNbrs G {a, b}) : G.Adj a z ∧ G.Adj b z := by
  classical
  unfold EvenCycleTuran.BipC6C8.commonNbrs at h
  simp at h
  exact h

theorem bipc6c8_ne_of_side {V : Type*} {A : Finset V} {p q : V} (hp : p ∈ A) (hq : q ∉ A) :
    p ≠ q := fun h => hq (h ▸ hp)

theorem bipc6c8_claim3_aux {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (v : Fin 6 → V) (hv : EvenCycleTuran.BipC6C8.IsHexagon G v)
    (hfat : EvenCycleTuran.BipC6C8.IsFatPair G {v 0, v 2}) :
    ¬ EvenCycleTuran.BipC6C8.IsFatPair G {v 1, v 3} := by
  intro hfat'
  obtain ⟨a, ha, ha1, ha3, ha5⟩ := bipc6c8_fresh hfat (v 1) (v 3) (v 5)
  obtain ⟨b, hb, hb0, hb2, hb4⟩ := bipc6c8_fresh hfat' (v 0) (v 2) (v 4)
  obtain ⟨ha0, ha2⟩ := bipc6c8_mem_commonNbrs ha
  obtain ⟨hb1, hb3⟩ := bipc6c8_mem_commonNbrs hb
  have e01 := hv.2 0
  have e12 := hv.2 1
  have e23 := hv.2 2
  have e34 := hv.2 3
  have e45 := hv.2 4
  have e50 := hv.2 5
  simp only [Fin.isValue, Fin.reduceAdd] at e01 e12 e23 e34 e45 e50
  have s01 := bipc6c8_side hAB e01
  have s12 := bipc6c8_side hAB e12
  have s23 := bipc6c8_side hAB e23
  have s34 := bipc6c8_side hAB e34
  have s45 := bipc6c8_side hAB e45
  have s0a := bipc6c8_side hAB ha0
  have s1b := bipc6c8_side hAB hb1
  have hinj := hv.1
  have d : ∀ i j : Fin 6, i ≠ j → v i ≠ v j := fun i j h e => h (hinj e)
  have d01 := d 0 1 (by decide); have d02 := d 0 2 (by decide); have d03 := d 0 3 (by decide)
  have d04 := d 0 4 (by decide); have d05 := d 0 5 (by decide); have d12 := d 1 2 (by decide)
  have d13 := d 1 3 (by decide); have d14 := d 1 4 (by decide); have d15 := d 1 5 (by decide)
  have d23 := d 2 3 (by decide); have d24 := d 2 4 (by decide); have d25 := d 2 5 (by decide)
  have d34 := d 3 4 (by decide); have d35 := d 3 5 (by decide); have d45 := d 4 5 (by decide)
  have side : (a ∈ A ↔ v 4 ∉ A) ∧ (b ∈ A ↔ a ∉ A) ∧ (b ∈ A ↔ v 3 ∉ A) ∧ (b ∈ A ↔ v 5 ∉ A) := by
    clear d hinj hb ha hfat hfat' hv
    by_cases h0 : v 0 ∈ A <;> by_cases h1 : v 1 ∈ A <;> by_cases h2 : v 2 ∈ A <;>
      by_cases h3 : v 3 ∈ A <;> by_cases h4 : v 4 ∈ A <;> by_cases h5 : v 5 ∈ A <;>
      by_cases ha' : a ∈ A <;> by_cases hb' : b ∈ A <;> simp_all
  apply bipc6c8_cycle8 (v 0) a (v 2) (v 1) b (v 3) (v 4) (v 5) _ ha0 ha2.symm e12.symm hb1 hb3.symm
    e34 e45 e50 hC8
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
  and_intros
  all_goals first
    | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
    | exact G.ne_of_adj ‹_› | exact (G.ne_of_adj ‹_›).symm | (intro h; rw [h] at side; simp only [iff_not_self, false_and, and_false] at side)

theorem bipc6c8_claim3_mirror {V : Type*} (G : SimpleGraph V) (v : Fin 6 → V)
    (hv : EvenCycleTuran.BipC6C8.IsHexagon G v) :
    EvenCycleTuran.BipC6C8.IsHexagon G (fun i => v (2 - i)) := by
  refine ⟨hv.1.comp (sub_right_injective (b := (2 : Fin 6))), fun i => ?_⟩
  have h := hv.2 (2 - i - 1)
  have e1 : (2 - i - 1 + 1 : Fin 6) = 2 - i := by abel
  have e2 : (2 - (i + 1) : Fin 6) = 2 - i - 1 := by abel
  rw [e1] at h
  simp only [e2]
  exact h.symm

theorem bipc6c8_claim3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (v : Fin 6 → V) (hv : EvenCycleTuran.BipC6C8.IsHexagon G v)
    (hfat : EvenCycleTuran.BipC6C8.IsFatPair G {v 0, v 2}) :
    ¬ EvenCycleTuran.BipC6C8.IsFatPair G {v 1, v 3} ∧
      ¬ EvenCycleTuran.BipC6C8.IsFatPair G {v 1, v 5} := by
  refine ⟨bipc6c8_claim3_aux G A B hAB hC8 v hv hfat, ?_⟩
  have h := bipc6c8_claim3_aux G A B hAB hC8 _ (bipc6c8_claim3_mirror G v hv)
  have e0 : (2 - 0 : Fin 6) = 2 := by decide
  have e1 : (2 - 1 : Fin 6) = 1 := by decide
  have e2 : (2 - 2 : Fin 6) = 0 := by decide
  have e3 : (2 - 3 : Fin 6) = 5 := by decide
  simp only [e0, e1, e2, e3] at h
  rw [Finset.pair_comm (v 2) (v 0)] at h
  exact h hfat

open EvenCycleTuran.BipC6C8

theorem bipc6c8_bip_symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : IsBipartition G A B) : IsBipartition G B A :=
  ⟨hAB.1.symm, by rw [Finset.union_comm]; exact hAB.2.1,
    fun u v h => (hAB.2.2 u v h).symm⟩

theorem bipc6c8_claim4_core {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (v w : Fin 6 → V) (hv : IsFatHexagon G v) (hw : IsFatHexagon G w)
    (h0 : w 0 = v 0) (h2 : w 2 = v 2) (hfat : IsFatPair G {v 0, v 2}) (hA : v 0 ∈ A)
    (d33 : w 3 ≠ v 3) (d35 : w 3 ≠ v 5) (d53 : w 5 ≠ v 3) (d55 : w 5 ≠ v 5) : False := by
  have e01 := hv.1.2 0
  have e12 := hv.1.2 1
  have e23 := hv.1.2 2
  have e34 := hv.1.2 3
  have e45 := hv.1.2 4
  have e50 := hv.1.2 5
  have f23 := hw.1.2 2
  have f34 := hw.1.2 3
  have f45 := hw.1.2 4
  have f50 := hw.1.2 5
  simp only [Fin.isValue, Fin.reduceAdd] at e01 e12 e23 e34 e45 e50 f23 f34 f45 f50
  rw [h2] at f23
  rw [h0] at f50
  have dv : ∀ i j : Fin 6, i ≠ j → v i ≠ v j := fun i j h e => h (hv.1.1 e)
  have dw : ∀ i j : Fin 6, i ≠ j → w i ≠ w j := fun i j h e => h (hw.1.1 e)
  have d02 := dv 0 2 (by decide)
  have d04 := dv 0 4 (by decide)
  have d24 := dv 2 4 (by decide)
  have v35 := dv 3 5 (by decide)
  have w35 := dw 3 5 (by decide)
  have w40 : w 4 ≠ v 0 := h0 ▸ dw 4 0 (by decide)
  have w42 : w 4 ≠ v 2 := h2 ▸ dw 4 2 (by decide)
  have m1 : v 1 ∉ A := (bipc6c8_side hAB e01).mp hA
  have m2 : v 2 ∈ A := by_contra fun h => m1 ((bipc6c8_side hAB e12).mpr h)
  have m3 : v 3 ∉ A := (bipc6c8_side hAB e23).mp m2
  have m4 : v 4 ∈ A := by_contra fun h => m3 ((bipc6c8_side hAB e34).mpr h)
  have m5 : v 5 ∉ A := (bipc6c8_side hAB e45).mp m4
  have n3 : w 3 ∉ A := (bipc6c8_side hAB f23).mp m2
  have n4 : w 4 ∈ A := by_contra fun h => n3 ((bipc6c8_side hAB f34).mpr h)
  have n5 : w 5 ∉ A := (bipc6c8_side hAB f45).mp n4
  by_cases h44 : w 4 = v 4
  · rw [h44] at f34 f45
    have h3 := bipc6c8_claim3 G A B hAB hC8 v hv.1 hfat
    have hf35 : IsFatPair G {v 3, v 5} := by
      rcases hv.2.2 with h | h | h
      · exact absurd h h3.1
      · exact h
      · rw [Finset.pair_comm] at h; exact absurd h h3.2
    obtain ⟨y, hy, hy0, hy2, hy4⟩ := bipc6c8_fresh hf35 (v 0) (v 2) (v 4)
    obtain ⟨hy3, hy5⟩ := bipc6c8_mem_commonNbrs hy
    have my : y ∈ A := by_contra fun h => m3 ((bipc6c8_side hAB hy3).mpr h)
    apply bipc6c8_cycle8 y (v 3) (v 2) (w 3) (v 4) (w 5) (v 0) (v 5) _ hy3.symm e23.symm f23
      f34 f45 f50 e50.symm hy5 hC8
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
    and_intros
    all_goals first
      | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
      | exact bipc6c8_ne_of_side (by assumption) (by assumption)
      | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm
  · apply bipc6c8_cycle8 (v 2) (v 3) (v 4) (v 5) (v 0) (w 5) (w 4) (w 3) _ e23 e34 e45 e50
      f50.symm f45.symm f34.symm f23.symm hC8
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
    and_intros
    all_goals first
      | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
      | exact bipc6c8_ne_of_side (by assumption) (by assumption)
      | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm

theorem bipc6c8_claim4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (v w : Fin 6 → V) (hv : EvenCycleTuran.BipC6C8.IsFatHexagon G v)
    (hw : EvenCycleTuran.BipC6C8.IsFatHexagon G w)
    (h0 : w 0 = v 0) (h2 : w 2 = v 2) (hfat : EvenCycleTuran.BipC6C8.IsFatPair G {v 0, v 2}) :
    (({v 3, v 5} : Finset V) ∩ {w 3, w 5}).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hm : ∀ x, x ∈ ({v 3, v 5} : Finset V) → x ∈ ({w 3, w 5} : Finset V) → False :=
    fun x h1 h2 => by
      have : x ∈ ({v 3, v 5} : Finset V) ∩ {w 3, w 5} := Finset.mem_inter.mpr ⟨h1, h2⟩
      rw [hne] at this; simp at this
  have d33 : w 3 ≠ v 3 := fun e => hm (v 3) (by simp) (by simp [← e])
  have d35 : w 3 ≠ v 5 := fun e => hm (v 5) (by simp) (by simp [← e])
  have d53 : w 5 ≠ v 3 := fun e => hm (v 3) (by simp) (by simp [← e])
  have d55 : w 5 ≠ v 5 := fun e => hm (v 5) (by simp) (by simp [← e])
  by_cases hA : v 0 ∈ A
  · exact bipc6c8_claim4_core G A B hAB hC8 v w hv hw h0 h2 hfat hA d33 d35 d53 d55
  · have hB : v 0 ∈ B := by
      have := hAB.2.1 ▸ Finset.mem_univ (v 0)
      rcases Finset.mem_union.mp this with h | h
      · exact absurd h hA
      · exact h
    exact bipc6c8_claim4_core G B A (bipc6c8_bip_symm hAB) hC8 v w hv hw h0 h2 hfat hB
      d33 d35 d53 d55

theorem bipc6c8_obs1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (v w : Fin 6 → V) (hv : EvenCycleTuran.BipC6C8.IsFatHexagon G v)
    (hw : EvenCycleTuran.BipC6C8.IsFatHexagon G w)
    (h0 : w 0 = v 0) (h2 : w 2 = v 2) (h3 : w 3 = v 3) (hA : v 0 ∈ A)
    (hfat13 : EvenCycleTuran.BipC6C8.IsFatPair G {v 0, v 2})
    (hfat46 : EvenCycleTuran.BipC6C8.IsFatPair G {v 3, v 5})
    (hfat46' : EvenCycleTuran.BipC6C8.IsFatPair G {v 3, w 5}) (hne : v 5 ≠ w 5) :
    (EvenCycleTuran.BipC6C8.commonNbrs G {v 3, v 5} ∩
      EvenCycleTuran.BipC6C8.commonNbrs G {v 3, w 5}) \ {v 0, v 2} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hx
  obtain ⟨⟨hx35, hx3w⟩, hx0, hx2⟩ := hx
  obtain ⟨hx3, hx5⟩ := bipc6c8_mem_commonNbrs hx35
  obtain ⟨-, hxw⟩ := bipc6c8_mem_commonNbrs hx3w
  obtain ⟨y, hy, hyx, hy0, hy2⟩ := bipc6c8_fresh hfat46 x (v 0) (v 2)
  obtain ⟨hy3, hy5⟩ := bipc6c8_mem_commonNbrs hy
  obtain ⟨c, hc, hcw, hc3, hc5⟩ := bipc6c8_fresh hfat13 (w 5) (v 3) (v 5)
  obtain ⟨hc0, hc2⟩ := bipc6c8_mem_commonNbrs hc
  have hw50 : G.Adj (w 5) (v 0) := by have := hw.1.2 5; rwa [show (5 + 1 : Fin 6) = 0 from rfl, h0] at this
  have hw53 : w 5 ≠ v 3 := by rw [← h3]; exact fun e => absurd (hw.1.1 e) (by decide)
  have e01 := hv.1.2 0
  have e12 := hv.1.2 1
  have e23 := hv.1.2 2
  have e34 := hv.1.2 3
  have e45 := hv.1.2 4
  simp only [Fin.isValue, Fin.reduceAdd] at e01 e12 e23 e34 e45
  have d02 : v 0 ≠ v 2 := fun e => absurd (hv.1.1 e) (by decide)
  have d35 : v 3 ≠ v 5 := fun e => absurd (hv.1.1 e) (by decide)
  have m1 : v 1 ∉ A := (bipc6c8_side hAB e01).mp hA
  have m2 : v 2 ∈ A := by_contra fun h => m1 ((bipc6c8_side hAB e12).mpr h)
  have m3 : v 3 ∉ A := (bipc6c8_side hAB e23).mp m2
  have m4 : v 4 ∈ A := by_contra fun h => m3 ((bipc6c8_side hAB e34).mpr h)
  have m5 : v 5 ∉ A := (bipc6c8_side hAB e45).mp m4
  have mc : c ∉ A := (bipc6c8_side hAB hc0).mp hA
  have mw : w 5 ∉ A := fun h => (bipc6c8_side hAB hw50).mp h hA
  have mx : x ∈ A := by_contra fun h => m3 ((bipc6c8_side hAB hx3).mpr h)
  have my : y ∈ A := by_contra fun h => m3 ((bipc6c8_side hAB hy3).mpr h)
  apply bipc6c8_cycle8 x (w 5) (v 0) c (v 2) (v 3) y (v 5) _ hxw.symm hw50 hc0 hc2.symm e23 hy3
    hy5.symm hx5 hC8
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
  and_intros
  all_goals first
    | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
    | exact bipc6c8_ne_of_side (by assumption) (by assumption)
    | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm

theorem bipc6c8_hex_rot {V : Type*} {G : SimpleGraph V} {u : Fin 6 → V} (hu : IsHexagon G u)
    (i : Fin 6) : IsHexagon G (fun k => u (i + k)) := by
  refine ⟨hu.1.comp (add_right_injective i), fun k => ?_⟩
  have h := hu.2 (i + k)
  simpa only [add_assoc] using h

theorem bipc6c8_hex_neg {V : Type*} {G : SimpleGraph V} {u : Fin 6 → V} (hu : IsHexagon G u) :
    IsHexagon G (fun k => u (-k)) := by
  refine ⟨hu.1.comp neg_injective, fun k => ?_⟩
  have h := hu.2 (-(k + 1))
  have e : (-(k + 1) + 1 : Fin 6) = -k := by abel
  rw [e] at h
  exact h.symm

theorem bipc6c8_parity {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : IsBipartition G A B) {v : Fin 6 → V} (hv : IsHexagon G v)
    (hA : v 0 ∈ A) : v 1 ∉ A ∧ v 2 ∈ A ∧ v 3 ∉ A ∧ v 4 ∈ A ∧ v 5 ∉ A := by
  have e01 := hv.2 0
  have e12 := hv.2 1
  have e23 := hv.2 2
  have e34 := hv.2 3
  have e45 := hv.2 4
  simp only [Fin.isValue, Fin.reduceAdd] at e01 e12 e23 e34 e45
  have m1 : v 1 ∉ A := (bipc6c8_side hAB e01).mp hA
  have m2 : v 2 ∈ A := by_contra fun h => m1 ((bipc6c8_side hAB e12).mpr h)
  have m3 : v 3 ∉ A := (bipc6c8_side hAB e23).mp m2
  have m4 : v 4 ∈ A := by_contra fun h => m3 ((bipc6c8_side hAB e34).mpr h)
  have m5 : v 5 ∉ A := (bipc6c8_side hAB e45).mp m4
  exact ⟨m1, m2, m3, m4, m5⟩

/-- On a normalized hexagon (`v0 = a`, `v2 = b`), a fat pair of `B` on it is `{v3, v5}`. -/
theorem bipc6c8_finish {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (v : Fin 6 → V) (hv : IsHexagon G v) (hA : v 0 ∈ A) (hfat : IsFatPair G {v 0, v 2})
    (q : Finset V) (hqB : q ⊆ B) (hq : IsFatPair G q) (hsub : ∀ y ∈ q, y ∈ Set.range v) :
    q = {v 3, v 5} := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := bipc6c8_parity hAB hv hA
  have h3 := bipc6c8_claim3 G A B hAB hC8 v hv hfat
  have odd : ∀ y ∈ q, y = v 1 ∨ y = v 3 ∨ y = v 5 := by
    intro y hy
    have hyA : y ∉ A := fun h => Finset.disjoint_left.mp hAB.1 h (hqB hy)
    obtain ⟨k, rfl⟩ := hsub y hy
    fin_cases k <;> simp_all
  obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hq.1
  have hy := odd y (by simp)
  have hz := odd z (by simp)
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hyz
    | exact absurd hq h3.1
    | exact absurd hq h3.2
    | (rw [Finset.pair_comm] at hq; exact absurd hq h3.1)
    | (rw [Finset.pair_comm] at hq; exact absurd hq h3.2)
    | rfl
    | exact Finset.pair_comm _ _

theorem bipc6c8_normalize {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (a b : V) (hab : a ≠ b) (haA : a ∈ A) (hbA : b ∈ A) (hp : IsFatPair G {a, b})
    (q : Finset V) (hqB : q ⊆ B) (hq : IsFatPair G q) (u : Fin 6 → V) (hu : IsHexagon G u)
    (hsub : (({a, b} ∪ q : Finset V) : Set V) ⊆ Set.range u) :
    ∃ v : Fin 6 → V, IsHexagon G v ∧ v 0 = a ∧ v 2 = b ∧ q = {v 3, v 5} := by
  have hmem : ∀ y ∈ ({a, b} ∪ q : Finset V), y ∈ Set.range u := fun y hy => hsub hy
  obtain ⟨i, hi⟩ := hmem a (by simp)
  obtain ⟨j, hj⟩ := hmem b (by simp)
  set w : Fin 6 → V := fun k => u (i + k) with hwdef
  have hw : IsHexagon G w := bipc6c8_hex_rot hu i
  have hw0 : w 0 = a := by simp [w, hi]
  have hrw : ∀ y ∈ q, y ∈ Set.range w := by
    intro y hy
    obtain ⟨k, rfl⟩ := hmem y (by simp [hy])
    exact ⟨k - i, by simp [w]⟩
  obtain ⟨m1, m2, m3, m4, m5⟩ := bipc6c8_parity hAB hw (hw0 ▸ haA)
  have hd : w (j - i) = b := by simp [w, hj]
  generalize j - i = d at hd
  fin_cases d
  · exact absurd (hw0.symm.trans hd) hab
  · exact absurd (hd ▸ hbA) m1
  · refine ⟨w, hw, hw0, hd, ?_⟩
    exact bipc6c8_finish G A B hAB hC8 w hw (hw0 ▸ haA) (by rw [hw0]; exact hd ▸ hp) q hqB hq hrw
  · exact absurd (hd ▸ hbA) m3
  · set v : Fin 6 → V := fun k => w (-k) with hvdef
    have hv : IsHexagon G v := bipc6c8_hex_neg hw
    have hv0 : v 0 = a := by simp [v, hw0]
    have hv2 : v 2 = b := by simp only [v]; exact hd
    have hrv : ∀ y ∈ q, y ∈ Set.range v := by
      intro y hy
      obtain ⟨k, rfl⟩ := hrw y hy
      exact ⟨-k, by simp [v]⟩
    refine ⟨v, hv, hv0, hv2, ?_⟩
    exact bipc6c8_finish G A B hAB hC8 v hv (hv0 ▸ haA) (by rw [hv0, hv2]; exact hp) q hqB hq hrv
  · exact absurd (hd ▸ hbA) m5

theorem bipc6c8_nbrs_sub {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : IsBipartition G A B) {q : Finset V} (hqB : q ⊆ B)
    (hq : q.Nonempty) : commonNbrs G q ⊆ A := by
  classical
  intro z hz
  obtain ⟨y, hy⟩ := hq
  have hadj : G.Adj y z := by
    unfold commonNbrs at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact hz y hy
  rcases hAB.2.2 y z hadj with ⟨hyA, -⟩ | ⟨-, hzA⟩
  · exact absurd (hqB hy) (Finset.disjoint_left.mp hAB.1 hyA)
  · exact hzA

/-- Fat pairs sharing the vertex `v3 = x` on normalized hexagons have disjoint `N(q) \ {c, d}`. -/
theorem bipc6c8_part_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (c d x : V) (hcA : c ∈ A) (hp : IsFatPair G {c, d}) (S : Finset (Finset V))
    (hS : ∀ q ∈ S, q ⊆ B ∧ IsFatPair G q ∧
      ∃ v : Fin 6 → V, IsHexagon G v ∧ v 0 = c ∧ v 2 = d ∧ q = {v 3, v 5} ∧ v 3 = x) :
    ∑ q ∈ S, (commonNbrs G q \ {c, d}).card ≤ A.card := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    refine Finset.biUnion_subset.mpr fun q hq => ?_
    obtain ⟨hqB, hqf, -⟩ := hS q hq
    exact (Finset.sdiff_subset).trans (bipc6c8_nbrs_sub hAB hqB
      (Finset.card_pos.mp (by rw [hqf.1]; omega)))
  · intro q hq q' hq' hne
    obtain ⟨-, hqf, v, hv, hv0, hv2, rfl, hv3⟩ := hS q hq
    obtain ⟨-, hqf', w, hw, hw0, hw2, rfl, hw3⟩ := hS q' hq'
    have hfv : IsFatHexagon G v := ⟨hv, Or.inl (by rw [hv0, hv2]; exact hp), Or.inr (Or.inl hqf)⟩
    have hfw : IsFatHexagon G w := ⟨hw, Or.inl (by rw [hw0, hw2]; exact hp), Or.inr (Or.inl hqf')⟩
    have h33 : w 3 = v 3 := hw3.trans hv3.symm
    have hne5 : v 5 ≠ w 5 := fun e => hne (by rw [h33, e])
    have key := bipc6c8_obs1 G A B hAB hC8 v w hfv hfw (hw0.trans hv0.symm) (hw2.trans hv2.symm)
      h33 (hv0 ▸ hcA) (by rw [hv0, hv2]; exact hp) hqf (by rw [← h33]; exact hqf') hne5
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz hz'
    have : z ∈ (commonNbrs G {v 3, v 5} ∩ commonNbrs G {v 3, w 5}) \ {v 0, v 2} := by
      rw [hv0, hv2]
      rw [h33] at hz'
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hz hz' ⊢
      exact ⟨⟨hz.1, hz'.1⟩, hz.2⟩
    rw [key] at this
    simp at this

theorem bipc6c8_main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (a b : V) (hab : a ≠ b) (haA : a ∈ A) (hbA : b ∈ A) (hp : IsFatPair G {a, b})
    (S : Finset (Finset V))
    (hS : ∀ q ∈ S, q ⊆ B ∧ IsFatPair G q ∧
      ∃ v : Fin 6 → V, IsHexagon G v ∧ v 0 = a ∧ v 2 = b ∧ q = {v 3, v 5}) :
    ∑ q ∈ S, (commonNbrs G q).card ≤ 4 * Fintype.card V := by
  classical
  have hn : A.card + B.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hAB.1, hAB.2.1]; exact le_refl _
  rcases S.eq_empty_or_nonempty with rfl | ⟨q0, hq0⟩
  · simp
  obtain ⟨-, hq0f, v0, hv0, hv00, hv02, hq0v⟩ := hS q0 hq0
  have hfv0 : IsFatHexagon G v0 :=
    ⟨hv0, Or.inl (by rw [hv00, hv02]; exact hp), Or.inr (Or.inl (hq0v ▸ hq0f))⟩
  have meet : ∀ q ∈ S, v0 3 ∈ q ∨ v0 5 ∈ q := by
    intro q hq
    obtain ⟨-, hqf, w, hw, hw0, hw2, rfl⟩ := hS q hq
    have hfw : IsFatHexagon G w :=
      ⟨hw, Or.inl (by rw [hw0, hw2]; exact hp), Or.inr (Or.inl hqf)⟩
    obtain ⟨y, hy⟩ := bipc6c8_claim4 G A B hAB hC8 v0 w hfv0 hfw (hw0.trans hv00.symm)
      (hw2.trans hv02.symm) (by rw [hv00, hv02]; exact hp)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy
    obtain ⟨h1 | h1, h2⟩ := hy
    · left; rw [← h1]; simpa using h2
    · right; rw [← h1]; simpa using h2
  have K : ∀ x, ∑ q ∈ S.filter (fun q => x ∈ q), (commonNbrs G q).card ≤
      2 * A.card + 2 * B.card := by
    intro x
    set F := S.filter (fun q => x ∈ q) with hF
    have h1 : ∑ q ∈ F, (commonNbrs G q).card ≤
        ∑ q ∈ F, ((commonNbrs G q \ {a, b}).card + 2) := by
      refine Finset.sum_le_sum fun q _ => ?_
      refine (Finset.card_le_card_sdiff_add_card (t := {a, b})).trans ?_
      rw [Finset.card_pair hab]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    have hT1 := bipc6c8_part_sum G A B hAB hC8 a b x haA hp
      (F.filter fun q => ∃ v : Fin 6 → V, IsHexagon G v ∧ v 0 = a ∧ v 2 = b ∧
        q = {v 3, v 5} ∧ v 3 = x) (by
        intro q hq
        rw [Finset.mem_filter] at hq
        obtain ⟨hqB, hqf, -⟩ := hS q (Finset.mem_filter.mp hq.1).1
        exact ⟨hqB, hqf, hq.2⟩)
    have hT2 := bipc6c8_part_sum G A B hAB hC8 b a x hbA (by rw [Finset.pair_comm]; exact hp)
      (F.filter fun q => ∃ v : Fin 6 → V, IsHexagon G v ∧ v 0 = b ∧ v 2 = a ∧
        q = {v 3, v 5} ∧ v 3 = x) (by
        intro q hq
        rw [Finset.mem_filter] at hq
        obtain ⟨hqB, hqf, -⟩ := hS q (Finset.mem_filter.mp hq.1).1
        exact ⟨hqB, hqf, hq.2⟩)
    rw [Finset.pair_comm b a] at hT2
    have cover : F ⊆ (F.filter fun q => ∃ v : Fin 6 → V, IsHexagon G v ∧ v 0 = a ∧ v 2 = b ∧
        q = {v 3, v 5} ∧ v 3 = x) ∪ (F.filter fun q => ∃ v : Fin 6 → V, IsHexagon G v ∧
        v 0 = b ∧ v 2 = a ∧ q = {v 3, v 5} ∧ v 3 = x) := by
      intro q hq
      have hq' := hq
      rw [hF, Finset.mem_filter] at hq'
      obtain ⟨-, -, v, hv, hv0, hv2, rfl⟩ := hS q hq'.1
      have hx := hq'.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq, v, hv, hv0, hv2, rfl, rfl⟩))
      · refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨hq, fun k => v (2 - k), bipc6c8_claim3_mirror G v hv, ?_, ?_, ?_, ?_⟩))
        · simpa using hv2
        · simpa using hv0
        · have e3 : (2 - 3 : Fin 6) = 5 := by decide
          have e5 : (2 - 5 : Fin 6) = 3 := by decide
          simp only [e3, e5]
          exact Finset.pair_comm _ _
        · have e3 : (2 - 3 : Fin 6) = 5 := by decide
          simp only [e3]
    have hsum : ∑ q ∈ F, (commonNbrs G q \ {a, b}).card ≤ 2 * A.card := by
      refine (Finset.sum_le_sum_of_subset cover).trans ?_
      have := Finset.sum_union_inter (f := fun q => (commonNbrs G q \ {a, b}).card)
        (s₁ := F.filter fun q => ∃ v : Fin 6 → V, IsHexagon G v ∧ v 0 = a ∧ v 2 = b ∧
          q = {v 3, v 5} ∧ v 3 = x)
        (s₂ := F.filter fun q => ∃ v : Fin 6 → V, IsHexagon G v ∧ v 0 = b ∧ v 2 = a ∧
          q = {v 3, v 5} ∧ v 3 = x)
      omega
    have hFB : F.card ≤ B.card := by
      have hsub : F ⊆ B.image (fun y => ({x, y} : Finset V)) := by
        intro q hq
        rw [hF, Finset.mem_filter] at hq
        obtain ⟨hqB, hqf, -⟩ := hS q hq.1
        obtain ⟨y, z, -, rfl⟩ := Finset.card_eq_two.mp hqf.1
        have hx := hq.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_image]
        rcases hx with rfl | rfl
        · exact ⟨z, hqB (by simp), rfl⟩
        · exact ⟨y, hqB (by simp), Finset.pair_comm _ _⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  calc ∑ q ∈ S, (commonNbrs G q).card
      ≤ ∑ q ∈ S.filter (fun q => v0 3 ∈ q) ∪ S.filter (fun q => v0 5 ∈ q),
          (commonNbrs G q).card := by
        refine Finset.sum_le_sum_of_subset fun q hq => ?_
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases meet q hq with h | h
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr ⟨hq, h⟩
    _ ≤ ∑ q ∈ S.filter (fun q => v0 3 ∈ q), (commonNbrs G q).card +
          ∑ q ∈ S.filter (fun q => v0 5 ∈ q), (commonNbrs G q).card := by
        rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
    _ ≤ 4 * Fintype.card V := by have := K (v0 3); have := K (v0 5); omega

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (p : Finset V) (hpA : p ⊆ A) (hp : EvenCycleTuran.BipC6C8.IsFatPair G p) :
    EvenCycleTuran.BipC6C8.gSum G B p ≤ 4 * Fintype.card V := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp.1
  have haA : a ∈ A := hpA (by simp)
  have hbA : b ∈ A := hpA (by simp)
  unfold gSum
  apply bipc6c8_main G A B hAB hC8 a b hab haA hbA hp
  intro q hq
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hq
  obtain ⟨⟨hqB, -⟩, hqf, u, hu, hsub⟩ := hq
  exact ⟨hqB, hqf, bipc6c8_normalize G A B hAB hC8 a b hab haA hbA hp q hqB hqf u hu.1 hsub⟩
