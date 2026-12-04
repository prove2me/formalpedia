-- Prove2me | solution 1 for EvenCycleTuran.BipC6C8.claim_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:30:12.835833+00:00
-- url     : https://prove2.me/submissions/76a83265-a2d7-49a4-a97d-c39881d49f2f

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


open EvenCycleTuran.BipC6C8

theorem bipc6c8_inA {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : IsBipartition G A B) {x y : V} (h : G.Adj x y) (hx : x ∉ A) :
    y ∈ A := by
  by_contra hy; exact hx ((bipc6c8_side hAB h).mpr hy)

/-- A fourth class-`A` vertex `e` joined to `a` through `t` and to `b` through `s`. -/
theorem bipc6c8_c5_core {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    {a b c x y e t s : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (he : e ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c)
    (hxy : x ≠ y) (hxa : G.Adj a x) (hxb : G.Adj b x) (hxc : G.Adj c x)
    (hya : G.Adj a y) (hyb : G.Adj b y) (hyc : G.Adj c y)
    (hfab : IsFatPair G {a, b}) (hfac : IsFatPair G {a, c})
    (hat : G.Adj a t) (het : G.Adj e t) (hes : G.Adj e s) (hbs : G.Adj b s) (hts : t ≠ s) :
    False := by
  have mx : x ∉ A := (bipc6c8_side hAB hxa).mp ha
  have my : y ∉ A := (bipc6c8_side hAB hya).mp ha
  have mt : t ∉ A := (bipc6c8_side hAB hat).mp ha
  have ms : s ∉ A := (bipc6c8_side hAB hbs).mp hb
  by_cases htx : t = x
  · rw [htx] at het hts
    by_cases hsy : s = y
    · rw [hsy] at hes
      obtain ⟨z, hz, hzx, hzy, -⟩ := bipc6c8_fresh hfab x y x
      obtain ⟨haz, hbz⟩ := bipc6c8_mem_commonNbrs hz
      obtain ⟨w, hw, hwx, hwy, hwz⟩ := bipc6c8_fresh hfac x y z
      obtain ⟨haw, hcw⟩ := bipc6c8_mem_commonNbrs hw
      have mz : z ∉ A := (bipc6c8_side hAB haz).mp ha
      have mw : w ∉ A := (bipc6c8_side hAB haw).mp ha
      apply bipc6c8_cycle8 e x b z a w c y _ het hxb.symm hbz haz.symm haw hcw.symm hyc
        hes.symm hC8
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
      and_intros
      all_goals first
        | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
        | exact bipc6c8_ne_of_side (by assumption) (by assumption)
        | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm
    · obtain ⟨z, hz, hzx, hzy, hzs⟩ := bipc6c8_fresh hfac x y s
      obtain ⟨haz, hcz⟩ := bipc6c8_mem_commonNbrs hz
      have mz : z ∉ A := (bipc6c8_side hAB haz).mp ha
      apply bipc6c8_cycle8 e x a z c y b s _ het hxa.symm haz hcz.symm hyc hyb.symm hbs
        hes.symm hC8
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
      and_intros
      all_goals first
        | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
        | exact bipc6c8_ne_of_side (by assumption) (by assumption)
        | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm
  by_cases hty : t = y
  · rw [hty] at het hts
    by_cases hsx : s = x
    · rw [hsx] at hes
      obtain ⟨z, hz, hzx, hzy, -⟩ := bipc6c8_fresh hfab x y x
      obtain ⟨haz, hbz⟩ := bipc6c8_mem_commonNbrs hz
      obtain ⟨w, hw, hwx, hwy, hwz⟩ := bipc6c8_fresh hfac x y z
      obtain ⟨haw, hcw⟩ := bipc6c8_mem_commonNbrs hw
      have mz : z ∉ A := (bipc6c8_side hAB haz).mp ha
      have mw : w ∉ A := (bipc6c8_side hAB haw).mp ha
      apply bipc6c8_cycle8 e y b z a w c x _ het hyb.symm hbz haz.symm haw hcw.symm hxc
        hes.symm hC8
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
      and_intros
      all_goals first
        | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
        | exact bipc6c8_ne_of_side (by assumption) (by assumption)
        | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm
    · obtain ⟨z, hz, hzx, hzy, hzs⟩ := bipc6c8_fresh hfac x y s
      obtain ⟨haz, hcz⟩ := bipc6c8_mem_commonNbrs hz
      have mz : z ∉ A := (bipc6c8_side hAB haz).mp ha
      apply bipc6c8_cycle8 e y a z c x b s _ het hya.symm haz hcz.symm hxc hxb.symm hbs
        hes.symm hC8
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
      and_intros
      all_goals first
        | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
        | exact bipc6c8_ne_of_side (by assumption) (by assumption)
        | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm
  by_cases hsx : s = x
  · rw [hsx] at hes hts
    obtain ⟨z, hz, hzx, hzy, hzt⟩ := bipc6c8_fresh hfab x y t
    obtain ⟨haz, hbz⟩ := bipc6c8_mem_commonNbrs hz
    have mz : z ∉ A := (bipc6c8_side hAB haz).mp ha
    apply bipc6c8_cycle8 e t a z b y c x _ het hat.symm haz hbz.symm hyb hyc.symm hxc
      hes.symm hC8
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
    and_intros
    all_goals first
      | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
      | exact bipc6c8_ne_of_side (by assumption) (by assumption)
      | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm
  by_cases hsy : s = y
  · rw [hsy] at hes hts
    obtain ⟨z, hz, hzx, hzy, hzt⟩ := bipc6c8_fresh hfab x y t
    obtain ⟨haz, hbz⟩ := bipc6c8_mem_commonNbrs hz
    have mz : z ∉ A := (bipc6c8_side hAB haz).mp ha
    apply bipc6c8_cycle8 e t a z b x c y _ het hat.symm haz hbz.symm hxb hxc.symm hyc
      hes.symm hC8
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
    and_intros
    all_goals first
      | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
      | exact bipc6c8_ne_of_side (by assumption) (by assumption)
      | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm
  apply bipc6c8_cycle8 c x a t e s b y _ hxc hxa.symm hat het.symm hes hbs.symm hyb hyc.symm hC8
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
  and_intros
  all_goals first
    | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
    | exact bipc6c8_ne_of_side (by assumption) (by assumption)
    | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm

/-- The hexagon `a t e s b u` through `a, b`: either `e` or a vertex of a fat `B`-pair
of the hexagon is the fourth class-`A` vertex. -/
theorem bipc6c8_c5_hex {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    {a b c x y e t s u : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (he : e ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hea : e ≠ a) (heb : e ≠ b)
    (hxy : x ≠ y) (hxa : G.Adj a x) (hxb : G.Adj b x) (hxc : G.Adj c x)
    (hya : G.Adj a y) (hyb : G.Adj b y) (hyc : G.Adj c y)
    (hfab : IsFatPair G {a, b}) (hfac : IsFatPair G {a, c})
    (hat : G.Adj a t) (het : G.Adj e t) (hes : G.Adj e s) (hbs : G.Adj b s)
    (hbu : G.Adj b u) (hau : G.Adj a u) (hts : t ≠ s) (htu : t ≠ u) (hsu : s ≠ u)
    (hfat : IsFatPair G {t, s} ∨ IsFatPair G {s, u} ∨ IsFatPair G {u, t}) : False := by
  by_cases hec : e = c
  · have mt : t ∉ A := (bipc6c8_side hAB hat).mp ha
    have ms : s ∉ A := (bipc6c8_side hAB hbs).mp hb
    have mu : u ∉ A := (bipc6c8_side hAB hau).mp ha
    rcases hfat with h | h | h
    · obtain ⟨f, hf, hfa, hfb, hfc⟩ := bipc6c8_fresh h a b c
      obtain ⟨htf, hsf⟩ := bipc6c8_mem_commonNbrs hf
      exact bipc6c8_c5_core hAB hC8 ha hb hc (bipc6c8_inA hAB htf mt) hab hac hbc hfa hfb hfc
        hxy hxa hxb hxc hya hyb hyc hfab hfac hat htf.symm hsf.symm hbs hts
    · obtain ⟨f, hf, hfa, hfb, hfc⟩ := bipc6c8_fresh h a b c
      obtain ⟨hsf, huf⟩ := bipc6c8_mem_commonNbrs hf
      exact bipc6c8_c5_core hAB hC8 ha hb hc (bipc6c8_inA hAB hsf ms) hab hac hbc hfa hfb hfc
        hxy hxa hxb hxc hya hyb hyc hfab hfac hau huf.symm hsf.symm hbs hsu.symm
    · obtain ⟨f, hf, hfa, hfb, hfc⟩ := bipc6c8_fresh h a b c
      obtain ⟨huf, htf⟩ := bipc6c8_mem_commonNbrs hf
      exact bipc6c8_c5_core hAB hC8 ha hb hc (bipc6c8_inA hAB htf mt) hab hac hbc hfa hfb hfc
        hxy hxa hxb hxc hya hyb hyc hfab hfac hat htf.symm huf.symm hbu htu
  · exact bipc6c8_c5_core hAB hC8 ha hb hc he hab hac hbc hea heb hec hxy hxa hxb hxc hya hyb
      hyc hfab hfac hat het hes hbs hts

theorem bipc6c8_rot {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : Fin 6 → V} (hv : IsFatHexagon G v) (r : Fin 6) :
    IsFatHexagon G (fun k => v (k + r)) := by
  refine ⟨⟨hv.1.1.comp (add_left_injective r), fun k => ?_⟩, ?_⟩
  · have := hv.1.2 (k + r)
    rwa [show k + r + 1 = k + 1 + r by abel] at this
  · obtain ⟨-, h1, h2⟩ := hv
    fin_cases r <;> simp only [Fin.isValue, Fin.reduceAdd, Fin.reduceFinMk, add_zero] <;> tauto

/-- The shared-vertex case with `a = v 0` and `b = v m` on a fat hexagon `v`. -/
theorem bipc6c8_c5_canon {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    {v : Fin 6 → V} (hv : IsFatHexagon G v) (m : Fin 6) {c x y : V}
    (ha : v 0 ∈ A) (hb : v m ∈ A) (hc : c ∈ A) (hab : v 0 ≠ v m) (hac : v 0 ≠ c)
    (hbc : v m ≠ c) (hxy : x ≠ y) (hxa : G.Adj (v 0) x) (hxb : G.Adj (v m) x)
    (hxc : G.Adj c x) (hya : G.Adj (v 0) y) (hyb : G.Adj (v m) y) (hyc : G.Adj c y)
    (hfab : IsFatPair G {v 0, v m}) (hfac : IsFatPair G {v 0, c}) : False := by
  have e01 := hv.1.2 0
  have e12 := hv.1.2 1
  have e23 := hv.1.2 2
  have e34 := hv.1.2 3
  have e45 := hv.1.2 4
  have e50 := hv.1.2 5
  simp only [Fin.isValue, Fin.reduceAdd] at e01 e12 e23 e34 e45 e50
  have d : ∀ i j : Fin 6, i ≠ j → v i ≠ v j := fun i j h e => h (hv.1.1 e)
  have m1 : v 1 ∉ A := (bipc6c8_side hAB e01).mp ha
  have m3 : v 3 ∉ A := (bipc6c8_side hAB e23).mp (bipc6c8_inA hAB e12 m1)
  have m5 : v 5 ∉ A := fun h => (bipc6c8_side hAB e50).mp h ha
  have h2 := hv.2.2
  fin_cases m
  · exact hab rfl
  · exact m1 hb
  · simp only [Fin.isValue, Fin.reduceFinMk] at *
    refine bipc6c8_c5_hex hAB hC8 ha hb hc (bipc6c8_inA hAB e34 m3) hab hac hbc
      (d 4 0 (by decide)) (d 4 2 (by decide)) hxy hxa hxb hxc hya hyb hyc hfab hfac
      e50.symm e45 e34.symm e23 e12.symm e01 (d 5 3 (by decide)) (d 5 1 (by decide))
      (d 3 1 (by decide)) ?_
    rw [Finset.pair_comm (v 1) (v 3), Finset.pair_comm (v 3) (v 5)] at h2
    rw [Finset.pair_comm (v 1) (v 5)]
    tauto
  · exact m3 hb
  · simp only [Fin.isValue, Fin.reduceFinMk] at *
    exact bipc6c8_c5_hex hAB hC8 ha hb hc (bipc6c8_inA hAB e12 m1) hab hac hbc
      (d 2 0 (by decide)) (d 2 4 (by decide)) hxy hxa hxb hxc hya hyb hyc hfab hfac
      e01 e12.symm e23 e34.symm e45 e50.symm (d 1 3 (by decide)) (d 1 5 (by decide))
      (d 3 5 (by decide)) h2
  · exact m5 hb

theorem bipc6c8_c5_shared {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    {a b c x y : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hxy : x ≠ y) (hxa : G.Adj a x) (hxb : G.Adj b x) (hxc : G.Adj c x)
    (hya : G.Adj a y) (hyb : G.Adj b y) (hyc : G.Adj c y)
    (hfab : IsFatPair G {a, b}) (hfac : IsFatPair G {a, c}) (hC : InFatHexagon G {a, b}) :
    False := by
  obtain ⟨v, hv, hsub⟩ := hC
  obtain ⟨i, rfl⟩ : a ∈ Set.range v := hsub (by simp)
  obtain ⟨j, rfl⟩ : b ∈ Set.range v := hsub (by simp)
  have h := bipc6c8_c5_canon hAB hC8 (bipc6c8_rot hv i) (j - i) (c := c) (x := x) (y := y)
  simp only [zero_add, sub_add_cancel] at h
  exact h ha hb hc hab hac hbc hxy hxa hxb hxc hya hyb hyc hfab hfac

theorem bipc6c8_c5_disjoint {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : IsBipartition G A B) (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    {a b c d x y : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hxy : x ≠ y)
    (hxa : G.Adj a x) (hxc : G.Adj c x) (hyb : G.Adj b y) (hyd : G.Adj d y)
    (hfab : IsFatPair G {a, b}) (hfcd : IsFatPair G {c, d}) : False := by
  have mx : x ∉ A := (bipc6c8_side hAB hxa).mp ha
  have my : y ∉ A := (bipc6c8_side hAB hyb).mp hb
  obtain ⟨z, hz, hzx, hzy, -⟩ := bipc6c8_fresh hfcd x y x
  obtain ⟨hcz, hdz⟩ := bipc6c8_mem_commonNbrs hz
  obtain ⟨w, hw, hwx, hwy, hwz⟩ := bipc6c8_fresh hfab x y z
  obtain ⟨haw, hbw⟩ := bipc6c8_mem_commonNbrs hw
  have mz : z ∉ A := (bipc6c8_side hAB hcz).mp hc
  have mw : w ∉ A := (bipc6c8_side hAB haw).mp ha
  apply bipc6c8_cycle8 a x c z d y b w _ hxa hxc.symm hcz hdz.symm hyd hyb.symm hbw haw.symm hC8
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
  and_intros
  all_goals first
    | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
    | exact bipc6c8_ne_of_side (by assumption) (by assumption)
    | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (p q : Finset V) (hpA : p ⊆ A) (hqA : q ⊆ A) (hpq : p ≠ q)
    (hp : EvenCycleTuran.BipC6C8.IsFatPair G p) (hq : EvenCycleTuran.BipC6C8.IsFatPair G q)
    (hpC : EvenCycleTuran.BipC6C8.InFatHexagon G p)
    (hqC : EvenCycleTuran.BipC6C8.InFatHexagon G q) :
    (EvenCycleTuran.BipC6C8.commonNbrs G p ∩ EvenCycleTuran.BipC6C8.commonNbrs G q).card ≤ 1 := by
  by_contra hlt
  have h1 : 1 < (EvenCycleTuran.BipC6C8.commonNbrs G p ∩
      EvenCycleTuran.BipC6C8.commonNbrs G q).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp.1
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hq.1
  rw [Finset.mem_inter] at hx hy
  obtain ⟨hxa, hxb⟩ := bipc6c8_mem_commonNbrs hx.1
  obtain ⟨hxc, hxd⟩ := bipc6c8_mem_commonNbrs hx.2
  obtain ⟨hya, hyb⟩ := bipc6c8_mem_commonNbrs hy.1
  obtain ⟨hyc, hyd⟩ := bipc6c8_mem_commonNbrs hy.2
  have ha : a ∈ A := hpA (by simp)
  have hb : b ∈ A := hpA (by simp)
  have hc : c ∈ A := hqA (by simp)
  have hd : d ∈ A := hqA (by simp)
  by_cases hca : c = a
  · subst hca
    by_cases hdb : d = b
    · exact hpq (by rw [hdb])
    exact bipc6c8_c5_shared hAB hC8 ha hb hd hab hcd (Ne.symm hdb) hxy hxa hxb hxd hya hyb hyd
      hp hq hpC
  by_cases hcb : c = b
  · subst hcb
    by_cases hda : d = a
    · exact hpq (by rw [hda, Finset.pair_comm])
    rw [Finset.pair_comm] at hp hpC
    exact bipc6c8_c5_shared hAB hC8 hb ha hd (Ne.symm hab) hcd (Ne.symm hda) hxy hxb hxa hxd hyb
      hya hyd hp hq hpC
  by_cases hda : d = a
  · subst hda
    rw [Finset.pair_comm] at hq
    exact bipc6c8_c5_shared hAB hC8 ha hb hc hab (Ne.symm hca) (Ne.symm hcb) hxy hxa hxb hxc hya
      hyb hyc hp hq hpC
  by_cases hdb : d = b
  · subst hdb
    rw [Finset.pair_comm] at hp hpC hq
    exact bipc6c8_c5_shared hAB hC8 hb ha hc (Ne.symm hab) (Ne.symm hcb) (Ne.symm hca) hxy hxb
      hxa hxc hyb hya hyc hp hq hpC
  exact bipc6c8_c5_disjoint hAB hC8 ha hb hc hd hab (Ne.symm hca) (Ne.symm hda) (Ne.symm hcb)
    (Ne.symm hdb) hcd hxy hxa hxc hyb hyd hp hq
