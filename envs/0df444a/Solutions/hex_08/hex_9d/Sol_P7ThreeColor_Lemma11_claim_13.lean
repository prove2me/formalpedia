-- Prove2me | solution 1 for P7ThreeColor.Lemma11.claim_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T22:25:27.709361+00:00
-- url     : https://prove2.me/submissions/75b8496f-8372-40f0-8070-21a89f2633a7

import Mathlib
import Definitions.hex_9d.hex_5b.Def_P7ThreeColor_Lemma11_Setting
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

namespace P7D1

variable {V : Type*} (G : SimpleGraph V)

/-- A walk from `v` to `w`, as a vertex list, all of whose vertices satisfy `T`. -/
def Good (T : V → Prop) (v w : V) (p : List V) : Prop :=
  p.IsChain G.Adj ∧ p.head? = some v ∧ p.getLast? = some w ∧ ∀ x ∈ p, T x

variable {G}

lemma cut_chord {T : V → Prop} {v w : V} {p : List V} (hp : Good G T v w p) {i j : ℕ}
    (hij : i + 2 ≤ j) (hj : j < p.length) (hadj : G.Adj p[i] p[j]) :
    ∃ q, Good G T v w q ∧ q.length < p.length := by
  obtain ⟨hc, hh, hl, hT⟩ := hp
  refine ⟨p.take (i+1) ++ p.drop j, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply List.IsChain.append (hc.take _) (hc.drop _)
    intro x hx y hy
    rw [List.getLast?_take] at hx
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hx
    rw [List.getElem?_eq_getElem (by omega)] at hx
    rw [List.head?_drop, List.getElem?_eq_getElem hj] at hy
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy; exact hadj
  · rw [List.head?_append, List.head?_take]; simp [hh]
  · rw [List.getLast?_append, List.getLast?_drop, if_neg (by omega), hl]; rfl
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hT x (List.mem_of_mem_take h)
    · exact hT x (List.mem_of_mem_drop h)
  · simp; omega

lemma cut_dup {T : V → Prop} {v w : V} {p : List V} (hp : Good G T v w p) {i j : ℕ}
    (hij : i < j) (hj : j < p.length) (heq : p[i] = p[j]) :
    ∃ q, Good G T v w q ∧ q.length < p.length := by
  obtain ⟨hc, hh, hl, hT⟩ := hp
  refine ⟨p.take i ++ p.drop j, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply List.IsChain.append (hc.take _) (hc.drop _)
    intro x hx y hy
    rw [List.getLast?_take] at hx
    split_ifs at hx with h0
    · simp at hx
    rw [List.getElem?_eq_getElem (by omega)] at hx
    rw [List.head?_drop, List.getElem?_eq_getElem hj] at hy
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    rw [← heq]
    have := List.isChain_iff_getElem.1 hc (i-1) (by omega)
    simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] using this
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [List.take_zero, List.nil_append, List.head?_drop, List.getElem?_eq_getElem hj, ← heq,
        ← hh, List.head?_eq_getElem?, List.getElem?_eq_getElem]
    · rw [List.head?_append, List.head?_take, if_neg (by omega)]; simp [hh]
  · rw [List.getLast?_append, List.getLast?_drop, if_neg (by omega), hl]; rfl
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hT x (List.mem_of_mem_take h)
    · exact hT x (List.mem_of_mem_drop h)
  · simp; omega

open StrongPerfectGraph.Main in
lemma minimal_induced {T : V → Prop} {v w : V} {p : List V} (hp : Good G T v w p)
    (hmin : ∀ q, Good G T v w q → p.length ≤ q.length) : IsInducedPath G p := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h; simp [Good] at hp
  · rw [List.nodup_iff_injective_get]
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · obtain ⟨q, hq, hlt⟩ := cut_dup hp h b.2 (by simpa using hab)
      exact absurd (hmin q hq) (by omega)
    · obtain ⟨q, hq, hlt⟩ := cut_dup hp h a.2 (by simpa using hab.symm)
      exact absurd (hmin q hq) (by omega)
  · intro a b
    constructor
    · intro hadj
      by_contra hno
      push Not at hno
      have hab : a.val ≠ b.val := fun h => by
        have : a = b := Fin.ext h
        subst this; exact G.irrefl hadj
      rcases lt_or_gt_of_ne hab with h | h
      · obtain ⟨q, hq, hlt⟩ := cut_chord hp (i := a) (j := b) (by omega) b.2 (by simpa using hadj)
        exact absurd (hmin q hq) (by omega)
      · obtain ⟨q, hq, hlt⟩ := cut_chord hp (i := b) (j := a) (by omega) a.2
          (by simpa using hadj.symm)
        exact absurd (hmin q hq) (by omega)
    · rintro (h | h)
      · have := List.isChain_iff_getElem.1 hp.1 a (by omega)
        simpa [h] using this
      · have := List.isChain_iff_getElem.1 hp.1 b (by omega)
        simpa [h] using (this.symm)

end P7D1

open StrongPerfectGraph.Main in
theorem P7D1.display1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (S : Finset V) (hS : P7ThreeColor.Lemma11.IsSeed G L S)
    (v w : V) (hv : v ∈ P7ThreeColor.Seed.nbhd G S) (hw : w ∈ P7ThreeColor.Seed.nbhd G S)
    (hvw : v ≠ w) (hnadj : ¬ G.Adj v w) :
    ∃ p : List V, IsInducedPath G p ∧ p.head? = some v ∧ p.getLast? = some w ∧
      3 ≤ p.length ∧ ∀ z ∈ p.tail.dropLast, z ∈ S := by
  classical
  let T : V → Prop := fun x => x = v ∨ x = w ∨ x ∈ S
  have hex : ∃ n, ∃ p : List V, P7D1.Good G T v w p ∧ p.length = n := by
    simp only [P7ThreeColor.Seed.nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
    obtain ⟨hvS, s1, hs1, hvs1⟩ := hv
    obtain ⟨hwS, s2, hs2, hws2⟩ := hw
    obtain ⟨q⟩ := hS.connected ⟨s1, hs1⟩ ⟨s2, hs2⟩
    have hl0 : q.support.map Subtype.val ≠ [] := by
      rw [Ne, List.map_eq_nil_iff]; exact q.support_ne_nil
    have hhead : (q.support.map Subtype.val).head? = some s1 := by
      rw [List.head?_map, List.head?_eq_some_head q.support_ne_nil, q.head_support]; rfl
    have hlast : (q.support.map Subtype.val).getLast? = some s2 := by
      rw [List.getLast?_map, List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]; rfl
    have hq : (q.support.map Subtype.val).IsChain G.Adj :=
      (List.isChain_map Subtype.val).2 q.isChain_adj_support
    have hmemS : ∀ x ∈ q.support.map Subtype.val, x ∈ S := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.2
    generalize q.support.map Subtype.val = l at hl0 hhead hlast hq hmemS
    refine ⟨_, v :: (l ++ [w]), ⟨?_, rfl, ?_, ?_⟩, rfl⟩
    · refine List.isChain_cons.2 ⟨?_, hq.append (by simp) ?_⟩
      · intro y hy
        rw [List.head?_append, hhead] at hy
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
        subst hy; exact hvs1
      · intro x hx y hy
        rw [hlast] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy; exact hws2.symm
    · rw [List.getLast?_cons, List.getLast?_append]; simp
    · intro x hx
      rcases List.mem_cons.1 hx with h | h
      · exact Or.inl h
      rcases List.mem_append.1 h with h | h
      · exact Or.inr (Or.inr (hmemS x h))
      · exact Or.inr (Or.inl (List.mem_singleton.1 h))
  obtain ⟨p, hp, hpn⟩ := Nat.find_spec hex
  have hmin : ∀ q, P7D1.Good G T v w q → p.length ≤ q.length := by
    intro q hq
    rw [hpn]; exact Nat.find_min' hex ⟨q, hq, rfl⟩
  have hind := P7D1.minimal_induced hp hmin
  obtain ⟨hc, hh, hl, hT⟩ := hp
  refine ⟨p, hind, hh, hl, ?_, ?_⟩
  · rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hh
    · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
      exact absurd (hh.symm.trans hl) hvw
    · simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq] at hh hl
      subst hh hl
      exact absurd (List.isChain_pair.1 hc) hnadj
    · simp
  · intro z hz
    rcases p with _ | ⟨a, t⟩
    · simp at hz
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [List.tail_cons] at hz
    have hnd := hind.2.1
    rw [List.nodup_cons] at hnd
    have htne : t ≠ [] := by rintro rfl; simp at hz
    have hlw : t.getLast htne = w := by
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons htne] at hl
      exact Option.some.inj hl
    have h2 := hnd.2
    rw [← List.dropLast_append_getLast htne, hlw, List.nodup_append] at h2
    have hzt : z ∈ t := List.mem_of_mem_dropLast hz
    rcases hT z (List.mem_cons_of_mem _ hzt) with h | h | h
    · subst h; exact absurd hzt hnd.1
    · exact absurd h (h2.2.2 z hz w (by simp))
    · exact h

namespace P7C12

open StrongPerfectGraph.Main

variable {V : Type*} {G : SimpleGraph V}

lemma ip_iff (p : List V) : IsInducedPath G p ↔ p ≠ [] ∧ p.Nodup ∧
    ∀ i j (hi : i < p.length) (hj : j < p.length), G.Adj p[i] p[j] ↔ (i + 1 = j ∨ j + 1 = i) := by
  unfold IsInducedPath
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun i j hi hj => by simpa using h3 ⟨i, hi⟩ ⟨j, hj⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun i j => by simpa using h3 i j i.2 j.2⟩

lemma ip_reverse {p : List V} (h : IsInducedPath G p) : IsInducedPath G p.reverse := by
  rw [ip_iff] at *
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, List.nodup_reverse.2 h2, fun i j hi hj => ?_⟩
  simp only [List.getElem_reverse]
  simp only [List.length_reverse] at hi hj
  rw [h3 _ _ (by omega) (by omega)]
  omega

lemma ip_shortcut {p : List V} (h : IsInducedPath G p) {w : V} (hw : w ∉ p) {k : ℕ}
    (hk : k < p.length) (hadj : G.Adj w p[k])
    (hlast : ∀ t (ht : t < p.length), k < t → ¬ G.Adj w p[t]) :
    IsInducedPath G (w :: p.drop k) := by
  rw [ip_iff] at *
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp, ?_, fun i j hi hj => ?_⟩
  · exact List.nodup_cons.2 ⟨fun hm => hw (List.mem_of_mem_drop hm),
      h2.sublist (List.drop_sublist _ _)⟩
  · simp only [List.length_cons, List.length_drop] at hi hj
    rcases i with _ | i <;> rcases j with _ | j
    · simp
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_drop]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using hadj
      · simp only [zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_false]
        exact iff_of_false (hlast _ (by omega) (by omega)) (by omega)
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_drop]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using hadj.symm
      · simp only [zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
        exact iff_of_false (fun h => hlast _ (by omega) (by omega) h.symm) (by omega)
    · simp only [List.getElem_cons_succ, List.getElem_drop]
      rw [h3 _ _ (by omega) (by omega)]
      omega

lemma mem_interior {p : List V} {z : V} :
    z ∈ p.tail.dropLast ↔ ∃ t, ∃ ht : t < p.length, 1 ≤ t ∧ t + 2 ≤ p.length ∧ p[t] = z := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [List.length_dropLast, List.length_tail] at ht
    exact ⟨t + 1, by omega, by omega, by omega, by simp⟩
  · rintro ⟨t, ht, h1, h2, rfl⟩
    refine ⟨t - 1, by simp; omega, ?_⟩
    simp only [List.getElem_dropLast, List.getElem_tail]
    congr 1; omega

lemma head_iff {p : List V} {a : V} : p.head? = some a ↔ ∃ h : 0 < p.length, p[0] = a := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff]

lemma last_iff {p : List V} {a : V} :
    p.getLast? = some a ↔ ∃ h : p.length - 1 < p.length, p[p.length - 1] = a := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff]

/-- An induced path from `a` to `b` in `Q` with allowed ends and interior in `S`. -/
def Good (G : SimpleGraph V) (Q S : Finset V) (A : V → V → Prop) (p : List V) (a b : V) : Prop :=
  IsInducedPath G p ∧ p.head? = some a ∧ p.getLast? = some b ∧ a ≠ b ∧ a ∈ Q ∧ b ∈ Q ∧
    A a b ∧ ∀ z ∈ p.tail.dropLast, z ∈ S

lemma good_len {Q S : Finset V} {A : V → V → Prop} (hstab : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    {p : List V} {a b : V} (hp : Good G Q S A p a b) : 3 ≤ p.length := by
  obtain ⟨hi, hh, hl, hab, ha, hb, -, -⟩ := hp
  rw [head_iff] at hh; rw [last_iff] at hl
  obtain ⟨h0, rfl⟩ := hh; obtain ⟨h1, rfl⟩ := hl
  rw [ip_iff] at hi
  by_contra hlt
  rcases (show p.length = 1 ∨ p.length = 2 by omega) with h | h
  · exact hab (by simp [h])
  · exact hstab _ ha _ hb ((hi.2.2 0 (p.length - 1) h0 h1).2 (by omega))

lemma good_reverse {Q S : Finset V} {A : V → V → Prop} (hA : ∀ x y, A x y → A y x)
    {p : List V} {a b : V} (hp : Good G Q S A p a b) : Good G Q S A p.reverse b a := by
  obtain ⟨hi, hh, hl, hab, ha, hb, hAab, hS⟩ := hp
  refine ⟨ip_reverse hi, by simpa using hl, by simpa using hh, hab.symm, hb, ha, hA _ _ hAab, ?_⟩
  intro z hz
  rw [mem_interior] at hz
  obtain ⟨t, ht, h1, h2, rfl⟩ := hz
  simp only [List.length_reverse] at ht h2
  simp only [List.getElem_reverse]
  exact hS _ (mem_interior.2 ⟨_, by omega, by omega, by omega, rfl⟩)

lemma key {Q S : Finset V} {A : V → V → Prop}
    (hQS : ∀ x ∈ Q, x ∉ S) (hstab : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    {p : List V} {a b : V} (hp : Good G Q S A p a b)
    (hmin : ∀ q c d, Good G Q S A q c d → p.length ≤ q.length)
    {w : V} (hwQ : w ∈ Q) (hwa : w ≠ a) (hwb : w ≠ b) (hA : A w b)
    (hz : ∃ z ∈ p.tail.dropLast, G.Adj z w) :
    ∃ h : 1 < p.length, G.Adj p[1] w := by
  classical
  have h3 := good_len hstab hp
  obtain ⟨hi, hh, hl, hab, ha, hb, hAab, hS⟩ := hp
  rw [head_iff] at hh; rw [last_iff] at hl
  obtain ⟨h0, rfl⟩ := hh; obtain ⟨h1, rfl⟩ := hl
  obtain ⟨z, hzI, hzw⟩ := hz
  obtain ⟨t, ht, ht1, ht2, rfl⟩ := mem_interior.1 hzI
  set n := p.length with hn
  let P : ℕ → Prop := fun s => ∃ h : s < n, G.Adj w p[s]
  set k := Nat.findGreatest P (n - 1) with hk
  have hPk : P k := Nat.findGreatest_spec (P := P) (m := t) (by omega) ⟨ht, hzw.symm⟩
  have htk : t ≤ k := Nat.le_findGreatest (by omega) ⟨ht, hzw.symm⟩
  have hkn : k ≤ n - 1 := Nat.findGreatest_le _
  obtain ⟨hkl, hkadj⟩ := hPk
  have hkn2 : k + 2 ≤ n := by
    by_contra hc
    have e : k = n - 1 := by omega
    exact hstab _ hwQ _ hb (by simpa [e] using hkadj)
  have hgr : ∀ s (hs : s < n), k < s → ¬ G.Adj w p[s] := fun s hs hks hadj =>
    Nat.findGreatest_is_greatest (P := P) hks (by omega) ⟨hs, hadj⟩
  have hwp : w ∉ p := by
    intro hm
    obtain ⟨s, hs, hse⟩ := List.mem_iff_getElem.1 hm
    by_cases hs0 : s = 0
    · subst hs0; exact hwa hse.symm
    by_cases hs1 : s = n - 1
    · subst hs1; exact hwb hse.symm
    exact hQS _ hwQ (hse ▸ hS _ (mem_interior.2 ⟨s, hs, by omega, by omega, rfl⟩))
  have hq : Good G Q S A (w :: p.drop k) w p[n - 1] := by
    refine ⟨ip_shortcut hi hwp hkl hkadj hgr, by simp, ?_, hwb, hwQ, hb, hA, ?_⟩
    · rw [last_iff]
      refine ⟨by simp, ?_⟩
      simp only [List.getElem_cons, List.getElem_drop, List.length_cons, List.length_drop]
      rw [dif_neg (by omega)]
      congr 1; omega
    · intro y hy
      obtain ⟨s, hs, hs1, hs2, rfl⟩ := mem_interior.1 hy
      simp only [List.length_cons, List.length_drop] at hs hs2
      obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [List.getElem_cons_succ, List.getElem_drop]
      exact hS _ (mem_interior.2 ⟨_, by omega, by omega, by omega, rfl⟩)
  have := hmin _ _ _ hq
  simp only [List.length_cons, List.length_drop] at this
  have hk1 : k = 1 := by omega
  exact ⟨by omega, by simpa [hk1] using hkadj.symm⟩

lemma good_second {Q S : Finset V} {A : V → V → Prop} (hstab : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    {p : List V} {a b : V} (hp : Good G Q S A p a b) :
    ∃ h : 1 < p.length, p[1] ∈ S ∧ G.Adj p[1] a := by
  have h3 := good_len hstab hp
  obtain ⟨hi, hh, -, -, -, -, -, hS⟩ := hp
  obtain ⟨h0, rfl⟩ := head_iff.1 hh
  exact ⟨by omega, hS _ (mem_interior.2 ⟨1, by omega, le_rfl, h3, rfl⟩),
    ((ip_iff p).1 hi).2.2 1 0 (by omega) h0 |>.2 (by omega)⟩

lemma comb {α β : Type*} {ui vi uj vj a b w : α} {L : α → β}
    (h1 : ui ≠ vi) (h2 : ui ≠ uj) (h3 : ui ≠ vj) (h4 : vi ≠ uj) (h5 : vi ≠ vj) (h6 : uj ≠ vj)
    (hLi : L ui = L vi) (hLj : L uj = L vj) (hLij : L ui ≠ L uj)
    (ha : a = ui ∨ a = vi ∨ a = uj ∨ a = vj) (hb : b = ui ∨ b = vi ∨ b = uj ∨ b = vj)
    (hw : w = ui ∨ w = vi ∨ w = uj ∨ w = vj) (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hAab : ¬ ((a = ui ∧ b = uj) ∨ (a = uj ∧ b = ui) ∨ (a = vi ∧ b = vj) ∨ (a = vj ∧ b = vi)))
    (fwd : ¬ ((w = ui ∧ b = uj) ∨ (w = uj ∧ b = ui) ∨ (w = vi ∧ b = vj) ∨ (w = vj ∧ b = vi)) →
      L w = L a)
    (bwd : ¬ ((w = ui ∧ a = uj) ∨ (w = uj ∧ a = ui) ∨ (w = vi ∧ a = vj) ∨ (w = vj ∧ a = vi)) →
      L w = L b) : False := by
  have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm
  have h4' := h4.symm; have h5' := h5.symm; have h6' := h6.symm
  have c1 : L ui ≠ L vj := by rw [← hLj]; exact hLij
  have c2 : L vi ≠ L uj := by rw [← hLi]; exact hLij
  have c3 : L vi ≠ L vj := by rw [← hLi, ← hLj]; exact hLij
  have c4 := hLij.symm; have c5 := c1.symm; have c6 := c2.symm; have c7 := c3.symm
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    rcases hw with hw | hw | hw | hw <;> subst a b w <;>
    first
    | exact hab rfl | exact hwa rfl | exact hwb rfl
    | (apply hAab; simp; done)
    | (refine absurd (fwd ?_) ?_ <;>
        first | assumption | (simp [h1, h2, h3, h4, h5, h6, h1', h2', h3', h4', h5', h6']; done))
    | (refine absurd (bwd ?_) ?_ <;>
        first | assumption | (simp [h1, h2, h3, h4, h5, h6, h1', h2', h3', h4', h5', h6']; done))

end P7C12

open StrongPerfectGraph.Main P7ThreeColor.Lemma11 in
theorem P7C12.claim12 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (S : Finset V) (hyp : Lemma11Hyp G L S)
    (i j : Fin 3) (hij : i ≠ j) (ui vi uj vj : V)
    (hui : ui ∈ D G L S i) (hvi : vi ∈ D G L S i) (huj : uj ∈ D G L S j) (hvj : vj ∈ D G L S j)
    (hdistinct : [ui, vi, uj, vj].Nodup)
    (hstable : ∀ a ∈ ({ui, vi, uj, vj} : Finset V), ∀ b ∈ ({ui, vi, uj, vj} : Finset V),
      ¬ G.Adj a b) :
    ∃ (p : List V) (a b : V), IsInducedPath G p ∧ p.head? = some a ∧ p.getLast? = some b ∧
      a ≠ b ∧ a ∈ ({ui, vi, uj, vj} : Finset V) ∧ b ∈ ({ui, vi, uj, vj} : Finset V) ∧
      (({a, b} : Finset V) ≠ {ui, uj} ∧ ({a, b} : Finset V) ≠ {vi, vj}) ∧
      (∀ z ∈ p.tail.dropLast, z ∈ S ∧ (L z).card = 1) ∧
      (∀ z ∈ p.tail.dropLast, ∀ w ∈ ({ui, vi, uj, vj} : Finset V) \ {a, b},
        ¬ G.Adj z w) := by
  classical
  set Q : Finset V := {ui, vi, uj, vj} with hQ
  let A : V → V → Prop := fun x y =>
    ¬ ((x = ui ∧ y = uj) ∨ (x = uj ∧ y = ui) ∨ (x = vi ∧ y = vj) ∨ (x = vj ∧ y = vi))
  have hA : ∀ x y, A x y → A y x := by
    intro x y h h'; apply h; tauto
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hdistinct
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := hdistinct
  have hDN : ∀ c, ∀ x ∈ D G L S c, x ∈ P7ThreeColor.Seed.nbhd G S :=
    fun c x hx => (Finset.mem_filter.1 hx).1
  have hDL : ∀ c, ∀ x ∈ D G L S c, L x = Finset.univ.erase c :=
    fun c x hx => (Finset.mem_filter.1 hx).2
  have hcls : ∀ x ∈ Q, x ∈ D G L S i ∨ x ∈ D G L S j := by
    intro x hx
    simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [*]
  have hQS : ∀ x ∈ Q, x ∉ S := by
    intro x hx
    have : x ∈ P7ThreeColor.Seed.nbhd G S := by
      rcases hcls x hx with h | h <;> exact hDN _ _ h
    simp only [P7ThreeColor.Seed.nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  have hlsn : ∀ c, ∀ d s, d ∈ D G L S c → s ∈ S → G.Adj d s → L s = {c} := by
    intro c d s hd hs hds
    have hdis := hyp.noShare s hs d (hDN c d hd) hds.symm
    rw [hDL c d hd] at hdis
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (hyp.seed.card_S s hs)
    rw [hx] at hdis ⊢
    have : x ∉ Finset.univ.erase c := Finset.disjoint_singleton_left.1 hdis
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, not_not] at this
    rw [this]
  have hF : ∀ s ∈ S, ∀ x ∈ Q, ∀ y ∈ Q, G.Adj s x → G.Adj s y → L x = L y := by
    intro s hs x hx y hy hsx hsy
    rcases hcls x hx with h1 | h1 <;> rcases hcls y hy with h2 | h2
    · rw [hDL _ _ h1, hDL _ _ h2]
    · exact absurd (Finset.singleton_inj.1
        ((hlsn _ _ _ h1 hs hsx.symm).symm.trans (hlsn _ _ _ h2 hs hsy.symm))) hij
    · exact absurd (Finset.singleton_inj.1
        ((hlsn _ _ _ h1 hs hsx.symm).symm.trans (hlsn _ _ _ h2 hs hsy.symm))) hij.symm
    · rw [hDL _ _ h1, hDL _ _ h2]
  have hex : ∃ n, ∃ p a b, P7C12.Good G Q S A p a b ∧ p.length = n := by
    obtain ⟨p, hp, hh, hl, -, hS⟩ := P7D1.display1 G L S hyp.seed ui vi (hDN _ _ hui)
      (hDN _ _ hvi) d1 (hstable ui (by rw [hQ]; simp) vi (by rw [hQ]; simp))
    exact ⟨_, p, ui, vi, ⟨hp, hh, hl, d1, (show ui ∈ Q by rw [hQ]; simp),
      (show vi ∈ Q by rw [hQ]; simp), by simp [A, d1, d2, d3, d4, d5], hS⟩, rfl⟩
  obtain ⟨p, a, b, hp, hpn⟩ := Nat.find_spec hex
  have hmin : ∀ q c d, P7C12.Good G Q S A q c d → p.length ≤ q.length := fun q c d hq =>
    hpn ▸ Nat.find_min' hex ⟨q, c, d, hq, rfl⟩
  have hpr := P7C12.good_reverse hA hp
  have hminr : ∀ q c d, P7C12.Good G Q S A q c d → p.reverse.length ≤ q.length := by
    simpa using hmin
  obtain ⟨hi, hh, hl, hab, ha, hb, hAab, hS⟩ := hp
  refine ⟨p, a, b, hi, hh, hl, hab, ha, hb, ?_,
    fun z hz => ⟨hS z hz, hyp.seed.card_S z (hS z hz)⟩, ?_⟩
  · constructor
    · intro he
      have ha' : a ∈ ({ui, uj} : Finset V) := he ▸ by simp
      have hb' : b ∈ ({ui, uj} : Finset V) := he ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      apply hAab; rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        first | exact (hab rfl).elim | simp
    · intro he
      have ha' : a ∈ ({vi, vj} : Finset V) := he ▸ by simp
      have hb' : b ∈ ({vi, vj} : Finset V) := he ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      apply hAab; rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        first | exact (hab rfl).elim | simp
  · intro z hz w hw hzw
    obtain ⟨hwQ, hwab⟩ := Finset.mem_sdiff.1 hw
    have hwa : w ≠ a := fun h => hwab (by simp [h])
    have hwb : w ≠ b := fun h => hwab (by simp [h])
    have hp : P7C12.Good G Q S A p a b := ⟨hi, hh, hl, hab, ha, hb, hAab, hS⟩
    have fwd : A w b → L w = L a := by
      intro hAw
      obtain ⟨h1, hadj⟩ := P7C12.key hQS hstable hp hmin hwQ hwa hwb hAw ⟨z, hz, hzw⟩
      obtain ⟨_, hs1, hs1a⟩ := P7C12.good_second hstable hp
      exact hF _ hs1 _ hwQ _ ha hadj hs1a
    have bwd : A w a → L w = L b := by
      intro hAw
      have hzr : ∃ z ∈ p.reverse.tail.dropLast, G.Adj z w := by
        obtain ⟨t, ht, ht1, ht2, rfl⟩ := P7C12.mem_interior.1 hz
        refine ⟨p[t], P7C12.mem_interior.2 ⟨p.length - 1 - t, by simp; omega, by omega,
          by simp; omega, ?_⟩, hzw⟩
        rw [List.getElem_reverse]; congr 1; omega
      obtain ⟨h1, hadj⟩ := P7C12.key hQS hstable hpr hminr hwQ hwb hwa hAw hzr
      obtain ⟨_, hs1, hs1a⟩ := P7C12.good_second hstable hpr
      exact hF _ hs1 _ hwQ _ hb hadj hs1a
    have hLi : L ui = L vi := by rw [hDL _ _ hui, hDL _ _ hvi]
    have hLj : L uj = L vj := by rw [hDL _ _ huj, hDL _ _ hvj]
    have hLij : L ui ≠ L uj := by
      rw [hDL _ _ hui, hDL _ _ huj]
      intro he
      have : i ∈ Finset.univ.erase j := by simp [hij]
      rw [← he] at this; simp at this
    simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at ha hb hwQ
    exact P7C12.comb d1 d2 d3 d4 d5 d6 hLi hLj hLij ha hb hwQ hab hwa hwb hAab fwd bwd

namespace P7C13

open StrongPerfectGraph.Main

variable {V : Type*} {G : SimpleGraph V}

lemma ip_cons {c w : V} {q : List V} (hp : IsInducedPath G (c :: q)) (hw : w ∉ c :: q)
    (hwc : G.Adj w c) (hq : ∀ z ∈ q, ¬ G.Adj w z) : IsInducedPath G (w :: c :: q) := by
  have := P7C12.ip_shortcut hp hw (k := 0) (by simp) (by simpa using hwc) (fun t ht h0 => by
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    simp only [List.getElem_cons_succ]
    exact hq _ (List.getElem_mem _))
  simpa using this

lemma not_pfree {p : List V} (hp : IsInducedPath G p) (h7 : 7 ≤ p.length) :
    ¬ P7ThreeColor.Seed.PFree 7 G := by
  intro hf
  apply hf
  rw [P7C12.ip_iff] at hp
  obtain ⟨-, hnd, hadj⟩ := hp
  refine ⟨⟨⟨fun t => p[t.val], ?_⟩, fun {s t} => ?_⟩⟩
  · intro s t h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h)
  · show G.Adj p[s.val] p[t.val] ↔ _
    rw [hadj _ _ (by omega) (by omega), SimpleGraph.pathGraph_adj]

lemma interior_reverse {p : List V} {z : V} :
    z ∈ p.reverse.tail.dropLast ↔ z ∈ p.tail.dropLast := by
  rw [P7C12.mem_interior, P7C12.mem_interior]
  simp only [List.length_reverse, List.getElem_reverse]
  constructor
  · rintro ⟨t, ht, h1, h2, rfl⟩; exact ⟨_, by omega, by omega, by omega, rfl⟩
  · rintro ⟨t, ht, h1, h2, rfl⟩
    exact ⟨p.length - 1 - t, by omega, by omega, by omega, by congr 1; omega⟩

lemma final {S : Finset V} {p : List V} {x a a' y b b' : V} (hp : IsInducedPath G p)
    (hh : p.head? = some a) (hl : p.getLast? = some b)
    (hint : ∀ z ∈ p.tail.dropLast, z ∈ S)
    (hxS : ∀ z ∈ S, ¬ G.Adj x z) (hyS : ∀ z ∈ S, ¬ G.Adj y z)
    (ha'I : ∀ z ∈ p.tail.dropLast, ¬ G.Adj z a') (hb'I : ∀ z ∈ p.tail.dropLast, ¬ G.Adj z b')
    (hxa : G.Adj x a) (hxa' : G.Adj x a') (hyb : G.Adj y b) (hyb' : G.Adj y b')
    (haa' : ¬ G.Adj a' a) (hbb' : ¬ G.Adj b' b) (haa'ne : a' ≠ a) (hbb'ne : b' ≠ b)
    (hxS' : x ∉ S) (hyS' : y ∉ S) (ha'S : a' ∉ S) (hb'S : b' ∉ S)
    (H : ∀ u v, (u = x ∨ u = a ∨ u = a') → (v = y ∨ v = b ∨ v = b') → ¬ G.Adj u v)
    (hP : P7ThreeColor.Seed.PFree 7 G) : False := by
  obtain ⟨c, q, rfl⟩ : ∃ c q, p = c :: q := by
    rcases p with _ | ⟨c, q⟩
    · exact absurd rfl hp.1
    · exact ⟨c, q, rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have hab : ¬ G.Adj c b := H c b (by simp) (by simp)
  have hq0 : q ≠ [] := by
    rintro rfl
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact H x c (by simp) (by simp) hxa
  obtain ⟨m, rfl⟩ : ∃ m, q = m ++ [b] := by
    refine ⟨q.dropLast, ?_⟩
    rw [List.getLast?_cons, List.getLast?_eq_some_getLast hq0] at hl
    simp only [Option.getD_some, Option.some.injEq] at hl
    rw [← hl, List.dropLast_append_getLast]
  simp only [List.tail_cons, List.dropLast_concat] at hint ha'I hb'I
  have hm0 : m ≠ [] := by
    rintro rfl
    rw [P7C12.ip_iff] at hp
    exact hab ((hp.2.2 0 1 (by simp) (by simp)).2 (by omega))
  have h1 : IsInducedPath G (x :: c :: (m ++ [b])) := by
    refine ip_cons hp ?_ hxa ?_
    · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false,
        not_or]
      refine ⟨fun h => by subst h; exact G.irrefl hxa, fun h => hxS' (hint x h), fun h => ?_⟩
      subst h; exact hab hxa.symm
    · intro z hz
      rcases List.mem_append.1 hz with h | h
      · exact hxS z (hint z h)
      · rw [List.mem_singleton.1 h]; exact H x b (by simp) (by simp)
  have h2 : IsInducedPath G (a' :: x :: c :: (m ++ [b])) := by
    refine ip_cons h1 ?_ hxa'.symm ?_
    · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false,
        not_or]
      refine ⟨fun h => by subst h; exact G.irrefl hxa', haa'ne, fun h => ha'S (hint a' h), fun h => ?_⟩
      subst h; exact H x a' (by simp) (by simp) hxa'
    · intro z hz
      rcases List.mem_cons.1 hz with h | hz
      · subst h; exact haa'
      rcases List.mem_append.1 hz with h | h
      · exact fun h' => ha'I z h h'.symm
      · rw [List.mem_singleton.1 h]; exact H a' b (by simp) (by simp)
  have h3 := P7C12.ip_reverse h2
  have e : (a' :: x :: c :: (m ++ [b])).reverse = b :: (m.reverse ++ [c, x, a']) := by simp
  rw [e] at h3
  have h4 : IsInducedPath G (y :: b :: (m.reverse ++ [c, x, a'])) := by
    refine ip_cons h3 ?_ hyb ?_
    · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.mem_reverse,
        List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => by subst h; exact G.irrefl hyb, fun h => hyS' (hint y h), fun h => ?_,
        fun h => ?_, fun h => ?_⟩
      · subst h; first | exact hab hyb | exact hab hyb.symm
      · subst h; exact H y b (by simp) (by simp) hyb
      · subst h; exact H y b (by simp) (by simp) hyb
    · intro z hz
      simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h | h
      · exact hyS z (hint z h)
      all_goals subst h; exact fun h' => H z y (by simp) (by simp) h'.symm
  have h5 : IsInducedPath G (b' :: y :: b :: (m.reverse ++ [c, x, a'])) := by
    refine ip_cons h4 ?_ hyb'.symm ?_
    · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.mem_reverse,
        List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => by subst h; exact G.irrefl hyb', hbb'ne, fun h => hb'S (hint b' h),
        fun h => ?_, fun h => ?_, fun h => ?_⟩
      all_goals subst h; exact H _ y (by simp) (by simp) hyb'.symm
    · intro z hz
      simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h | h | h
      · subst h; exact hbb'
      · exact fun h' => hb'I z h h'.symm
      all_goals subst h; exact fun h' => H z b' (by simp) (by simp) h'.symm
  refine not_pfree h5 ?_ hP
  have := List.length_pos_iff.2 hm0
  simp; omega

end P7C13

open StrongPerfectGraph.Main P7ThreeColor.Lemma11 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (S : Finset V) (hyp : Lemma11Hyp G L S)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x y : V) (hx : x ∈ X L) (hy : y ∈ X L)
    (nj nk : V) (hnj : nj ∈ Ni G L S j x) (hnk : nk ∈ Ni G L S k x) (hn : ¬ G.Adj nj nk)
    (mj mk : V) (hmj : mj ∈ Ni G L S j y) (hmk : mk ∈ Ni G L S k y) (hm : ¬ G.Adj mj mk) :
    ∃ a ∈ ({x, nj, nk} : Finset V), ∃ b ∈ ({y, mj, mk} : Finset V), G.Adj a b := by
  classical
  by_contra hno
  have H0 : ∀ u v, (u = x ∨ u = nj ∨ u = nk) → (v = y ∨ v = mj ∨ v = mk) → ¬ G.Adj u v := by
    intro u v hu hv huv
    exact hno ⟨u, by simp; tauto, v, by simp; tauto, huv⟩
  simp only [Ni, Finset.mem_filter] at hnj hnk hmj hmk
  obtain ⟨hnjD, hxnj⟩ := hnj
  obtain ⟨hnkD, hxnk⟩ := hnk
  obtain ⟨hmjD, hymj⟩ := hmj
  obtain ⟨hmkD, hymk⟩ := hmk
  have hDN : ∀ c, ∀ v ∈ D G L S c, v ∉ S := fun c v hv => by
    have := (Finset.mem_filter.1 hv).1
    simp only [P7ThreeColor.Seed.nbhd, Finset.mem_filter] at this
    exact this.2.1
  have hDne : ∀ c c', c ≠ c' → ∀ u ∈ D G L S c, ∀ v ∈ D G L S c', u ≠ v := by
    intro c c' hcc u hu v hv huv
    subst huv
    have e := (Finset.mem_filter.1 hu).2.symm.trans (Finset.mem_filter.1 hv).2
    have : c ∈ Finset.univ.erase c' := by simp [hcc]
    rw [← e] at this; simp at this
  have hXS : ∀ w ∈ X L, w ∉ S := fun w hw hwS => by
    have h1 := hyp.seed.card_S w hwS
    have h3 := (Finset.mem_filter.1 hw).2
    omega
  have hXnS : ∀ w ∈ X L, ∀ z ∈ S, ¬ G.Adj w z := fun w hw z hz hwz => by
    have hN : w ∈ P7ThreeColor.Seed.nbhd G S := by
      simp only [P7ThreeColor.Seed.nbhd, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hXS w hw, z, hz, hwz⟩
    have h2 := hyp.seed.card_N w hN
    have h3 := (Finset.mem_filter.1 hw).2
    omega
  have hdist : [nj, mj, nk, mk].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨fun h => ?_, hDne _ _ hjk _ hnjD _ hnkD, hDne _ _ hjk _ hnjD _ hmkD⟩,
      ⟨hDne _ _ hjk _ hmjD _ hnkD, hDne _ _ hjk _ hmjD _ hmkD⟩, fun h => ?_, not_false⟩
    · subst h; exact H0 x nj (by simp) (by simp) hxnj
    · subst h; exact H0 x nk (by simp) (by simp) hxnk
  have hstab : ∀ a ∈ ({nj, mj, nk, mk} : Finset V), ∀ b ∈ ({nj, mj, nk, mk} : Finset V),
      ¬ G.Adj a b := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | exact G.irrefl hab | exact hn hab | exact hn hab.symm | exact hm hab | exact hm hab.symm
      | exact H0 _ _ (by simp) (by simp) hab | exact H0 _ _ (by simp) (by simp) hab.symm
  obtain ⟨p, a, b, hip, hh, hl, hab, ha, hb, ⟨hne1, hne2⟩, hI, hanti⟩ :=
    P7C12.claim12 G L S hyp j k hjk nj mj nk mk hnjD hmjD hnkD hmkD hdist hstab
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6, -⟩ := hdist
  have d1' := Ne.symm d1; have d2' := Ne.symm d2; have d3' := Ne.symm d3
  have d4' := Ne.symm d4; have d5' := Ne.symm d5; have d6' := Ne.symm d6
  have key : ∀ (q : List V) (a a' b b' : V), IsInducedPath G q → q.head? = some a →
      q.getLast? = some b → (∀ z ∈ q.tail.dropLast, z ∈ S) →
      (a = nj ∧ a' = nk ∨ a = nk ∧ a' = nj) → (b = mj ∧ b' = mk ∨ b = mk ∧ b' = mj) →
      (∀ z ∈ q.tail.dropLast, ¬ G.Adj z a' ∧ ¬ G.Adj z b') → False := by
    intro q a a' b b' hq hqh hql hqS hA hB hanti'
    have hxa : G.Adj x a ∧ G.Adj x a' ∧ a' ≠ a ∧ ¬ G.Adj a' a ∧ a' ∉ S := by
      rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨hxnj, hxnk, d2', fun h => hn h.symm, hDN _ _ hnkD⟩
      · exact ⟨hxnk, hxnj, d2, hn, hDN _ _ hnjD⟩
    have hyb : G.Adj y b ∧ G.Adj y b' ∧ b' ≠ b ∧ ¬ G.Adj b' b ∧ b' ∉ S := by
      rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨hymj, hymk, d5', fun h => hm h.symm, hDN _ _ hmkD⟩
      · exact ⟨hymk, hymj, d5, hm, hDN _ _ hmjD⟩
    refine P7C13.final hq hqh hql hqS (hXnS x hx) (hXnS y hy) (fun z hz => (hanti' z hz).1)
      (fun z hz => (hanti' z hz).2) hxa.1 hxa.2.1 hyb.1 hyb.2.1 hxa.2.2.2.1 hyb.2.2.2.1
      hxa.2.2.1 hyb.2.2.1 (hXS x hx) (hXS y hy) hxa.2.2.2.2 hyb.2.2.2.2 ?_ hyp.p7Free
    intro u v hu hv
    apply H0 u v
    · rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hu <;>
        rcases hu with h | h | h <;> simp [h]
    · rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hv <;>
        rcases hv with h | h | h <;> simp [h]
  have hantiF : ∀ z ∈ p.tail.dropLast, ∀ w, w ∈ ({nj, mj, nk, mk} : Finset V) → w ≠ a → w ≠ b →
      ¬ G.Adj z w := fun z hz w hw hwa hwb =>
    hanti z hz w (Finset.mem_sdiff.2 ⟨hw, by simp [hwa, hwb]⟩)
  have hIS : ∀ z ∈ p.tail.dropLast, z ∈ S := fun z hz => (hI z hz).1
  have hrS : ∀ z ∈ p.reverse.tail.dropLast, z ∈ S := fun z hz =>
    hIS z (P7C13.interior_reverse.1 hz)
  have hr := P7C12.ip_reverse hip
  have hrh : p.reverse.head? = some b := by simpa using hl
  have hrl : p.reverse.getLast? = some a := by simpa using hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  all_goals first
    | exact hab rfl
    | exact hne1 rfl | exact hne1 (Finset.pair_comm _ _)
    | exact hne2 rfl | exact hne2 (Finset.pair_comm _ _)
    | skip
  · exact key p _ nk _ mk hip hh hl hIS (by simp) (by simp) fun z hz =>
      ⟨hantiF z hz _ (by simp) (by assumption) (by assumption), hantiF z hz _ (by simp) (by assumption) (by assumption)⟩
  · exact key p _ nk _ mj hip hh hl hIS (by simp) (by simp) fun z hz =>
      ⟨hantiF z hz _ (by simp) (by assumption) (by assumption), hantiF z hz _ (by simp) (by assumption) (by assumption)⟩
  · exact key p.reverse _ nk _ mk hr hrh hrl hrS (by simp) (by simp) fun z hz =>
      ⟨hantiF z (P7C13.interior_reverse.1 hz) _ (by simp) (by assumption) (by assumption),
        hantiF z (P7C13.interior_reverse.1 hz) _ (by simp) (by assumption) (by assumption)⟩
  · exact key p.reverse _ nj _ mk hr hrh hrl hrS (by simp) (by simp) fun z hz =>
      ⟨hantiF z (P7C13.interior_reverse.1 hz) _ (by simp) (by assumption) (by assumption),
        hantiF z (P7C13.interior_reverse.1 hz) _ (by simp) (by assumption) (by assumption)⟩
  · exact key p _ nj _ mk hip hh hl hIS (by simp) (by simp) fun z hz =>
      ⟨hantiF z hz _ (by simp) (by assumption) (by assumption), hantiF z hz _ (by simp) (by assumption) (by assumption)⟩
  · exact key p _ nj _ mj hip hh hl hIS (by simp) (by simp) fun z hz =>
      ⟨hantiF z hz _ (by simp) (by assumption) (by assumption), hantiF z hz _ (by simp) (by assumption) (by assumption)⟩
  · exact key p.reverse _ nk _ mj hr hrh hrl hrS (by simp) (by simp) fun z hz =>
      ⟨hantiF z (P7C13.interior_reverse.1 hz) _ (by simp) (by assumption) (by assumption),
        hantiF z (P7C13.interior_reverse.1 hz) _ (by simp) (by assumption) (by assumption)⟩
  · exact key p.reverse _ nj _ mj hr hrh hrl hrS (by simp) (by simp) fun z hz =>
      ⟨hantiF z (P7C13.interior_reverse.1 hz) _ (by simp) (by assumption) (by assumption),
        hantiF z (P7C13.interior_reverse.1 hz) _ (by simp) (by assumption) (by assumption)⟩
