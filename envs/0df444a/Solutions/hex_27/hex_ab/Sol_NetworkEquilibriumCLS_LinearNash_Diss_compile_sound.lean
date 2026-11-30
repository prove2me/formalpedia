-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.compile_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:10:15.986401+00:00
-- url     : https://prove2.me/submissions/f0f4befa-9e97-4a98-ab19-8cd0abcf7aea

import Mathlib
import Definitions.hex_8b.hex_95.Def_NetworkEquilibriumCLS_LinearNash_DissBNet
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut
import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
import Theorems.hex_dd.hex_ab.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_iff_bias

open Finset NetworkEquilibriumCLS.LinearNash.Diss

namespace K2

theorem sumZ {α : Type} (l : List α) (F : α × ℕ → ℕ) :
    (l.zipIdx.map F).sum = ∑ j : Fin l.length, F (l[j], (j : ℕ)) := by
  have h : l.zipIdx = List.ofFn (fun j : Fin l.length => (l[j], (j : ℕ))) :=
    List.ext_getElem (by simp) (fun i h1 h2 => by simp [List.getElem_zipIdx])
  rw [h, List.map_ofFn, List.sum_ofFn]
  rfl

theorem sumL {α : Type} (l : List α) (F : α → ℕ) :
    (l.map F).sum = ∑ j : Fin l.length, F l[j] := by
  conv_lhs => rw [← List.ofFn_getElem (xs := l)]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem sum_flatMap {α β : Type} (l : List α) (f : α → List β) (h : β → ℕ) :
    ((l.flatMap f).map h).sum = (l.map (fun a => ((f a).map h).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_filter_map {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map fun e => if p e = true then f e else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    split_ifs with h <;> simp [h, ih]

def inc (n x : ℕ) (P : ℕ → Bool) (e : ℕ × ℕ × ℕ) : ℕ :=
  if e.1 = x ∧ e.2.1 ≠ x ∧ e.2.1 < n ∧ P e.2.1 = true then e.2.2
  else if e.2.1 = x ∧ e.1 ≠ x ∧ e.1 < n ∧ P e.1 = true then e.2.2 else 0

def incS (n x : ℕ) (P : ℕ → Bool) (l : List (ℕ × ℕ × ℕ)) : ℕ := (l.map (inc n x P)).sum

def WL (n : ℕ) (L : List (ℕ × ℕ × ℕ)) : Fin n → Fin n → ℕ := fun i j =>
  if i.val < j.val then
    ((L.filter (fun e =>
        (e.1 == i.val && e.2.1 == j.val) || (e.1 == j.val && e.2.1 == i.val))).map
      (fun e => e.2.2)).sum
  else 0

def pairW (q r : ℕ) (e : ℕ × ℕ × ℕ) : ℕ :=
  if q ≠ r ∧ ((e.1 = q ∧ e.2.1 = r) ∨ (e.1 = r ∧ e.2.1 = q)) then e.2.2 else 0

theorem symW_WL {n : ℕ} (L : List (ℕ × ℕ × ℕ)) (q r : Fin n) :
    NetworkEquilibriumCLS.LinearNash.symW (WL n L) q r = (L.map (pairW q.val r.val)).sum := by
  unfold NetworkEquilibriumCLS.LinearNash.symW WL
  rcases lt_trichotomy q r with h | h | h
  · have h' : q.val < r.val := h
    rw [if_pos h, if_pos h', sum_filter_map]
    congr 1
    apply List.map_congr_left
    intro e _
    unfold pairW
    by_cases c : (e.1 = q.val ∧ e.2.1 = r.val) ∨ (e.1 = r.val ∧ e.2.1 = q.val)
    · rw [if_pos (by simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; exact c),
        if_pos ⟨by omega, c⟩]
    · rw [if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; exact c),
        if_neg (fun hh => c hh.2)]
  · subst h
    simp only [lt_self_iff_false, if_false]
    symm
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, _, rfl⟩ := hx
    simp [pairW]
  · have h' : r.val < q.val := h
    rw [if_neg (not_lt.mpr h.le), if_pos h, if_pos h', sum_filter_map]
    congr 1
    apply List.map_congr_left
    intro e _
    unfold pairW
    by_cases c : (e.1 = q.val ∧ e.2.1 = r.val) ∨ (e.1 = r.val ∧ e.2.1 = q.val)
    · rw [if_pos (by simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; tauto),
        if_pos ⟨by omega, c⟩]
    · rw [if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; tauto),
        if_neg (fun hh => c hh.2)]

theorem hsingle (n y w : ℕ) (P : ℕ → Bool) :
    ∑ r ∈ univ.filter (fun r : Fin n => P r.val = true), (if r.val = y then w else 0) =
      if y < n ∧ P y = true then w else 0 := by
  by_cases h : y < n ∧ P y = true
  · rw [Finset.sum_eq_single ⟨y, h.1⟩, if_pos h]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hh
      exact hb (Fin.ext hh)
    · intro hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact absurd h.2 hb
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [if_neg]
    intro hh
    apply h
    subst hh
    exact ⟨r.isLt, hr⟩

theorem sum_symW {n : ℕ} (L : List (ℕ × ℕ × ℕ)) (q : Fin n) (P : ℕ → Bool) :
    ∑ r ∈ univ.filter (fun r : Fin n => P r.val = true),
      NetworkEquilibriumCLS.LinearNash.symW (WL n L) q r = incS n q.val P L := by
  simp_rw [symW_WL]
  unfold incS
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    congr 1
    unfold inc
    by_cases h1 : e.1 = q.val
    · by_cases h2 : e.2.1 = q.val
      · rw [if_neg (fun hh => hh.2.1 h2), if_neg (fun hh => hh.2.1 h1)]
        apply Finset.sum_eq_zero
        intro r _
        unfold pairW
        rw [if_neg]
        omega
      · have key : (if e.1 = q.val ∧ e.2.1 ≠ q.val ∧ e.2.1 < n ∧ P e.2.1 = true then e.2.2
            else if e.2.1 = q.val ∧ e.1 ≠ q.val ∧ e.1 < n ∧ P e.1 = true then e.2.2 else 0) =
            if e.2.1 < n ∧ P e.2.1 = true then e.2.2 else 0 := by
          by_cases hh : e.2.1 < n ∧ P e.2.1 = true
          · rw [if_pos ⟨h1, h2, hh⟩, if_pos hh]
          · rw [if_neg (fun k => hh k.2.2), if_neg (fun k => h2 k.1), if_neg hh]
        rw [key, ← hsingle n e.2.1 e.2.2 P]
        apply Finset.sum_congr rfl
        intro r _
        unfold pairW
        by_cases hr : r.val = e.2.1
        · rw [if_pos ⟨by omega, Or.inl ⟨h1, hr.symm⟩⟩, if_pos hr]
        · rw [if_neg (by omega), if_neg hr]
    · by_cases h2 : e.2.1 = q.val
      · rw [if_neg (fun hh => h1 hh.1)]
        have key : (if e.2.1 = q.val ∧ e.1 ≠ q.val ∧ e.1 < n ∧ P e.1 = true then e.2.2 else 0) =
            if e.1 < n ∧ P e.1 = true then e.2.2 else 0 := by
          by_cases hh : e.1 < n ∧ P e.1 = true
          · rw [if_pos ⟨h2, h1, hh⟩, if_pos hh]
          · rw [if_neg (fun k => hh k.2.2), if_neg hh]
        rw [key, ← hsingle n e.1 e.2.2 P]
        apply Finset.sum_congr rfl
        intro r _
        unfold pairW
        by_cases hr : r.val = e.1
        · rw [if_pos ⟨by omega, Or.inr ⟨hr.symm, h2⟩⟩, if_pos hr]
        · rw [if_neg (by omega), if_neg hr]
      · rw [if_neg (fun hh => h1 hh.1), if_neg (fun hh => h2 hh.1)]
        apply Finset.sum_eq_zero
        intro r _
        unfold pairW
        rw [if_neg]
        omega

end K2

namespace K2

def Ls (H : BNet) : List (ℕ × ℕ × ℕ) := (0, 1, H.bigW) :: H.allEdges

theorem compileW_eq (H : BNet) : H.compileW = WL H.size (Ls H) := rfl

theorem opt (H : BNet) (b : Fin H.size → Bool)
    (hb : NetworkEquilibriumCLS.LinearNash.LocalMaxCut H.compileW b) (x : ℕ) (hx : x < H.size) :
    incS H.size x (fun u => H.restrict b u == H.restrict b x) (Ls H) ≤
      incS H.size x (fun u => H.restrict b u != H.restrict b x) (Ls H) := by
  have h := (NetworkEquilibriumCLS.LinearNash.localMaxCut_iff_bias _ _).1 hb ⟨x, hx⟩
  rw [compileW_eq] at h
  have e1 : univ.filter (fun r : Fin H.size => b r = b ⟨x, hx⟩) =
      univ.filter (fun r : Fin H.size => (fun u => H.restrict b u == H.restrict b x) r.val = true) := by
    apply Finset.filter_congr
    intro r _
    simp [BNet.restrict, r.isLt, hx]
  have e2 : univ.filter (fun r : Fin H.size => b r ≠ b ⟨x, hx⟩) =
      univ.filter (fun r : Fin H.size => (fun u => H.restrict b u != H.restrict b x) r.val = true) := by
    apply Finset.filter_congr
    intro r _
    simp [BNet.restrict, r.isLt, hx]
  rw [e1, e2, sum_symW (Ls H) ⟨x, hx⟩ (fun u => H.restrict b u == H.restrict b x),
    sum_symW (Ls H) ⟨x, hx⟩ (fun u => H.restrict b u != H.restrict b x)] at h
  exact h

def ref (g : Gadget) (o r : ℕ) : ℕ :=
  if r < g.inputs.length then g.inputs.getD r 0 else o + (r - g.inputs.length)

theorem edgesAt_eq (g : Gadget) (o : ℕ) : g.edgesAt o =
    (g.gates.zipIdx.flatMap fun pj => [(ref g o pj.1.1, o + pj.2, g.gw pj.2),
      (ref g o pj.1.2, o + pj.2, g.gw pj.2), (0, o + pj.2, g.gw pj.2)]) ++
    g.outs.map (fun rv => (o + (rv.1 - g.inputs.length), rv.2, g.scale)) := rfl

theorem incS_append (n x : ℕ) (P : ℕ → Bool) (l l' : List (ℕ × ℕ × ℕ)) :
    incS n x P (l ++ l') = incS n x P l + incS n x P l' := by
  simp [incS]

theorem incS_cons (n x : ℕ) (P : ℕ → Bool) (e : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) :
    incS n x P (e :: l) = inc n x P e + incS n x P l := by
  simp [incS]

theorem inc_le (n x : ℕ) (P : ℕ → Bool) (e : ℕ × ℕ × ℕ) : inc n x P e ≤ e.2.2 := by
  unfold inc
  split_ifs <;> omega

theorem inc_zero (n x : ℕ) (P : ℕ → Bool) (e : ℕ × ℕ × ℕ) (h1 : e.1 ≠ x) (h2 : e.2.1 ≠ x) :
    inc n x P e = 0 := by
  unfold inc
  rw [if_neg (fun hh => h1 hh.1), if_neg (fun hh => h2 hh.1)]

theorem incS_le (n x : ℕ) (P : ℕ → Bool) (l : List (ℕ × ℕ × ℕ)) :
    incS n x P l ≤ (l.map (fun e => e.2.2)).sum :=
  List.sum_le_sum (fun e _ => inc_le n x P e)

theorem incS_zero (n x : ℕ) (P : ℕ → Bool) (l : List (ℕ × ℕ × ℕ))
    (h : ∀ e ∈ l, e.1 ≠ x ∧ e.2.1 ≠ x) : incS n x P l = 0 := by
  unfold incS
  apply List.sum_eq_zero
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨e, he, rfl⟩ := hy
  exact inc_zero n x P e (h e he).1 (h e he).2

theorem incS_edgesAt (n x : ℕ) (P : ℕ → Bool) (g : Gadget) (o : ℕ) :
    incS n x P (g.edgesAt o) = ∑ j : Fin g.gates.length,
      (inc n x P (ref g o g.gates[j].1, o + j, g.gw j) + inc n x P (ref g o g.gates[j].2, o + j, g.gw j) +
        inc n x P (0, o + j, g.gw j)) +
      (g.outs.map (fun rv => inc n x P (o + (rv.1 - g.inputs.length), rv.2, g.scale))).sum := by
  unfold incS
  rw [edgesAt_eq, List.map_append, List.sum_append, sum_flatMap, sumZ, List.map_map]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [add_assoc]

theorem incS_allEdges (n x : ℕ) (P : ℕ → Bool) (H : BNet) :
    incS n x P H.allEdges = incS n x P H.E +
      ∑ i : Fin H.G.length, incS n x P (H.G[i].edgesAt (H.off i)) := by
  unfold BNet.allEdges
  rw [incS_append]
  congr 1
  unfold incS
  rw [sum_flatMap, sumZ]

theorem off_succ (H : BNet) (i : ℕ) (hi : i < H.G.length) :
    H.off (i + 1) = H.off i + H.G[i].gates.length := by
  unfold BNet.off
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [List.map_append, List.sum_append, Option.toList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

theorem off_mono (H : BNet) {i i' : ℕ} (h : i ≤ i') : H.off i ≤ H.off i' := by
  unfold BNet.off
  have := (List.take_sublist_take_left (l := H.G) h).map (fun g => g.gates.length)
  have := this.sum_le_sum (fun a _ => Nat.zero_le a)
  omega

theorem off_le_size (H : BNet) (i : ℕ) : H.off i ≤ H.size := by
  unfold BNet.off BNet.size
  have := (List.take_sublist i H.G).map (fun g => g.gates.length)
  have := this.sum_le_sum (fun a _ => Nat.zero_le a)
  omega

theorem off_end (H : BNet) (i : ℕ) (hi : i < H.G.length) :
    H.off i + H.G[i].gates.length ≤ H.size := by
  rw [← off_succ H i hi]
  exact off_le_size H _

theorem off_disj (H : BNet) (i i' : ℕ) (hi : i < H.G.length) (hi' : i' < H.G.length) (hne : i ≠ i')
    (x : ℕ) (hx1 : H.off i ≤ x) (hx2 : x < H.off i + H.G[i].gates.length) :
    ¬ (H.off i' ≤ x ∧ x < H.off i' + H.G[i'].gates.length) := by
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := off_mono H (show i + 1 ≤ i' by omega)
    rw [off_succ H i hi] at this
    omega
  · have := off_mono H (show i' + 1 ≤ i by omega)
    rw [off_succ H i' hi'] at this
    omega

theorem V_le_off (H : BNet) (i : ℕ) : H.V ≤ H.off i := by
  unfold BNet.off
  omega

theorem ref_range (g : Gadget) (V o : ℕ) (hg : g.WF V) (r : ℕ)
    (hr : r < g.inputs.length + g.gates.length) :
    ref g o r < V ∨ (o ≤ ref g o r ∧ ref g o r < o + g.gates.length) := by
  unfold ref
  split_ifs with h
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact (hg.1 _ (List.getElem_mem h)).2
  · right
    omega

theorem edgesAt_range (g : Gadget) (V o : ℕ) (hg : g.WF V) (hVo : V ≤ o) (hV : 0 < V) (e : ℕ × ℕ × ℕ)
    (he : e ∈ g.edgesAt o) :
    (e.1 < V ∨ (o ≤ e.1 ∧ e.1 < o + g.gates.length)) ∧
      (e.2.1 < V ∨ (o ≤ e.2.1 ∧ e.2.1 < o + g.gates.length)) := by
  rw [edgesAt_eq, List.mem_append, List.mem_flatMap] at he
  rcases he with ⟨pj, hpj, he⟩ | he
  · obtain ⟨p, j⟩ := pj
    have hm := List.mem_zipIdx hpj
    simp only [zero_le, zero_add, Nat.sub_zero, true_and] at hm
    obtain ⟨hj, hp⟩ := hm
    have hab := hg.2.1 j hj
    rw [← hp] at hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨ref_range g V o hg _ (by omega), Or.inr ⟨by simp, by simp; omega⟩⟩
    · exact ⟨ref_range g V o hg _ (by omega), Or.inr ⟨by simp, by simp; omega⟩⟩
    · exact ⟨Or.inl (by simpa using hV), Or.inr ⟨by simp, by simp; omega⟩⟩
  · rw [List.mem_map] at he
    obtain ⟨rv, hrv, rfl⟩ := he
    have := hg.2.2 rv hrv
    exact ⟨Or.inr ⟨by simp, by simp; omega⟩, Or.inl (by simp; omega)⟩

end K2

namespace K2

theorem c01 (H : BNet) (hH : H.WF) (c : ℕ → Bool)
    (hopt : ∀ x < H.size, incS H.size x (fun u => c u == c x) (Ls H) ≤
      incS H.size x (fun u => c u != c x) (Ls H)) : c 0 ≠ c 1 := by
  intro h
  have hV := hH.1
  have hs : 1 < H.size := by unfold BNet.size; omega
  have h1 := hopt 1 hs
  unfold Ls at h1
  rw [incS_cons, incS_cons] at h1
  have h2 := incS_le H.size 1 (fun u => c u != c 1) H.allEdges
  have h3 : inc H.size 1 (fun u => c u == c 1) (0, 1, H.bigW) = H.bigW := by
    unfold inc; simp [h]; omega
  have h4 : inc H.size 1 (fun u => c u != c 1) (0, 1, H.bigW) = 0 := by
    unfold inc; simp [h]
  have h5 : H.bigW = 1 + (H.allEdges.map (fun e => e.2.2)).sum := rfl
  omega

theorem incS_gate (H : BNet) (hH : H.WF) (i : ℕ) (hi : i < H.G.length) (x : ℕ)
    (hx1 : H.off i ≤ x) (hx2 : x < H.off i + H.G[i].gates.length) (P : ℕ → Bool) :
    incS H.size x P (Ls H) = incS H.size x P (H.G[i].edgesAt (H.off i)) := by
  have hV := hH.1
  have hVo := V_le_off H i
  unfold Ls
  rw [incS_cons, inc_zero _ _ _ _ (by simp; omega) (by simp; omega), incS_allEdges,
    incS_zero _ _ _ H.E (fun e he => by have := hH.2.1 e he; omega)]
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin H.G.length)]
  · simp
  · intro i' _ hne
    apply incS_zero
    intro e he
    have hne' : i ≠ i'.val := fun hh => hne (Fin.ext hh.symm)
    have hd := off_disj H i i' hi i'.isLt hne' x hx1 hx2
    have hr := edgesAt_range _ H.V (H.off i') (hH.2.2 _ (List.getElem_mem _)) (V_le_off H i') (by omega) e he
    constructor
    · intro hh; subst hh; omega
    · intro hh; subst hh; omega
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem ref_lt (g : Gadget) (V o : ℕ) (hg : g.WF V) (hVo : V ≤ o) (r j : ℕ)
    (hr : r < g.inputs.length + j) : ref g o r < o + j := by
  unfold ref
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
    have := (hg.1 _ (List.getElem_mem h)).2
    omega
  · omega

theorem inc_to (n x : ℕ) (P : ℕ → Bool) (y W : ℕ) (h1 : y ≠ x) (h2 : y < n) :
    inc n x P (y, x, W) = if P y = true then W else 0 := by
  unfold inc
  by_cases hp : P y = true
  · simp [hp, h1, h2]
  · simp [hp, h1]

def Rg (g : Gadget) (j : ℕ) : ℕ :=
  ∑ j' : Fin g.gates.length, (if j < j'.val then 2 * g.gw j' else 0) + g.outs.length * g.scale

theorem outs_le (n x : ℕ) (P : ℕ → Bool) (g : Gadget) (o : ℕ) :
    (g.outs.map (fun rv => inc n x P (o + (rv.1 - g.inputs.length), rv.2, g.scale))).sum ≤
      g.outs.length * g.scale := by
  have := List.sum_le_card_nsmul
    (g.outs.map (fun rv => inc n x P (o + (rv.1 - g.inputs.length), rv.2, g.scale))) g.scale
    (by
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨rv, _, rfl⟩ := hy
      exact inc_le _ _ _ _)
  simpa using this

theorem gate_split (g : Gadget) (V o n : ℕ) (hg : g.WF V) (hVo : V ≤ o) (hV : 0 < V)
    (hn : o + g.gates.length ≤ n) (j : ℕ) (hj : j < g.gates.length) (P : ℕ → Bool) :
    (if P (ref g o g.gates[j].1) = true then g.gw j else 0) +
      (if P (ref g o g.gates[j].2) = true then g.gw j else 0) + (if P 0 = true then g.gw j else 0) ≤
      incS n (o + j) P (g.edgesAt o) ∧
    incS n (o + j) P (g.edgesAt o) ≤
      (if P (ref g o g.gates[j].1) = true then g.gw j else 0) +
      (if P (ref g o g.gates[j].2) = true then g.gw j else 0) + (if P 0 = true then g.gw j else 0) +
        Rg g j := by
  have hab := hg.2.1 j hj
  have hA := ref_lt g V o hg hVo _ j hab.1
  have hB := ref_lt g V o hg hVo _ j hab.2
  have hT : inc n (o + j) P (ref g o g.gates[j].1, o + j, g.gw j) +
      inc n (o + j) P (ref g o g.gates[j].2, o + j, g.gw j) + inc n (o + j) P (0, o + j, g.gw j) =
      (if P (ref g o g.gates[j].1) = true then g.gw j else 0) +
      (if P (ref g o g.gates[j].2) = true then g.gw j else 0) + (if P 0 = true then g.gw j else 0) := by
    rw [inc_to _ _ _ _ _ (by omega) (by omega), inc_to _ _ _ _ _ (by omega) (by omega),
      inc_to _ _ _ _ _ (by omega) (by omega)]
  rw [incS_edgesAt, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin g.gates.length))]
  simp only [Fin.getElem_fin] at hT ⊢
  rw [hT]
  refine ⟨by omega, ?_⟩
  have hrest : ∑ j' ∈ Finset.univ.erase (⟨j, hj⟩ : Fin g.gates.length),
      (inc n (o + j) P (ref g o g.gates[j'.val].1, o + j'.val, g.gw j'.val) +
        inc n (o + j) P (ref g o g.gates[j'.val].2, o + j'.val, g.gw j'.val) +
          inc n (o + j) P (0, o + j'.val, g.gw j'.val)) ≤
      ∑ j' : Fin g.gates.length, (if j < j'.val then 2 * g.gw j' else 0) := by
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
    intro j' hj'
    have hne : j'.val ≠ j := fun hh => (Finset.mem_erase.1 hj').1 (Fin.ext hh)
    have hab' := hg.2.1 j' j'.isLt
    have hA' := ref_lt g V o hg hVo _ j' hab'.1
    have hB' := ref_lt g V o hg hVo _ j' hab'.2
    have h0 : inc n (o + j) P (0, o + j', g.gw j') = 0 := inc_zero _ _ _ _ (by simp; omega) (by simp; omega)
    rw [h0]
    by_cases hlt : j < j'.val
    · rw [if_pos hlt]
      have := inc_le n (o + j) P (ref g o g.gates[j'.val].1, o + j'.val, g.gw j'.val)
      have := inc_le n (o + j) P (ref g o g.gates[j'.val].2, o + j'.val, g.gw j'.val)
      simp only [] at *
      omega
    · rw [if_neg hlt, inc_zero _ _ _ _ (by simp; omega) (by simp; omega),
        inc_zero _ _ _ _ (by simp; omega) (by simp; omega)]
  have := outs_le n (o + j) P g o
  unfold Rg
  omega

theorem geo (j : ℕ) : ∀ m, j + 1 ≤ m →
    3 * ∑ j' ∈ Finset.range m, (if j < j' then 4 ^ (m - j') else 0) + 4 ≤ 4 ^ (m - j) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero (fun j' hj' => by simp at hj'; rw [if_neg (by omega)])]
    simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ, if_pos (by omega)]
    have e : ∑ j' ∈ Finset.range m, (if j < j' then 4 ^ (m + 1 - j') else 0) =
        4 * ∑ j' ∈ Finset.range m, (if j < j' then 4 ^ (m - j') else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j' hj'
      simp at hj'
      split_ifs
      · rw [show m + 1 - j' = (m - j') + 1 by omega, pow_succ]; ring
      · simp
    rw [e, show m + 1 - j = (m - j) + 1 by omega, pow_succ, show m + 1 - m = 1 by omega]
    omega

theorem Rg_lt (g : Gadget) (j : ℕ) (hj : j < g.gates.length) (hs : 0 < g.scale) : Rg g j < g.gw j := by
  unfold Rg Gadget.gw
  set m := g.gates.length
  set O := g.outs.length
  set s := g.scale
  have e : ∑ j' : Fin m, (if j < j'.val then 2 * ((O + 1) * s * 4 ^ (m - j'.val)) else 0) =
      2 * ((O + 1) * s) * ∑ j' ∈ Finset.range m, (if j < j' then 4 ^ (m - j') else 0) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j' => 2 * ((O + 1) * s) * (if j < j' then 4 ^ (m - j') else 0))]
    apply Finset.sum_congr rfl
    intro j' _
    split_ifs <;> ring
  rw [e]
  have hg := geo j m (by omega)
  set G := ∑ j' ∈ Finset.range m, (if j < j' then 4 ^ (m - j') else 0)
  have hX : 0 < (O + 1) * s := by positivity
  have : (O + 1) * s * (3 * G + 4) ≤ (O + 1) * s * 4 ^ (m - j) := Nat.mul_le_mul_left _ hg
  nlinarith

end K2

namespace K2

theorem gate_correct (H : BNet) (hH : H.WF) (c : ℕ → Bool)
    (hopt : ∀ x < H.size, incS H.size x (fun u => c u == c x) (Ls H) ≤
      incS H.size x (fun u => c u != c x) (Ls H))
    (i : ℕ) (hi : i < H.G.length) (j : ℕ) (hj : j < H.G[i].gates.length) (hs : 0 < H.G[i].scale) :
    BNet.blk c (H.off i + j) = !(BNet.blk c (ref H.G[i] (H.off i) H.G[i].gates[j].1) ||
      BNet.blk c (ref H.G[i] (H.off i) H.G[i].gates[j].2)) := by
  have hV := hH.1
  have hg : H.G[i].WF H.V := hH.2.2 _ (List.getElem_mem hi)
  have hVo := V_le_off H i
  have hn := off_end H i hi
  have h := hopt (H.off i + j) (by omega)
  rw [incS_gate H hH i hi _ (by omega) (by omega), incS_gate H hH i hi _ (by omega) (by omega)] at h
  have s1 := (gate_split H.G[i] H.V (H.off i) H.size hg hVo (by omega) hn j hj
    (fun u => c u == c (H.off i + j))).1
  have s2 := (gate_split H.G[i] H.V (H.off i) H.size hg hVo (by omega) hn j hj
    (fun u => c u != c (H.off i + j))).2
  have hR := Rg_lt H.G[i] j hj hs
  have key := le_trans s1 (le_trans h s2)
  clear h s1 s2
  unfold BNet.blk
  beta_reduce at key
  generalize c (ref H.G[i] (H.off i) H.G[i].gates[j].1) = a at *
  generalize c (ref H.G[i] (H.off i) H.G[i].gates[j].2) = a' at *
  generalize c 0 = t at *
  generalize c (H.off i + j) = xx at *
  generalize Rg H.G[i] j = R at *
  generalize H.G[i].gw j = W at *
  cases a <;> cases a' <;> cases t <;> cases xx <;> simp at key ⊢ <;> omega

theorem wires_correct (g : Gadget) (o : ℕ) (c : ℕ → Bool)
    (hab : ∀ j (hj : j < g.gates.length), (g.gates[j]).1 < g.inputs.length + j ∧
      (g.gates[j]).2 < g.inputs.length + j)
    (hgate : ∀ j (hj : j < g.gates.length), BNet.blk c (o + j) =
      !(BNet.blk c (ref g o g.gates[j].1) || BNet.blk c (ref g o g.gates[j].2))) :
    ∀ r < g.inputs.length + g.gates.length,
      (g.wires (g.inputs.map (BNet.blk c))).getD r false = BNet.blk c (ref g o r) := by
  have claim : ∀ j, j ≤ g.gates.length →
      ((g.gates.take j).foldl (fun acc p => acc ++ [!(acc.getD p.1 false || acc.getD p.2 false)])
          (g.inputs.map (BNet.blk c))).length = g.inputs.length + j ∧
      ∀ r < g.inputs.length + j,
        ((g.gates.take j).foldl (fun acc p => acc ++ [!(acc.getD p.1 false || acc.getD p.2 false)])
          (g.inputs.map (BNet.blk c))).getD r false = BNet.blk c (ref g o r) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simp, ?_⟩
      intro r hr
      simp only [List.take_zero, List.foldl_nil]
      have hr' : r < g.inputs.length := by omega
      rw [List.getD_eq_getElem _ _ (by simpa using hr'), List.getElem_map]
      unfold ref
      rw [if_pos hr', List.getD_eq_getElem _ _ hr']
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (g.gates.take j).foldl (fun acc p => acc ++ [!(acc.getD p.1 false || acc.getD p.2 false)])
          (g.inputs.map (BNet.blk c)) with hacc
      refine ⟨by simp [ih1]; omega, ?_⟩
      intro r hr
      have hab' := hab j (by omega)
      by_cases hrj : r < g.inputs.length + j
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact ih2 r hrj
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        have hr2 : r - acc.length = 0 := by omega
        rw [hr2]
        simp only [List.getD_cons_zero]
        rw [ih2 _ hab'.1, ih2 _ hab'.2, ← hgate j (by omega)]
        have : r = g.inputs.length + j := by omega
        subst this
        unfold ref
        rw [if_neg (by omega)]
        congr 1
        omega
  intro r hr
  have := (claim g.gates.length le_rfl).2 r hr
  rw [List.take_length] at this
  exact this

end K2

namespace K2

theorem core_eq (E : List (ℕ × ℕ × ℕ)) (V n v : ℕ) (hVn : V ≤ n)
    (hE : ∀ e ∈ E, e.1 < V ∧ e.2.1 < V ∧ e.1 ≠ e.2.1) (P : ℕ → Bool) :
    incS n v P E = (((E.filterMap (fun e => if e.1 = v then some (e.2.1, e.2.2)
      else if e.2.1 = v then some (e.1, e.2.2) else none)).filter (fun e => P e.1)).map
        (fun e => e.2)).sum := by
  induction E with
  | nil => simp [incS]
  | cons e E ih =>
    rw [incS_cons, ih (fun e' he' => hE e' (List.mem_cons_of_mem _ he'))]
    have he := hE e List.mem_cons_self
    rw [List.filterMap_cons]
    by_cases h1 : e.1 = v
    · have h2 : e.2.1 ≠ v := by omega
      simp only [h1, if_true]
      unfold inc
      by_cases hp : P e.2.1 = true
      · rw [if_pos ⟨h1, h2, by omega, hp⟩]
        simp [hp]
      · rw [if_neg (fun hh => hp hh.2.2.2), if_neg (fun hh => h2 hh.1)]
        simp [hp]
    · by_cases h2 : e.2.1 = v
      · simp only [h1, h2, if_true, if_false]
        unfold inc
        rw [if_neg (fun hh => h1 hh.1)]
        by_cases hp : P e.1 = true
        · rw [if_pos ⟨h2, h1, by omega, hp⟩]
          simp [hp]
        · rw [if_neg (fun hh => hp hh.2.2.2)]
          simp [hp]
      · simp only [h1, h2, if_false]
        rw [inc_zero _ _ _ _ h1 h2]
        simp

theorem outs_eq (g : Gadget) (V o n v s : ℕ) (hg : g.WF V) (hVo : V ≤ o)
    (hn : o + g.gates.length ≤ n) (hvV : v < V) (P : ℕ → Bool) :
    (g.outs.map (fun rv => inc n v P (o + (rv.1 - g.inputs.length), rv.2, s))).sum =
      ((g.outs.filter (fun rv => rv.2 == v)).map
        (fun rv => if P (o + (rv.1 - g.inputs.length)) = true then s else 0)).sum := by
  rw [sum_filter_map]
  congr 1
  apply List.map_congr_left
  intro rv hrv
  have := hg.2.2 rv hrv
  by_cases h : rv.2 = v
  · rw [if_pos (by simpa using h)]
    have e : (o + (rv.1 - g.inputs.length), rv.2, s) = (o + (rv.1 - g.inputs.length), v, s) := by rw [h]
    rw [e, inc_to _ _ _ _ _ (by omega) (by omega)]
  · rw [if_neg (by simpa using h), inc_zero _ _ _ _ (by simp; omega) (by simpa using h)]

def biasG (g : Gadget) (c : ℕ → Bool) (v : ℕ) (Q : Bool → Bool) : ℕ :=
  ((((g.outs.filter (fun rv => rv.2 == v)).map (fun rv =>
    (!(if (g.wires (g.inputs.map (BNet.blk c))).getD rv.1 false then c 0 else !c 0), g.scale))).filter
      (fun t => Q t.1)).map (fun t => t.2)).sum

def lookG (g : Gadget) (v : ℕ) : ℕ :=
  (g.gates.zipIdx.map (fun pj =>
    (if pj.1.1 < g.inputs.length ∧ g.inputs.getD pj.1.1 0 = v then g.gw pj.2 else 0) +
    (if pj.1.2 < g.inputs.length ∧ g.inputs.getD pj.1.2 0 = v then g.gw pj.2 else 0))).sum

theorem bias_out (g : Gadget) (V o : ℕ) (hg : g.WF V) (c : ℕ → Bool) (v : ℕ) (Q : Bool → Bool)
    (hw : 0 < g.scale → ∀ r < g.inputs.length + g.gates.length,
      (g.wires (g.inputs.map (BNet.blk c))).getD r false = BNet.blk c (ref g o r)) :
    biasG g c v Q = ((g.outs.filter (fun rv => rv.2 == v)).map
        (fun rv => if Q (!c (o + (rv.1 - g.inputs.length))) = true then g.scale else 0)).sum := by
  unfold biasG
  rw [sum_filter_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro rv hrv
  simp only [Function.comp]
  rcases Nat.eq_zero_or_pos g.scale with hs | hs
  · simp [hs]
  · have hrv' := hg.2.2 rv (List.mem_filter.1 hrv).1
    have href : ref g o rv.1 = o + (rv.1 - g.inputs.length) := by
      unfold ref
      rw [if_neg (by omega)]
    rw [hw hs rv.1 hrv'.2.1, href]
    unfold BNet.blk
    cases h1 : c (o + (rv.1 - g.inputs.length)) <;> cases h2 : c 0 <;> simp [h1, h2]

theorem look_le (g : Gadget) (V o n v a j W : ℕ) (P : ℕ → Bool) (hVo : V ≤ o) (hvV : v < V) :
    inc n v P (ref g o a, o + j, W) ≤
      if a < g.inputs.length ∧ g.inputs.getD a 0 = v then W else 0 := by
  by_cases h : ref g o a = v
  · have ha : a < g.inputs.length := by
      by_contra hh
      unfold ref at h
      rw [if_neg hh] at h
      omega
    have hd : g.inputs.getD a 0 = v := by
      unfold ref at h
      rwa [if_pos ha] at h
    rw [if_pos ⟨ha, hd⟩]
    exact inc_le _ _ _ _
  · rw [inc_zero _ _ _ _ h (by simp; omega)]
    exact Nat.zero_le _

theorem gadget_core (g : Gadget) (V o n : ℕ) (hg : g.WF V) (hVo : V ≤ o)
    (hn : o + g.gates.length ≤ n) (c : ℕ → Bool) (v : ℕ) (hv2 : 2 ≤ v) (hvV : v < V)
    (hw : 0 < g.scale → ∀ r < g.inputs.length + g.gates.length,
      (g.wires (g.inputs.map (BNet.blk c))).getD r false = BNet.blk c (ref g o r)) :
    biasG g c v (fun t => t != c v) ≤ incS n v (fun u => c u == c v) (g.edgesAt o) ∧
      incS n v (fun u => c u != c v) (g.edgesAt o) ≤ biasG g c v (fun t => t == c v) + lookG g v := by
  rw [incS_edgesAt, incS_edgesAt, outs_eq g V o n v g.scale hg hVo hn hvV,
    outs_eq g V o n v g.scale hg hVo hn hvV, bias_out g V o hg c v _ hw, bias_out g V o hg c v _ hw]
  have e1 : ((g.outs.filter (fun rv => rv.2 == v)).map
        (fun rv => if (fun t => t != c v) (!c (o + (rv.1 - g.inputs.length))) = true then g.scale else 0)).sum =
      ((g.outs.filter (fun rv => rv.2 == v)).map
        (fun rv => if (fun u => c u == c v) (o + (rv.1 - g.inputs.length)) = true then g.scale else 0)).sum := by
    congr 1
    apply List.map_congr_left
    intro rv _
    beta_reduce
    generalize c (o + (rv.1 - g.inputs.length)) = a
    generalize c v = a'
    cases a <;> cases a' <;> simp
  have e2 : ((g.outs.filter (fun rv => rv.2 == v)).map
        (fun rv => if (fun t => t == c v) (!c (o + (rv.1 - g.inputs.length))) = true then g.scale else 0)).sum =
      ((g.outs.filter (fun rv => rv.2 == v)).map
        (fun rv => if (fun u => c u != c v) (o + (rv.1 - g.inputs.length)) = true then g.scale else 0)).sum := by
    congr 1
    apply List.map_congr_left
    intro rv _
    beta_reduce
    generalize c (o + (rv.1 - g.inputs.length)) = a
    generalize c v = a'
    cases a <;> cases a' <;> simp
  beta_reduce at e1 e2 ⊢
  refine ⟨by omega, ?_⟩
  have hT : ∑ j : Fin g.gates.length,
      (inc n v (fun u => c u != c v) (ref g o g.gates[j].1, o + j, g.gw j) +
        inc n v (fun u => c u != c v) (ref g o g.gates[j].2, o + j, g.gw j) +
        inc n v (fun u => c u != c v) (0, o + j, g.gw j)) ≤ lookG g v := by
    unfold lookG
    rw [sumZ]
    apply Finset.sum_le_sum
    intro j _
    have h0 : inc n v (fun u => c u != c v) (0, o + j, g.gw j) = 0 :=
      inc_zero _ _ _ _ (by simp; omega) (by simp; omega)
    rw [h0, add_zero]
    exact Nat.add_le_add (look_le g V o n v _ j _ _ hVo hvV) (look_le g V o n v _ j _ _ hVo hvV)
  omega

theorem sum_flatMap' {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem main (H : BNet) (hH : H.WF) (b : Fin H.size → Bool)
    (hb : NetworkEquilibriumCLS.LinearNash.LocalMaxCut H.compileW b) : H.RobustOpt (H.restrict b) := by
  set c := H.restrict b with hc
  have hopt : ∀ x < H.size, incS H.size x (fun u => c u == c x) (Ls H) ≤
      incS H.size x (fun u => c u != c x) (Ls H) := fun x hx => opt H b hb x hx
  refine ⟨c01 H hH c hopt, ?_⟩
  intro v hv2 hvV
  have hV := hH.1
  have hVs : H.V ≤ H.size := by unfold BNet.size; omega
  have hw : ∀ i (hi : i < H.G.length), 0 < H.G[i].scale →
      ∀ r < H.G[i].inputs.length + H.G[i].gates.length,
        (H.G[i].wires (H.G[i].inputs.map (BNet.blk c))).getD r false =
          BNet.blk c (ref H.G[i] (H.off i) r) := fun i hi hs =>
    wires_correct _ _ c (hH.2.2 _ (List.getElem_mem hi)).2.1
      (fun j hj => gate_correct H hH c hopt i hi j hj hs)
  have hgc := fun (i : Fin H.G.length) => gadget_core H.G[i] H.V (H.off i) H.size
    (hH.2.2 _ (List.getElem_mem i.isLt)) (V_le_off H i) (off_end H i i.isLt) c v hv2 hvV (hw i i.isLt)
  have h := hopt v (by omega)
  unfold Ls at h
  rw [incS_cons, incS_cons, inc_zero _ _ _ _ (by simp; omega) (by simp; omega),
    inc_zero _ _ _ _ (by simp; omega) (by simp; omega), incS_allEdges, incS_allEdges,
    core_eq H.E H.V H.size v hVs hH.2.1, core_eq H.E H.V H.size v hVs hH.2.1] at h
  have s1 : ∑ i : Fin H.G.length, biasG H.G[i] c v (fun t => t != c v) ≤
      ∑ i : Fin H.G.length, incS H.size v (fun u => c u == c v) (H.G[i].edgesAt (H.off i)) :=
    Finset.sum_le_sum (fun i _ => (hgc i).1)
  have s2 : ∑ i : Fin H.G.length, incS H.size v (fun u => c u != c v) (H.G[i].edgesAt (H.off i)) ≤
      ∑ i : Fin H.G.length, (biasG H.G[i] c v (fun t => t == c v) + lookG H.G[i] v) :=
    Finset.sum_le_sum (fun i _ => (hgc i).2)
  rw [Finset.sum_add_distrib] at s2
  have b1 : (((H.biasNbr c v).filter (fun t => t.1 != c v)).map (fun t => t.2)).sum =
      ∑ i : Fin H.G.length, biasG H.G[i] c v (fun t => t != c v) := by
    unfold BNet.biasNbr
    rw [List.filter_flatMap, sum_flatMap, sumL]
    rfl
  have b2 : (((H.biasNbr c v).filter (fun t => t.1 == c v)).map (fun t => t.2)).sum =
      ∑ i : Fin H.G.length, biasG H.G[i] c v (fun t => t == c v) := by
    unfold BNet.biasNbr
    rw [List.filter_flatMap, sum_flatMap, sumL]
    rfl
  have b3 : H.lookW v = ∑ i : Fin H.G.length, lookG H.G[i] v := by
    unfold BNet.lookW
    rw [sum_flatMap', sumL]
    rfl
  have b4 : H.coreNbr v = H.E.filterMap (fun e => if e.1 = v then some (e.2.1, e.2.2)
      else if e.2.1 = v then some (e.1, e.2.2) else none) := rfl
  rw [b1, b2, b3, b4]
  omega

end K2

theorem solution (H : NetworkEquilibriumCLS.LinearNash.Diss.BNet)
    (hH : H.WF) (b : Fin H.size → Bool) (hb : NetworkEquilibriumCLS.LinearNash.LocalMaxCut H.compileW b) :
    H.RobustOpt (H.restrict b) := K2.main H hH b hb
