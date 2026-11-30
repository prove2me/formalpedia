-- Prove2me | Definitions.hex_72.hex_4b.Def_CB_33
-- name    : CB_33
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:01:14.478349+00:00
-- url     : https://prove2.me/theorems/724b21e4-efd5-512d-9cd2-03b968a52e1b
-- title:
--   Coordinating Boundaries library, part 33
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LM2.Greedy`, `Solutions.LM2.Feas`, `Solutions.LM2.Seq`, `Solutions.LM2.Wt`, `Solutions.LM2.Round`, `Stub:CoordBoundaries.Throughput.LM.greedy_feas`, `Stub:CoordBoundaries.Throughput.LM.lm_round` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_34`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_f9.hex_a0.Def_CB_34

section
open Classical
namespace CoordBoundaries.Throughput.LM2
open Alg LM
def gstep (L : LInst) (M : ℕ) (st : List ℕ × LSched) (e : ℕ × ℕ) : List ℕ × LSched :=
  match (List.range M).find? (fun i => decide (st.1.getD i 0 ≤ e.2)) with
  | none => st
  | some i => (st.1.set i (e.2 + (job L e.1).1), st.2 ++ [(e.1, i, e.2)])
theorem greedy_eq (L : LInst) (c : List (ℕ × ℕ)) : greedyAssign L c =
    ((c.insertionSort (fun a b => a.2 ≤ b.2)).foldl (gstep L (min L.1 c.length))
      (List.replicate (min L.1 c.length) 0, [])).2 := rfl
def pj (L : LInst) (j : ℕ) : ℕ := (job L j).1
def key (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (t.1, t.2.2)
theorem getD_set_self (l : List ℕ) (i v : ℕ) (hi : i < l.length) : (l.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem getD_set_ne (l : List ℕ) (i k v : ℕ) (h : i ≠ k) : (l.set i v).getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, h]
structure Inv (L : LInst) (M : ℕ) (proc : List (ℕ × ℕ)) (st : List ℕ × LSched) : Prop where
  len : st.1.length = M
  sub : (st.2.map key).Sublist proc
  mach : ∀ t ∈ st.2, t.2.1 < M
  free : ∀ i < M, st.1.getD i 0 = 0 ∨ ∃ t ∈ st.2, t.2.1 = i ∧ st.1.getD i 0 = t.2.2 + pj L t.1
  endle : ∀ t ∈ st.2, t.2.2 + pj L t.1 ≤ st.1.getD t.2.1 0
  disj : ∀ t ∈ st.2, ∀ u ∈ st.2,
    t.1 = u.1 ∨ t.2.1 ≠ u.2.1 ∨ t.2.2 + pj L t.1 ≤ u.2.2 ∨ u.2.2 + pj L u.1 ≤ t.2.2
theorem inv_init (L : LInst) (M : ℕ) : Inv L M [] (List.replicate M 0, []) where
  len := by simp
  sub := by simp
  mach := by simp
  free := by intro i hi; left; simp [List.getD_eq_getElem?_getD, hi]
  endle := by simp
  disj := by simp
def covB (L : LInst) (t : ℕ) (x : ℕ × ℕ) : Bool := decide (x.2 ≤ t ∧ t < x.2 + pj L x.1)
theorem inv_step (L : LInst) (M : ℕ) (proc : List (ℕ × ℕ)) (st : List ℕ × LSched) (e : ℕ × ℕ)
    (hInv : Inv L M proc st) (hnd : proc.Nodup) (hle : ∀ x ∈ proc, x.2 ≤ e.2) :
    Inv L M (proc ++ [e]) (gstep L M st e) ∧ (∀ t ∈ st.2, t ∈ (gstep L M st e).2) ∧
      ((∃ t ∈ (gstep L M st e).2, key t = e) ∨ M ≤ (proc.filter (covB L e.2)).length) := by
  unfold gstep
  rcases hf : (List.range M).find? (fun i => decide (st.1.getD i 0 ≤ e.2)) with _ | i
  · 
    simp only
    refine ⟨⟨hInv.len, hInv.sub.trans (List.sublist_append_left _ _), hInv.mach, hInv.free,
      hInv.endle, hInv.disj⟩, fun t ht => ht, Or.inr ?_⟩
    have hbusy : ∀ i < M, e.2 < st.1.getD i 0 := by
      intro i hi
      have := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
      simpa using this
    have hT : ∀ i : Fin M, ∃ t, t ∈ st.2 ∧ t.2.1 = i ∧ st.1.getD i 0 = t.2.2 + pj L t.1 := by
      intro i
      rcases hInv.free i i.2 with h0 | ⟨t, ht, h1, h2⟩
      · have := hbusy i i.2; omega
      · exact ⟨t, ht, h1, h2⟩
    choose T hT using hT
    have hndk : (st.2.map key).Nodup := hInv.sub.nodup hnd
    have hinj : ∀ i i' : Fin M, key (T i) = key (T i') → i = i' := by
      intro i i' h
      have := List.inj_on_of_nodup_map hndk (hT i).1 (hT i').1 h
      apply Fin.ext
      rw [← (hT i).2.1, ← (hT i').2.1, this]
    have hlist : ((List.finRange M).map fun i => key (T i)).Nodup :=
      (List.nodup_finRange M).map_on fun i _ i' _ h => hinj i i' h
    have hsub : ((List.finRange M).map fun i => key (T i)) ⊆ proc.filter (covB L e.2) := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      have hmem : key (T i) ∈ proc := hInv.sub.subset (List.mem_map.mpr ⟨T i, (hT i).1, rfl⟩)
      refine List.mem_filter.mpr ⟨hmem, ?_⟩
      have h1 := hle _ hmem
      have h2 := hbusy i i.2
      rw [(hT i).2.2] at h2
      simp only [key] at h1 h2
      exact decide_eq_true ⟨h1, h2⟩
    have := (List.subperm_of_subset hlist hsub).length_le
    simpa using this
  · 
    have hpi := List.find?_some hf
    simp only [decide_eq_true_eq] at hpi
    have hiM : i < M := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hilen : i < st.1.length := by rw [hInv.len]; exact hiM
    simp only
    set ne : ℕ × ℕ × ℕ := (e.1, i, e.2) with hne
    have hmem : ∀ t, t ∈ st.2 ++ [ne] ↔ t ∈ st.2 ∨ t = ne := by intro t; simp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun t ht => List.mem_append_left _ ht,
      Or.inl ⟨ne, by simp, rfl⟩⟩
    · simp [hInv.len]
    · simp only [List.map_append, List.map_cons, List.map_nil]
      exact hInv.sub.append (List.Sublist.refl _)
    · intro t ht
      rcases (hmem t).mp ht with ht | rfl
      · exact hInv.mach t ht
      · exact hiM
    · intro k hk
      by_cases hik : i = k
      · subst hik
        right; exact ⟨ne, by simp, rfl, by rw [getD_set_self _ _ _ hilen]; rfl⟩
      · rw [getD_set_ne _ _ _ _ hik]
        rcases hInv.free k hk with h0 | ⟨t, ht, h1, h2⟩
        · left; exact h0
        · right; exact ⟨t, List.mem_append_left _ ht, h1, h2⟩
    · intro t ht
      rcases (hmem t).mp ht with ht | rfl
      · by_cases hik : i = t.2.1
        · rw [← hik, getD_set_self _ _ _ hilen]
          have := hInv.endle t ht
          rw [← hik] at this
          omega
        · rw [getD_set_ne _ _ _ _ hik]; exact hInv.endle t ht
      · rw [getD_set_self _ _ _ hilen]; simp [hne, pj]
    · have hold : ∀ t ∈ st.2, t.2.1 = i → t.2.2 + pj L t.1 ≤ e.2 := by
        intro t ht hti
        have := hInv.endle t ht
        rw [hti] at this
        omega
      intro t ht u hu
      rcases (hmem t).mp ht with ht | rfl <;> rcases (hmem u).mp hu with hu | rfl
      · exact hInv.disj t ht u hu
      · by_cases hti : t.2.1 = i
        · right; right; left; exact hold t ht hti
        · right; left; exact hti
      · by_cases hui : u.2.1 = i
        · right; right; right; exact hold u hu hui
        · right; left; exact fun h => hui h.symm
      · left; rfl
theorem fold_main (L : LInst) (M : ℕ) :
    ∀ (rest proc : List (ℕ × ℕ)) (st : List ℕ × LSched), Inv L M proc st →
      (proc ++ rest).Nodup → (proc ++ rest).Pairwise (fun a b => a.2 ≤ b.2) →
      Inv L M (proc ++ rest) (rest.foldl (gstep L M) st) ∧
      (∀ t ∈ st.2, t ∈ (rest.foldl (gstep L M) st).2) ∧
      ∀ e ∈ rest, (∃ t ∈ (rest.foldl (gstep L M) st).2, key t = e) ∨
        ∃ pre, pre ++ [e] <+: proc ++ rest ∧ M ≤ (pre.filter (covB L e.2)).length := by
  intro rest
  induction rest with
  | nil => intro proc st h _ _; simpa using h
  | cons e rest ih =>
    intro proc st hInv hnd hsort
    have hnd' : proc.Nodup := (List.nodup_append.mp hnd).1
    have hle : ∀ x ∈ proc, x.2 ≤ e.2 := by
      intro x hx
      exact (List.pairwise_append.mp hsort).2.2 x hx e List.mem_cons_self
    obtain ⟨hI1, hI2, hI3⟩ := inv_step L M proc st e hInv hnd' hle
    have hnd2 : (proc ++ [e] ++ rest).Nodup := by simpa using hnd
    have hsort2 : (proc ++ [e] ++ rest).Pairwise (fun a b => a.2 ≤ b.2) := by simpa using hsort
    obtain ⟨hJ1, hJ2, hJ3⟩ := ih (proc ++ [e]) _ hI1 hnd2 hsort2
    simp only [List.foldl_cons]
    refine ⟨by simpa using hJ1, fun t ht => hJ2 t (hI2 t ht), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases hI3 with ⟨t, ht, hk⟩ | hcnt
      · left; exact ⟨t, hJ2 t ht, hk⟩
      · right; exact ⟨proc, by simp, hcnt⟩
    · rcases hJ3 x hx with h | ⟨pre, hpre, hc⟩
      · left; exact h
      · right; exact ⟨pre, by simpa using hpre, hc⟩
end CoordBoundaries.Throughput.LM2
end
section
open Classical
namespace CoordBoundaries.Throughput.LM2
open Alg LM
theorem greedy_props (L : LInst) (c : List (ℕ × ℕ)) (hc : c.Nodup) :
    (∀ t ∈ greedyAssign L c, key t ∈ c) ∧ ((greedyAssign L c).map key).Nodup ∧
    (∀ t ∈ greedyAssign L c, t.2.1 < min L.1 c.length) ∧
    (∀ t ∈ greedyAssign L c, ∀ u ∈ greedyAssign L c,
      t.1 = u.1 ∨ t.2.1 ≠ u.2.1 ∨ t.2.2 + pj L t.1 ≤ u.2.2 ∨ u.2.2 + pj L u.1 ≤ t.2.2) ∧
    ∀ e ∈ c, (c.filter (fun x => decide (x ≠ e) && covB L e.2 x)).length < min L.1 c.length →
      ∃ t ∈ greedyAssign L c, key t = e := by
  have : Std.Total (fun a b : ℕ × ℕ => a.2 ≤ b.2) := ⟨fun a b => le_total _ _⟩
  have : IsTrans (ℕ × ℕ) (fun a b => a.2 ≤ b.2) := ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  set s := c.insertionSort (fun a b : ℕ × ℕ => a.2 ≤ b.2) with hs
  have hperm : List.Perm s c := List.perm_insertionSort _ _
  have hsnd : s.Nodup := hperm.nodup_iff.mpr hc
  have hsort : s.Pairwise (fun a b => a.2 ≤ b.2) := List.pairwise_insertionSort _ _
  set M := min L.1 c.length
  obtain ⟨hI, -, hA⟩ := fold_main L M s [] (List.replicate M 0, []) (inv_init L M)
    (by simpa using hsnd) (by simpa using hsort)
  rw [greedy_eq]
  simp only [List.nil_append] at hI hA
  have hsub := hI.sub
  refine ⟨fun t ht => hperm.subset (hsub.subset (List.mem_map_of_mem ht)), hsub.nodup hsnd,
    hI.mach, hI.disj, ?_⟩
  intro e he hlt
  rcases hA e (hperm.symm.subset he) with h | ⟨pre, hpre, hcnt⟩
  · exact h
  · exfalso
    have hpnd : (pre ++ [e]).Nodup := hpre.sublist.nodup hsnd
    have hpre_nd : pre.Nodup := (List.nodup_append.mp hpnd).1
    have hepre : e ∉ pre := by
      intro h
      have := (List.nodup_append.mp hpnd).2.2 e h e (List.mem_singleton_self _)
      exact this rfl
    have hsub2 : pre.filter (covB L e.2) ⊆ c.filter (fun x => decide (x ≠ e) && covB L e.2 x) := by
      intro x hx
      obtain ⟨hxp, hxc⟩ := List.mem_filter.mp hx
      refine List.mem_filter.mpr ⟨hperm.subset (hpre.sublist.subset (List.mem_append_left _ hxp)), ?_⟩
      have : x ≠ e := fun h => hepre (h ▸ hxp)
      simp [this, hxc]
    have := (List.subperm_of_subset (hpre_nd.filter _) hsub2).length_le
    omega
theorem chosen_mem (L : LInst) (E : List (ℕ × ℕ)) (picks : List ℕ) (x : ℕ × ℕ)
    (hx : x ∈ chosenLM L E picks) : x ∈ E ∧ x.1 < L.2.length ∧
      (opts E x.1)[picks.getD x.1 0]? = some x := by
  unfold chosenLM at hx
  obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hx
  rcases h : (opts E j)[picks.getD j 0]? with _ | e
  · rw [h] at hxj; simp at hxj
  · rw [h] at hxj
    simp only [List.mem_singleton] at hxj
    subst hxj
    have hmem : x ∈ opts E j := List.mem_of_getElem? h
    have hx1 : x.1 = j := by
      simpa [opts] using (List.mem_filter.mp hmem).2
    refine ⟨(List.mem_filter.mp hmem).1, by rw [hx1]; exact List.mem_range.mp hj, by rw [hx1]; exact h⟩
theorem chosen_fst_nodup (L : LInst) (E : List (ℕ × ℕ)) (picks : List ℕ) :
    ((chosenLM L E picks).map Prod.fst).Nodup := by
  unfold chosenLM
  rw [List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro j _
    rcases (opts E j)[picks.getD j 0]? with _ | e <;> simp
  · refine (List.nodup_range).pairwise_of_forall_ne ?_
    intro j _ k _ hjk
    have hb : ∀ j, ∀ y ∈ (match (opts E j)[picks.getD j 0]? with
        | none => [] | some e => [e]).map Prod.fst, y = j := by
      intro j y hy
      rcases h : (opts E j)[picks.getD j 0]? with _ | e
      · rw [h] at hy; simp at hy
      · rw [h] at hy
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        have hmem : e ∈ opts E j := List.mem_of_getElem? h
        simpa [opts] using (List.mem_filter.mp hmem).2
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro y hy1 hy2
    exact hjk ((hb j y hy1).symm.trans (hb k y hy2))
theorem greedy_feas' (L : LInst) (E : List (ℕ × ℕ)) (hE : CandOK L E) (picks : List ℕ) :
    feasB L (greedyAssign L (chosenLM L E picks)) = true := by
  set c := chosenLM L E picks
  have hcf := chosen_fst_nodup L E picks
  have hc : c.Nodup := List.Nodup.of_map _ hcf
  obtain ⟨hkey, hknd, hmach, hdisj, -⟩ := greedy_props L c hc
  set out := greedyAssign L c
  have hfst : (out.map (·.1)).Nodup := by
    have h1 : out.map (·.1) = (out.map key).map Prod.fst := by simp [key, Function.comp_def]
    rw [h1]
    refine List.Nodup.map_on ?_ hknd
    intro x hx y hy hxy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    have htc := hkey t ht
    have huc := hkey u hu
    have := List.inj_on_of_nodup_map hcf htc huc hxy
    exact this
  unfold feasB
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨⟨hfst, ?_⟩, ?_⟩
  · intro t ht
    have htE := (chosen_mem L E picks _ (hkey t ht))
    obtain ⟨h1, h2, h3⟩ := hE.2 _ htE.1
    simp only [key] at h1 h2 h3
    have := hmach t ht
    exact ⟨⟨⟨h1, by omega⟩, h2⟩, h3⟩
  · intro t ht u hu
    rcases hdisj t ht u hu with h | h | h | h
    · left; left; left; exact h
    · left; left; right; exact h
    · left; right; simpa [pj] using h
    · right; simpa [pj] using h
end CoordBoundaries.Throughput.LM2
end
section
open Classical Finset
namespace CoordBoundaries.Throughput.LM2
open Smp
theorem sum_fin_getD {β : Type*} (l : List β) (d : β) (K : ℕ) (hK : l.length ≤ K) (F : β → ℝ) :
    ∑ i : Fin K, (if (i : ℕ) < l.length then F (l.getD i d) else 0) = (l.map F).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < l.length then F (l.getD i d) else 0)]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hK) (fun i _ hi => by
    simp only [Finset.mem_range] at hi; simp [hi])]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))]
  clear hK
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons, ih]
    ring
theorem idealSeq_eq (wt : List ℕ → List ℕ) (w : ℕ → List ℕ) (hw : ∀ hist, wt hist = w hist.length)
    (K : ℕ) (hK : ∀ s, (w s).length ≤ K) (h : List ℕ → ℝ) :
    ∀ (T : ℕ) (hist : List ℕ), idealSeq wt h T hist =
      ∑ f : Fin T → Fin K, (∏ t : Fin T, ((w (hist.length + t)).getD (f t) 0 : ℝ) /
        ((w (hist.length + t)).sum : ℝ)) * h (hist ++ List.ofFn (fun t => (f t : ℕ))) := by
  intro T
  induction T with
  | zero => intro hist; simp [idealSeq]
  | succ T ih =>
    intro hist
    rw [idealSeq, hw hist]
    simp_rw [ih, List.length_append, List.length_singleton]
    set s := hist.length
    have hconv : ∑ i ∈ Finset.range (w s).length, ((w s).getD i 0 : ℝ) / ((w s).sum : ℝ) *
        ∑ g : Fin T → Fin K, (∏ t : Fin T, ((w (s + 1 + t)).getD (g t) 0 : ℝ) /
          ((w (s + 1 + t)).sum : ℝ)) * h (hist ++ [i] ++ List.ofFn (fun t => (g t : ℕ))) =
        ∑ i : Fin K, ((w s).getD i 0 : ℝ) / ((w s).sum : ℝ) *
        ∑ g : Fin T → Fin K, (∏ t : Fin T, ((w (s + 1 + t)).getD (g t) 0 : ℝ) /
          ((w (s + 1 + t)).sum : ℝ)) * h (hist ++ [(i : ℕ)] ++ List.ofFn (fun t => (g t : ℕ))) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ((w s).getD i 0 : ℝ) / ((w s).sum : ℝ) *
        ∑ g : Fin T → Fin K, (∏ t : Fin T, ((w (s + 1 + t)).getD (g t) 0 : ℝ) /
          ((w (s + 1 + t)).sum : ℝ)) * h (hist ++ [i] ++ List.ofFn (fun t => (g t : ℕ))))]
      apply Finset.sum_subset (Finset.range_subset_range.mpr (hK s))
      intro i _ hi
      simp only [Finset.mem_range, not_lt] at hi
      rw [List.getD_eq_default _ _ hi, Nat.cast_zero, zero_div, zero_mul]
    rw [hconv]
    rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => Fin K)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, Fin.val_zero, Fin.val_succ, add_zero]
    have hidx : ∀ t : Fin T, s + 1 + (t : ℕ) = s + ((t : ℕ) + 1) := fun t => by omega
    simp only [hidx, List.append_assoc, List.singleton_append]
    ring
end CoordBoundaries.Throughput.LM2
end
section
open Classical Finset
namespace CoordBoundaries.Throughput.LM2
open Alg LM Smp
def wS (E : List (ℕ × ℕ)) (Q D : ℕ) (a : ℕ × ℕ → ℕ) (s : ℕ) : List ℕ :=
  wtLM E Q D a (List.replicate s 0)
theorem wtLM_eq (E : List (ℕ × ℕ)) (Q D : ℕ) (a : ℕ × ℕ → ℕ) (hist : List ℕ) :
    wtLM E Q D a hist = wS E Q D a hist.length := by
  simp [wS, wtLM]
def oe (E : List (ℕ × ℕ)) (j i : ℕ) : ℕ × ℕ := (opts E j).getD i (0, 0)
theorem opts_len_le (E : List (ℕ × ℕ)) (j : ℕ) : (opts E j).length ≤ E.length :=
  List.length_filter_le _ _
theorem wS_len (E : List (ℕ × ℕ)) (Q D : ℕ) (a : ℕ × ℕ → ℕ) (s : ℕ) :
    (wS E Q D a s).length = (opts E s).length + 1 := by
  simp [wS, wtLM]
theorem wS_get (E : List (ℕ × ℕ)) (Q D : ℕ) (a : ℕ × ℕ → ℕ) (s i : ℕ) (hi : i < (opts E s).length) :
    (wS E Q D a s).getD i 0 = (D - 1) * a (oe E s i) := by
  simp only [wS, wtLM, List.length_replicate, oe]
  rw [List.getD_append _ _ _ _ (by simpa using hi)]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]
theorem wS_sum (E : List (ℕ × ℕ)) (Q D : ℕ) (a : ℕ × ℕ → ℕ) (s : ℕ)
    (h : ((opts E s).map a).sum ≤ Q) : (wS E Q D a s).sum = D * Q := by
  simp only [wS, wtLM, List.length_replicate, List.sum_append, List.sum_cons, List.sum_nil,
    add_zero]
  rw [List.sum_map_mul_left]
  have : (D - 1) * ((opts E s).map a).sum ≤ D * Q :=
    le_trans (Nat.mul_le_mul (Nat.sub_le _ _) h) le_rfl
  omega
theorem sum_div_cast {𝕜 : Type*} [Field 𝕜] (a : ℕ × ℕ → ℕ) (Q : ℕ) (l : List (ℕ × ℕ)) :
    (l.map fun e => (a e : 𝕜) / Q).sum = ((l.map a).sum : 𝕜) / Q := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, add_div]
theorem sum_map_ite_filter (l : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool) (F : ℕ × ℕ → ℝ) :
    (l.map fun e => if p e = true then F e else 0).sum = ((l.filter p).map F).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : p x = true <;> simp [hx, ih]
theorem sum_partition (E : List (ℕ × ℕ)) (n : ℕ) (hE : ∀ e ∈ E, e.1 < n) (F : ℕ × ℕ → ℝ) :
    ∑ j : Fin n, ((opts E j).map F).sum = (E.map F).sum := by
  induction E with
  | nil => simp [opts]
  | cons x E ih =>
    have ih' := ih (fun e he => hE e (List.mem_cons_of_mem _ he))
    have hx := hE x List.mem_cons_self
    have : ∀ j : Fin n, ((opts (x :: E) j).map F).sum =
        (if x.1 = (j : ℕ) then F x else 0) + ((opts E j).map F).sum := by
      intro j
      by_cases h : x.1 = (j : ℕ) <;> simp [opts, h]
    simp_rw [this]
    rw [Finset.sum_add_distrib, ih']
    simp only [List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.sum_eq_single ⟨x.1, hx⟩]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h; apply hj; exact Fin.ext h.symm
    · simp
theorem sum_fin_getD_nat (l : List ℕ) (K : ℕ) (hK : l.length ≤ K) :
    ∑ i : Fin K, ((l.getD i 0 : ℕ) : ℝ) = (l.sum : ℝ) := by
  have := sum_fin_getD l 0 K hK (fun x => (x : ℝ))
  rw [Nat.cast_list_sum]
  refine Eq.trans ?_ this
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]; simp
end CoordBoundaries.Throughput.LM2
end
section
open Classical Finset
namespace CoordBoundaries.Throughput.LM2
open Alg LM Smp
section
variable (L : LInst) (E : List (ℕ × ℕ)) (Q D : ℕ) (a : ℕ × ℕ → ℕ)
noncomputable def PP (s : ℕ) (i : Fin (E.length + 2)) : ℝ :=
  ((wS E Q D a s).getD i 0 : ℝ) / ((wS E Q D a s).sum : ℝ)
noncomputable def Xv (τ k : ℕ) (i : Fin (E.length + 2)) : ℝ :=
  if (i : ℕ) < (opts E k).length ∧ covB L τ (oe E k i) = true then 1 else 0
noncomputable def Sv (τ : ℕ) (j : Fin L.2.length) (f : Fin L.2.length → Fin (E.length + 2)) : ℝ :=
  ∑ k ∈ univ.erase j, Xv L E τ k (f k)
noncomputable def Mu (τ : ℕ) (j : Fin L.2.length) : ℝ :=
  ∑ k ∈ univ.erase j, Ec (PP E Q D a) k (Xv L E τ k)
noncomputable def lbT (j : Fin L.2.length) (i : Fin (E.length + 2))
    (f : Fin L.2.length → Fin (E.length + 2)) : ℝ :=
  (if f j = i then 1 else 0) *
    (if (i : ℕ) < (opts E j).length then
      1 - (Sv L E (oe E j i).2 j f - Mu L E Q D a (oe E j i).2 j) ^ 2 /
        ((L.1 : ℝ) - Mu L E Q D a (oe E j i).2 j) ^ 2 else 0)
def picksOf (f : Fin L.2.length → Fin (E.length + 2)) : List ℕ := List.ofFn fun t => (f t : ℕ)
theorem picksOf_getD (f : Fin L.2.length → Fin (E.length + 2)) (k : Fin L.2.length) :
    (picksOf L E f).getD k 0 = f k := by
  simp [picksOf, List.getD_eq_getElem?_getD]
theorem oe_mem (j i : ℕ) (hi : i < (opts E j).length) :
    oe E j i ∈ E ∧ (oe E j i).1 = j ∧ (opts E j)[i]? = some (oe E j i) := by
  have h1 : (opts E j)[i]? = some (oe E j i) := by
    simp [oe, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hmem : oe E j i ∈ opts E j := List.mem_of_getElem? h1
  refine ⟨(List.mem_filter.mp hmem).1, ?_, h1⟩
  simpa [opts] using (List.mem_filter.mp hmem).2
end
def blkF (E : List (ℕ × ℕ)) (picks : List ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  match (opts E j)[picks.getD j 0]? with
  | none => []
  | some e => [e]
theorem chosen_eq (L : LInst) (E : List (ℕ × ℕ)) (picks : List ℕ) :
    chosenLM L E picks = (List.range L.2.length).flatMap (blkF E picks) := rfl
theorem list_sum_range (n : ℕ) (g : ℕ → ℝ) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem count_le (L : LInst) (E : List (ℕ × ℕ)) (f : Fin L.2.length → Fin (E.length + 2))
    (j : Fin L.2.length) (τ : ℕ) :
    (((chosenLM L E (picksOf L E f)).filter
      (fun x => decide (x ≠ oe E j (f j)) && covB L τ x)).length : ℝ) ≤ Sv L E τ j f := by
  set e := oe E j (f j)
  rw [chosen_eq, List.filter_flatMap, List.length_flatMap, Nat.cast_list_sum, List.map_map,
    list_sum_range, Finset.sum_range]
  have hterm : ∀ k : Fin L.2.length,
      (((blkF E (picksOf L E f) k).filter (fun x => decide (x ≠ e) && covB L τ x)).length : ℝ)
        ≤ if k ≠ j then Xv L E τ k (f k) else 0 := by
    intro k
    unfold blkF
    rw [picksOf_getD]
    by_cases hs : ((f k : ℕ)) < (opts E k).length
    · obtain ⟨-, -, h2⟩ := oe_mem E k (f k) hs
      rw [h2]
      by_cases hkj : k = j
      · subst hkj
        simp [e]
      · rw [if_pos hkj]
        unfold Xv
        by_cases hc : covB L τ (oe E k (f k)) = true
        · rw [if_pos ⟨hs, hc⟩]
          simp only [List.filter_cons, List.filter_nil]
          split_ifs <;> simp
        · rw [if_neg (fun h => hc h.2)]
          simp [hc]
    · rw [List.getElem?_eq_none (not_lt.mp hs)]
      simp only [List.filter_nil, List.length_nil, Nat.cast_zero]
      split_ifs
      · unfold Xv; split_ifs <;> norm_num
      · exact le_refl _
  refine le_trans (Finset.sum_le_sum (g := fun k => if k ≠ j then Xv L E τ k (f k) else 0)
    fun k _ => ?_) (le_of_eq ?_)
  · simpa only [Function.comp] using hterm k
  · unfold Sv
    rw [← Finset.sum_filter, Finset.filter_ne']
section facts
variable {L : LInst} {E : List (ℕ × ℕ)} {Q D : ℕ} {a : ℕ × ℕ → ℕ}
theorem job_sum_le (hQ : 0 < Q) (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (j : ℕ) :
    ((opts E j).map a).sum ≤ Q := by
  have h := hx.2.1 j
  change ((opts E j).map (fun e => (a e : ℚ) / Q)).sum ≤ 1 at h
  rw [sum_div_cast, div_le_one (by exact_mod_cast hQ)] at h
  exact_mod_cast h
theorem wS_sum' (hQ : 0 < Q) (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (s : ℕ) :
    ((wS E Q D a s).sum : ℝ) = D * Q := by
  rw [wS_sum E Q D a s (job_sum_le hQ hx s)]; push_cast; ring
theorem PP_nonneg (s : ℕ) (i : Fin (E.length + 2)) : 0 ≤ PP E Q D a s i := by
  unfold PP; positivity
theorem PP_sum (hQ : 0 < Q) (hD : 2 ≤ D) (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (s : ℕ) :
    ∑ i, PP E Q D a s i = 1 := by
  unfold PP
  rw [← Finset.sum_div, sum_fin_getD_nat _ _ (by rw [wS_len]; have := opts_len_le E s; omega)]
  rw [wS_sum' (D := D) hQ hx s]
  have : (0 : ℝ) < D * Q := by
    have : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    positivity
  exact div_self this.ne'
theorem PP_opt (hQ : 0 < Q) (hD : 2 ≤ D) (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (s : ℕ)
    (i : Fin (E.length + 2)) (hi : (i : ℕ) < (opts E s).length) :
    PP E Q D a s i = (1 - 1 / (D : ℝ)) * ((a (oe E s i) : ℝ) / Q) := by
  unfold PP
  rw [wS_get E Q D a s i hi, wS_sum' (D := D) hQ hx s]
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  push_cast [show 1 ≤ D by omega]
  field_simp
theorem Ec_Xv (hQ : 0 < Q) (hD : 2 ≤ D) (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (τ k : ℕ) :
    Ec (PP E Q D a) k (Xv L E τ k) = ((opts E k).map (fun e => if covB L τ e = true then
      (1 - 1 / (D : ℝ)) * ((a e : ℝ) / Q) else 0)).sum := by
  unfold Ec
  rw [← sum_fin_getD (opts E k) (0, 0) (E.length + 2) (by have := opts_len_le E k; omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Xv
  by_cases hi : (i : ℕ) < (opts E k).length
  · rw [if_pos hi]
    by_cases hc : covB L τ (oe E k i) = true
    · have hc' : covB L τ ((opts E k).getD i (0, 0)) = true := hc
      rw [if_pos ⟨hi, hc⟩, PP_opt hQ hD hx k i hi, if_pos hc', mul_one]; rfl
    · have hc' : ¬ covB L τ ((opts E k).getD i (0, 0)) = true := hc
      rw [if_neg (fun h => hc h.2), if_neg hc', mul_zero]
  · rw [if_neg hi, if_neg (fun h => hi h.1), mul_zero]
theorem Ec_Xv_nonneg (τ k : ℕ) : 0 ≤ Ec (PP E Q D a) k (Xv L E τ k) := by
  unfold Ec
  refine Finset.sum_nonneg fun i _ => mul_nonneg (PP_nonneg _ _) ?_
  unfold Xv; split_ifs <;> norm_num
theorem Mu_nonneg (τ : ℕ) (j : Fin L.2.length) : 0 ≤ Mu L E Q D a τ j :=
  Finset.sum_nonneg fun k _ => Ec_Xv_nonneg τ k
theorem Mu_le (hE : CandOK L E) (hQ : 0 < Q) (hD : 2 ≤ D)
    (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (e : ℕ × ℕ) (he : e ∈ E) (j : Fin L.2.length) :
    Mu L E Q D a e.2 j ≤ (1 - 1 / (D : ℝ)) * L.1 := by
  have h1 : Mu L E Q D a e.2 j ≤ ∑ k : Fin L.2.length, Ec (PP E Q D a) k (Xv L E e.2 k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => Ec_Xv_nonneg _ _
  have h2 : ∑ k : Fin L.2.length, Ec (PP E Q D a) k (Xv L E e.2 k) =
      (1 - 1 / (D : ℝ)) * (((E.filter (covB L e.2)).map a).sum : ℝ) / Q := by
    simp_rw [Ec_Xv hQ hD hx]
    rw [sum_partition E L.2.length (fun e he => (hE.2 e he).1), sum_map_ite_filter,
      List.sum_map_mul_left, sum_div_cast]
    ring
  have h3 := hx.2.2 e he
  change ((E.filter (covB L e.2)).map (fun e => (a e : ℚ) / Q)).sum ≤ L.1 at h3
  rw [sum_div_cast, div_le_iff₀ (by exact_mod_cast hQ)] at h3
  have hN : ((E.filter (covB L e.2)).map a).sum ≤ L.1 * Q := by exact_mod_cast h3
  have h3' : (((E.filter (covB L e.2)).map a).sum : ℝ) / Q ≤ L.1 := by
    rw [div_le_iff₀ (by exact_mod_cast hQ)]; exact_mod_cast hN
  have hD1 : (0 : ℝ) ≤ 1 - 1 / (D : ℝ) := by
    have : (1 : ℝ) / D ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < D by omega))]; exact_mod_cast (show 1 ≤ D by omega)
    linarith
  rw [h2, mul_div_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h3' hD1)
theorem ratio_le (hD : 2 ≤ D) (m μ : ℝ) (hm : (D : ℝ) ^ 3 ≤ m) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ (1 - 1 / (D : ℝ)) * m) : μ / (m - μ) ^ 2 ≤ 1 / D := by
  have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have h8 : (8 : ℝ) ≤ (D : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hD0 3; norm_num at this; linarith
  have hm0 : 0 < m := by linarith
  have hgap : m / D ≤ m - μ := by
    have : (1 - 1 / (D : ℝ)) * m = m - m / D := by ring
    linarith
  have hmD : 0 < m / D := by positivity
  have hsq : (m / D) ^ 2 ≤ (m - μ) ^ 2 := pow_le_pow_left₀ hmD.le hgap 2
  have hkey : μ * D ≤ (m / D) ^ 2 := by
    have h1 : μ ≤ m := by nlinarith [show (0:ℝ) ≤ 1 / D * m by positivity]
    have h2 : (m / D) ^ 2 = m * m / D ^ 2 := by ring
    rw [h2, le_div_iff₀ (by positivity)]
    have h3 : μ * D * D ^ 2 = μ * D ^ 3 := by ring
    rw [h3]
    nlinarith [mul_le_mul h1 hm (by positivity) hm0.le]
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith
end facts
section main
variable {L : LInst} {E : List (ℕ × ℕ)} {Q D : ℕ} {a : ℕ × ℕ → ℕ}
theorem sum_lbT (j : Fin L.2.length) (f : Fin L.2.length → Fin (E.length + 2)) :
    ∑ i, lbT L E Q D a j i f =
      (if ((f j : ℕ)) < (opts E j).length then
        1 - (Sv L E (oe E j (f j)).2 j f - Mu L E Q D a (oe E j (f j)).2 j) ^ 2 /
          ((L.1 : ℝ) - Mu L E Q D a (oe E j (f j)).2 j) ^ 2 else 0) := by
  unfold lbT
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp
theorem lb_le (hE : CandOK L E) (hQ : 0 < Q) (hD : 2 ≤ D)
    (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (hm : D ^ 3 ≤ L.1)
    (f : Fin L.2.length → Fin (E.length + 2)) :
    ∑ j, ∑ i, lbT L E Q D a j i f ≤
      ((greedyAssign L (chosenLM L E (picksOf L E f))).length : ℝ) := by
  simp_rw [sum_lbT]
  set c := chosenLM L E (picksOf L E f)
  set out := greedyAssign L c
  set cond : Fin L.2.length → Prop := fun j => ((f j : ℕ)) < (opts E j).length ∧
    Sv L E (oe E j (f j)).2 j f < L.1
  have hm1 : (1 : ℝ) ≤ L.1 := by
    have : 1 ≤ L.1 := le_trans (Nat.one_le_pow _ _ (by omega)) hm
    exact_mod_cast this
  have hterm : ∀ j, (if ((f j : ℕ)) < (opts E j).length then
        1 - (Sv L E (oe E j (f j)).2 j f - Mu L E Q D a (oe E j (f j)).2 j) ^ 2 /
          ((L.1 : ℝ) - Mu L E Q D a (oe E j (f j)).2 j) ^ 2 else 0) ≤ if cond j then 1 else 0 := by
    intro j
    by_cases hs : ((f j : ℕ)) < (opts E j).length
    · rw [if_pos hs]
      have hμ := Mu_le (a := a) hE hQ hD hx _ (oe_mem E j (f j) hs).1 j
      have hD1 : (1 - 1 / (D : ℝ)) * L.1 < L.1 := by
        have : (0 : ℝ) < 1 / D := by
          have : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
          positivity
        nlinarith
      have hlt : Mu L E Q D a (oe E j (f j)).2 j < L.1 := lt_of_le_of_lt hμ hD1
      by_cases hS : Sv L E (oe E j (f j)).2 j f < L.1
      · rw [if_pos ⟨hs, hS⟩]
        have : 0 ≤ (Sv L E (oe E j (f j)).2 j f - Mu L E Q D a (oe E j (f j)).2 j) ^ 2 /
          ((L.1 : ℝ) - Mu L E Q D a (oe E j (f j)).2 j) ^ 2 := by positivity
        linarith
      · rw [if_neg (fun h => hS h.2)]
        push Not at hS
        have hpos : 0 < (L.1 : ℝ) - Mu L E Q D a (oe E j (f j)).2 j := by linarith
        have : 1 ≤ (Sv L E (oe E j (f j)).2 j f - Mu L E Q D a (oe E j (f j)).2 j) ^ 2 /
          ((L.1 : ℝ) - Mu L E Q D a (oe E j (f j)).2 j) ^ 2 := by
          rw [one_le_div (by positivity)]
          exact pow_le_pow_left₀ hpos.le (by linarith) 2
        linarith
    · rw [if_neg hs, if_neg (fun h => hs h.1)]
  refine le_trans (Finset.sum_le_sum fun j _ => hterm j) ?_
  rw [Finset.sum_boole]
  have hcnd : c.Nodup := List.Nodup.of_map _ (chosen_fst_nodup L E _)
  obtain ⟨-, -, -, -, hassign⟩ := greedy_props L c hcnd
  have hin : ∀ j, cond j → (j : ℕ) ∈ (out.map (·.1)).toFinset := by
    intro j hj
    obtain ⟨hs, hS⟩ := hj
    obtain ⟨heE, he1, he2⟩ := oe_mem E j (f j) hs
    set e := oe E j (f j)
    have hec : e ∈ c := by
      rw [show c = (List.range L.2.length).flatMap (blkF E (picksOf L E f)) from chosen_eq _ _ _]
      refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr j.2, ?_⟩
      unfold blkF; rw [picksOf_getD, he2]; simp
    have hcnt := count_le L E f j e.2
    have hlt1 : (c.filter (fun x => decide (x ≠ e) && covB L e.2 x)).length < L.1 := by
      have : ((c.filter (fun x => decide (x ≠ e) && covB L e.2 x)).length : ℝ) < L.1 :=
        lt_of_le_of_lt hcnt hS
      exact_mod_cast this
    have hlt2 : (c.filter (fun x => decide (x ≠ e) && covB L e.2 x)).length < c.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨e, hec, by simp⟩
    obtain ⟨t, ht, hkey⟩ := hassign e hec (lt_min hlt1 hlt2)
    simp only [List.mem_toFinset, List.mem_map]
    refine ⟨t, ht, ?_⟩
    have : t.1 = e.1 := congrArg Prod.fst hkey
    rw [this, he1]
  have hcard : (Finset.univ.filter cond).card ≤ (out.map (·.1)).toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun j : Fin L.2.length => (j : ℕ))
    · intro j hj
      exact hin j (Finset.mem_filter.mp hj).2
    · intro j _ k _ h; exact Fin.ext h
  have := (List.toFinset_card_le (out.map (·.1))).trans (le_of_eq (List.length_map _))
  exact_mod_cast hcard.trans this
theorem Ep_lbT (hE : CandOK L E) (hQ : 0 < Q) (hD : 2 ≤ D)
    (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (hm : D ^ 3 ≤ L.1)
    (j : Fin L.2.length) (i : Fin (E.length + 2)) :
    (if (i : ℕ) < (opts E j).length then PP E Q D a j i * (1 - 1 / (D : ℝ)) else 0) ≤
      Ep (PP E Q D a) (lbT L E Q D a j i) := by
  have hP := PP_sum (a := a) hQ hD hx
  have hP0 : ∀ t i, 0 ≤ PP E Q D a t i := fun t i => PP_nonneg t i
  by_cases hs : (i : ℕ) < (opts E j).length
  · rw [if_pos hs]
    set τ := (oe E j i).2
    set μ := Mu L E Q D a τ j
    set g : Fin (E.length + 2) → ℝ := fun i' => if i' = i then 1 else 0
    have hform : lbT L E Q D a j i = fun f => g (f j) - (1 / ((L.1 : ℝ) - μ) ^ 2) *
        (g (f j) * (∑ k ∈ univ.erase j, Xv L E τ k (f k) -
          ∑ k ∈ univ.erase j, Ec (PP E Q D a) k (Xv L E τ k)) ^ 2) := by
      funext f
      unfold lbT
      rw [if_pos hs]
      simp only [g, Sv, Mu, τ, μ]
      split_ifs <;> ring
    rw [hform, Ep_sub, Ep_smul, Ep_coord _ hP]
    have hvar := Ep_var (PP E Q D a) hP hP0 j g (fun i' => by simp only [g]; split_ifs <;> norm_num)
      (fun k => Xv L E τ k) (fun k i' => by unfold Xv; split_ifs <;> norm_num)
      (fun k i' => by unfold Xv; split_ifs <;> norm_num) (univ.erase j) (Finset.notMem_erase j univ)
    have hEc : Ec (PP E Q D a) j g = PP E Q D a j i := by
      unfold Ec; simp only [g, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq']; simp
    rw [hEc] at hvar ⊢
    have hμ := Mu_le (a := a) hE hQ hD hx _ (oe_mem E j i hs).1 j
    have hμ0 := Mu_nonneg (L := L) (E := E) (Q := Q) (D := D) (a := a) τ j
    have hm' : (D : ℝ) ^ 3 ≤ L.1 := by exact_mod_cast hm
    have hr := ratio_le hD (L.1 : ℝ) μ hm' hμ0 hμ
    have hpos : 0 < (L.1 : ℝ) - μ := by
      have : (0 : ℝ) < 1 / D := by
        have : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
        positivity
      have h8 : (1 : ℝ) ≤ L.1 := by
        have : 1 ≤ L.1 := le_trans (Nat.one_le_pow _ _ (by omega)) hm
        exact_mod_cast this
      nlinarith
    have hp0 := hP0 j i
    have : 1 / ((L.1 : ℝ) - μ) ^ 2 * Ep (PP E Q D a) (fun f => g (f j) *
        (∑ k ∈ univ.erase j, Xv L E τ k (f k) -
          ∑ k ∈ univ.erase j, Ec (PP E Q D a) k (Xv L E τ k)) ^ 2) ≤
        PP E Q D a j i * (μ / ((L.1 : ℝ) - μ) ^ 2) := by
      rw [div_eq_mul_one_div μ, ← mul_assoc, mul_comm (PP E Q D a j i) μ]
      calc 1 / ((L.1 : ℝ) - μ) ^ 2 * Ep (PP E Q D a) _ ≤ 1 / ((L.1 : ℝ) - μ) ^ 2 * (PP E Q D a j i * μ) :=
            mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = μ * PP E Q D a j i * (1 / ((L.1 : ℝ) - μ) ^ 2) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hr hp0]
  · rw [if_neg hs]
    have : lbT L E Q D a j i = fun _ => 0 := by
      funext f; unfold lbT; rw [if_neg hs, mul_zero]
    rw [this]; simp [Ep]
theorem lm_round' (L : LInst) (E : List (ℕ × ℕ)) (hE : CandOK L E) (Q D : ℕ) (a : ℕ × ℕ → ℕ)
    (hQ : 0 < Q) (hD : 2 ≤ D) (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (hm : D ^ 3 ≤ L.1) :
    (1 - 1 / (D : ℝ)) ^ 2 * (E.map fun e => (a e : ℝ) / Q).sum ≤
      idealSeq (wtLM E Q D a) (fun picks => ((greedyAssign L (chosenLM L E picks)).length : ℝ))
        L.2.length [] := by
  have hP0 : ∀ t i, 0 ≤ PP E Q D a t i := fun t i => PP_nonneg t i
  have hseq := idealSeq_eq (wtLM E Q D a) (wS E Q D a) (wtLM_eq E Q D a) (E.length + 2)
    (fun s => by rw [wS_len]; have := opts_len_le E s; omega)
    (fun picks => ((greedyAssign L (chosenLM L E picks)).length : ℝ)) L.2.length []
  have hEp : idealSeq (wtLM E Q D a) (fun picks => ((greedyAssign L (chosenLM L E picks)).length : ℝ))
      L.2.length [] = Ep (PP E Q D a)
        (fun f => ((greedyAssign L (chosenLM L E (picksOf L E f))).length : ℝ)) := by
    rw [hseq]; simp [Ep, PP, picksOf]
  rw [hEp]
  calc (1 - 1 / (D : ℝ)) ^ 2 * (E.map fun e => (a e : ℝ) / Q).sum
      = ∑ j : Fin L.2.length, ∑ i : Fin (E.length + 2),
          (if (i : ℕ) < (opts E j).length then PP E Q D a j i * (1 - 1 / (D : ℝ)) else 0) := by
        have : ∀ j : Fin L.2.length, ∑ i : Fin (E.length + 2),
            (if (i : ℕ) < (opts E j).length then PP E Q D a j i * (1 - 1 / (D : ℝ)) else 0) =
            ((opts E j).map fun e => (1 - 1 / (D : ℝ)) ^ 2 * ((a e : ℝ) / Q)).sum := by
          intro j
          rw [← sum_fin_getD (opts E j) (0, 0) (E.length + 2) (by have := opts_len_le E j; omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h
          · rw [PP_opt hQ hD hx j i h]; simp only [oe]; ring
          · rfl
        simp_rw [this]
        rw [sum_partition E L.2.length (fun e he => (hE.2 e he).1), List.sum_map_mul_left]
    _ ≤ ∑ j : Fin L.2.length, ∑ i : Fin (E.length + 2), Ep (PP E Q D a) (lbT L E Q D a j i) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Ep_lbT hE hQ hD hx hm j i
    _ = Ep (PP E Q D a) (fun f => ∑ j, ∑ i, lbT L E Q D a j i f) := by
        rw [Ep_sum]; simp_rw [Ep_sum]
    _ ≤ _ := Ep_mono _ hP0 _ _ (fun f => lb_le hE hQ hD hx hm f)
end main
end CoordBoundaries.Throughput.LM2
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM
open Alg Smp
theorem greedy_feas (L : LInst) (E : List (ℕ × ℕ)) (hE : CandOK L E) (picks : List ℕ) :
    feasB L (greedyAssign L (chosenLM L E picks)) = true := by
  first
  | exact @CoordBoundaries.Throughput.LM2.greedy_feas'
  | exact CoordBoundaries.Throughput.LM2.greedy_feas'
  | (apply CoordBoundaries.Throughput.LM2.greedy_feas' <;> assumption)
end CoordBoundaries.Throughput.LM
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM
open Alg Smp
theorem lm_round (L : LInst) (E : List (ℕ × ℕ)) (hE : CandOK L E) (Q D : ℕ) (a : ℕ × ℕ → ℕ)
    (hQ : 0 < Q) (hD : 2 ≤ D) (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (hm : D ^ 3 ≤ L.1) :
    (1 - 1 / (D : ℝ)) ^ 2 * (E.map fun e => (a e : ℝ) / Q).sum ≤
      idealSeq (wtLM E Q D a) (fun picks => ((greedyAssign L (chosenLM L E picks)).length : ℝ))
        L.2.length [] := by
  first
  | exact @CoordBoundaries.Throughput.LM2.lm_round'
  | exact CoordBoundaries.Throughput.LM2.lm_round'
  | (apply CoordBoundaries.Throughput.LM2.lm_round' <;> assumption)
end CoordBoundaries.Throughput.LM
end


