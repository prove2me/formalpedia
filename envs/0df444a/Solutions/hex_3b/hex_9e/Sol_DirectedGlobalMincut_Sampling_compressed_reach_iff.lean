-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.compressed_reach_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:04:27.333051+00:00
-- url     : https://prove2.me/submissions/f22dd3da-8fb4-4243-a92e-8415233e465a

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression

open scoped ENNReal NNReal

namespace L43
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem bal_eq {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (hfst : H.graph.tail = Prod.fst) (hsnd : H.graph.head = Prod.snd)
    (g : V × V → ℝ) (hg : ∀ a, a ∉ H.graph.arcs → g a = 0) (v : V) :
    balance H g v = (∑ u, g (u, v)) - ∑ w, g (v, w) := by
  unfold balance
  rw [hfst, hsnd]
  congr 1
  · rw [Finset.sum_subset (s₂ := Finset.univ.filter (fun e : V × V => e.2 = v))]
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_ite_eq' Finset.univ v (fun w => g (u, w))]
      simp
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)
  · rw [Finset.sum_subset (s₂ := Finset.univ.filter (fun e : V × V => e.1 = v))]
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro w _
        simp [hb]
      · simp
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)

section Elim
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def elimOne (h : V → V → ℝ) (v : V) : V → V → ℝ := fun u w =>
  if u = v ∨ w = v then 0 else h u w + h u v * h v w / (∑ x, h v x)

theorem elimOne_out (h : V → V → ℝ) (v : V) (h0 : ∀ u w, 0 ≤ h u w) (hvv : h v v = 0)
    (hc : ∑ u, h u v = ∑ w, h v w) (x : V) (hx : x ≠ v) :
    ∑ w, elimOne h v x w = ∑ w, h x w := by
  unfold elimOne
  have hsplit : ∀ F : V → ℝ, ∑ w, F w = F v + ∑ w ∈ Finset.univ.erase v, F w := by
    intro F; rw [Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  rw [hsplit (fun w => if x = v ∨ w = v then 0 else _), hsplit (fun w => h x w)]
  simp only [hx, or_true, if_true, false_or, zero_add]
  have : ∀ w ∈ Finset.univ.erase v, (if w = v then (0:ℝ) else h x w + h x v * h v w / ∑ y, h v y)
      = h x w + h x v * h v w / ∑ y, h v y := by
    intro w hw; rw [if_neg (Finset.ne_of_mem_erase hw)]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  have hτ : ∑ w ∈ Finset.univ.erase v, h v w = ∑ y, h v y := by
    rw [hsplit (fun w => h v w), hvv, zero_add]
  rw [← Finset.sum_div, ← Finset.mul_sum, hτ]
  by_cases hz : ∑ y, h v y = 0
  · have : h x v = 0 := by
      have hle : h x v ≤ ∑ u, h u v :=
        Finset.single_le_sum (f := fun u => h u v) (fun u _ => h0 u v) (Finset.mem_univ x)
      rw [hc, hz] at hle; linarith [h0 x v]
    rw [this]; simp
  · rw [mul_div_assoc, div_self hz, mul_one, add_comm]

theorem elimOne_in (h : V → V → ℝ) (v : V) (h0 : ∀ u w, 0 ≤ h u w) (hvv : h v v = 0)
    (hc : ∑ u, h u v = ∑ w, h v w) (x : V) (hx : x ≠ v) :
    ∑ u, elimOne h v u x = ∑ u, h u x := by
  unfold elimOne
  have hsplit : ∀ F : V → ℝ, ∑ w, F w = F v + ∑ w ∈ Finset.univ.erase v, F w := by
    intro F; rw [Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  rw [hsplit (fun u => if u = v ∨ x = v then 0 else _), hsplit (fun u => h u x)]
  simp only [hx, if_true, or_false, zero_add]
  have : ∀ u ∈ Finset.univ.erase v, (if u = v then (0:ℝ) else h u x + h u v * h v x / ∑ y, h v y)
      = h u x + h u v * (h v x / ∑ y, h v y) := by
    intro u hu; rw [if_neg (Finset.ne_of_mem_erase hu), mul_div_assoc]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hτ : ∑ u ∈ Finset.univ.erase v, h u v = ∑ y, h v y := by
    rw [← hc, hsplit (fun u => h u v), hvv, zero_add]
  rw [hτ]
  by_cases hz : ∑ y, h v y = 0
  · have : h v x = 0 := by
      have hle : h v x ≤ ∑ w, h v w :=
        Finset.single_le_sum (f := fun w => h v w) (fun w _ => h0 v w) (Finset.mem_univ x)
      rw [hz] at hle; linarith [h0 v x]
    rw [this]; simp
  · rw [mul_div_cancel₀ _ hz, add_comm]

theorem elim (R : V → V → Prop) (hacyc : ∀ v, ¬ Relation.TransGen R v v)
    (g : V → V → ℝ) (h0 : ∀ u w, 0 ≤ g u w) (hsupp : ∀ u w, g u w ≠ 0 → R u w)
    (I : Finset V) (hc : ∀ v ∈ I, ∑ u, g u v = ∑ w, g v w) :
    ∃ g' : V → V → ℝ, (∀ u w, 0 ≤ g' u w) ∧
      (∀ u w, g' u w ≠ 0 → u ∉ I ∧ w ∉ I ∧ Relation.TransGen R u w) ∧
      (∀ x, x ∉ I → ∑ u, g' u x = ∑ u, g u x) ∧
      (∀ x, x ∉ I → ∑ w, g' x w = ∑ w, g x w) ∧
      (∀ u w, u ∉ I → (∀ x ∈ I, ¬ R u x) → g' u w = g u w) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨g, h0, fun u w h => ⟨by simp, by simp, Relation.TransGen.single (hsupp u w h)⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | insert v J hvJ ih =>
    obtain ⟨h, hh0, hsup, hin, hout, hkeep⟩ :=
      ih (fun x hx => hc x (Finset.mem_insert_of_mem hx))
    have hvv : h v v = 0 := by
      by_contra hne; exact hacyc v (hsup v v hne).2.2
    have hcv : ∑ u, h u v = ∑ w, h v w := by
      rw [hin v hvJ, hout v hvJ]; exact hc v (Finset.mem_insert_self v J)
    have hτ0 : 0 ≤ ∑ x, h v x := Finset.sum_nonneg (fun x _ => hh0 v x)
    refine ⟨elimOne h v, ?_, ?_, ?_, ?_, ?_⟩
    · intro u w; unfold elimOne
      split_ifs
      · exact le_refl _
      · exact add_nonneg (hh0 u w) (div_nonneg (mul_nonneg (hh0 u v) (hh0 v w)) hτ0)
    · intro u w hne
      unfold elimOne at hne
      split_ifs at hne with huv
      · exact absurd rfl hne
      · push Not at huv
        by_cases h1 : h u w = 0
        · rw [h1, zero_add] at hne
          have ha : h u v ≠ 0 := by intro h2; rw [h2] at hne; simp at hne
          have hb : h v w ≠ 0 := by intro h2; rw [h2] at hne; simp at hne
          obtain ⟨hu1, -, hr1⟩ := hsup u v ha
          obtain ⟨-, hw1, hr2⟩ := hsup v w hb
          refine ⟨?_, ?_, hr1.trans hr2⟩
          · simp [huv.1, hu1]
          · simp [huv.2, hw1]
        · obtain ⟨hu1, hw1, hr⟩ := hsup u w h1
          exact ⟨by simp [huv.1, hu1], by simp [huv.2, hw1], hr⟩
    · intro x hx
      simp only [Finset.mem_insert, not_or] at hx
      rw [elimOne_in h v hh0 hvv hcv x hx.1, hin x hx.2]
    · intro x hx
      simp only [Finset.mem_insert, not_or] at hx
      rw [elimOne_out h v hh0 hvv hcv x hx.1, hout x hx.2]
    · intro u w hu hR
      simp only [Finset.mem_insert, not_or] at hu
      have hR' : ∀ x ∈ J, ¬ R u x := fun x hx => hR x (Finset.mem_insert_of_mem hx)
      have huv0 : h u v = 0 := by
        rw [hkeep u v hu.2 hR']
        by_contra hne; exact hR v (Finset.mem_insert_self v J) (hsupp u v hne)
      unfold elimOne
      by_cases hwv : w = v
      · subst hwv; rw [if_pos (Or.inr rfl), ← hkeep u w hu.2 hR', huv0]
      · rw [if_neg (by tauto), huv0, zero_mul, zero_div, add_zero, hkeep u w hu.2 hR']

end Elim

section Path
variable {V : Type} [Fintype V] [DecidableEq V]

def pathFlow : List V → V → V → ℝ
  | a :: b :: rest => fun u w => (if u = a ∧ w = b then 1 else 0) + pathFlow (b :: rest) u w
  | _ => fun _ _ => 0

theorem pathFlow_nonneg : ∀ (l : List V) (u w : V), 0 ≤ pathFlow l u w
  | [], _, _ => by simp [pathFlow]
  | [_], _, _ => by simp [pathFlow]
  | a :: b :: rest, u, w => by
    simp only [pathFlow]
    have := pathFlow_nonneg (b :: rest) u w
    split_ifs <;> linarith

theorem pathFlow_supp (R : V → V → Prop) : ∀ (l : List V), l.IsChain R → ∀ u w,
    pathFlow l u w ≠ 0 → R u w ∧ u ∈ l
  | [], _, _, _, h => by simp [pathFlow] at h
  | [_], _, _, _, h => by simp [pathFlow] at h
  | a :: b :: rest, hc, u, w, h => by
    simp only [pathFlow] at h
    rw [List.isChain_cons_cons] at hc
    by_cases hab : u = a ∧ w = b
    · obtain ⟨rfl, rfl⟩ := hab; exact ⟨hc.1, by simp⟩
    · rw [if_neg hab, zero_add] at h
      obtain ⟨h1, h2⟩ := pathFlow_supp R (b :: rest) hc.2 u w h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem pathFlow_bal : ∀ (l : List V) (a : V) (v : V),
    (∑ u, pathFlow (a :: l) u v) - ∑ w, pathFlow (a :: l) v w =
      (if v = (a :: l).getLast (by simp) then 1 else 0) - (if v = a then 1 else 0)
  | [], a, v => by simp only [pathFlow, List.getLast_singleton, Finset.sum_const_zero]; by_cases hv : v = a <;> simp [hv]
  | b :: rest, a, v => by
    have ih := pathFlow_bal rest b v
    simp only [pathFlow]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : ∑ u : V, (if u = a ∧ v = b then (1:ℝ) else 0) = if v = b then 1 else 0 := by
      by_cases hv : v = b
      · simp [hv]
      · simp [hv]
    have e2 : ∑ w : V, (if v = a ∧ w = b then (1:ℝ) else 0) = if v = a then 1 else 0 := by
      by_cases hv : v = a
      · simp [hv]
      · simp [hv]
    rw [e1, e2]
    have hl : (a :: b :: rest).getLast (by simp) = (b :: rest).getLast (by simp) :=
      List.getLast_cons (by simp)
    rw [hl]
    linarith

end Path

end L43

namespace L43
open DirectedGlobalMincut.Sampling BasicPackArb.Main MenuPricing

theorem seg_eq (a b h : ℕ) : segTree a b h =
    if 2 ≤ b - a then (a, b, h) :: (segTree a ((a + b) / 2) (h + 1) ++ segTree ((a + b) / 2) b (h + 1))
    else [(a, b, h)] := by
  rw [segTree]

theorem seg_root (a b h : ℕ) : (a, b, h) ∈ segTree a b h := by
  rw [seg_eq]; split_ifs <;> simp

theorem seg_bounds : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    a ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ b ∧ h0 ≤ x.2.2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx
    rw [seg_eq] at hx
    split_ifs at hx with h2
    · simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · simp; omega
      · have := ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx
        omega
      · have := ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx
        omega
    · simp only [List.mem_singleton] at hx
      subst hx; simp; omega

theorem seg_sameint : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    ∀ y ∈ segTree a b h0, x.1 = y.1 → x.2.1 = y.2.1 → x = y := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx y hy h1 h2
    rw [seg_eq] at hx hy
    split_ifs at hx hy with hc
    · simp only [List.mem_cons, List.mem_append] at hx hy
      have bL := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega)
      have bR := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega)
      rcases hx with rfl | hx | hx <;> rcases hy with rfl | hy | hy
      · rfl
      · have := bL y hy; simp at h1 h2; omega
      · have := bR y hy; simp at h1 h2; omega
      · have := bL x hx; simp at h1 h2; omega
      · exact ih _ (by omega) a _ _ rfl (by omega) x hx y hy h1 h2
      · have := bL x hx; have := bR y hy; omega
      · have := bR x hx; simp at h1 h2; omega
      · have := bR x hx; have := bL y hy; omega
      · exact ih _ (by omega) _ b _ rfl (by omega) x hx y hy h1 h2
    · simp only [List.mem_singleton] at hx hy
      rw [hx, hy]

theorem seg_leaf : ∀ (d a b h0 : ℕ), b - a = d → ∀ i, a ≤ i → i < b →
    ∃ h, (i, i + 1, h) ∈ segTree a b h0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd i hai hib
    rw [seg_eq]
    split_ifs with hc
    · by_cases hi : i < (a + b) / 2
      · obtain ⟨h, hh⟩ := ih _ (by omega) a ((a + b) / 2) (h0 + 1) rfl i hai hi
        exact ⟨h, by simp [hh]⟩
      · obtain ⟨h, hh⟩ := ih _ (by omega) ((a + b) / 2) b (h0 + 1) rfl i (by omega) hib
        exact ⟨h, by simp [hh]⟩
    · exact ⟨h0, by simp; omega⟩

theorem seg_chain : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    ∀ y ∈ segTree a b h0, x.1 ≤ y.1 → y.2.1 ≤ x.2.1 →
    ∃ l : List (ℕ × ℕ × ℕ), (x :: l).IsChain intervalChild ∧
      (x :: l).getLast (by simp) = y ∧ ∀ z ∈ x :: l, z ∈ segTree a b h0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx y hy h1 h2
    have hx' := hx; have hy' := hy
    rw [seg_eq] at hx hy
    split_ifs at hx hy with hc
    · have bL := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega)
      have bR := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega)
      have memL : ∀ z ∈ segTree a ((a + b) / 2) (h0 + 1), z ∈ segTree a b h0 := by
        intro z hz; rw [seg_eq, if_pos hc]; simp [hz]
      have memR : ∀ z ∈ segTree ((a + b) / 2) b (h0 + 1), z ∈ segTree a b h0 := by
        intro z hz; rw [seg_eq, if_pos hc]; simp [hz]
      simp only [List.mem_cons, List.mem_append] at hx hy
      rcases hx with rfl | hx | hx
      · rcases hy with rfl | hy | hy
        · exact ⟨[], by simp, rfl, by simp [hx']⟩
        · obtain ⟨l, hl1, hl2, hl3⟩ := ih _ (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega)
            _ (seg_root _ _ _) y hy (bL y hy).1 (bL y hy).2.2.1
          refine ⟨(a, (a + b) / 2, h0 + 1) :: l, ?_, ?_, ?_⟩
          · rw [List.isChain_cons_cons]
            exact ⟨⟨rfl, le_refl _, by simp; omega⟩, hl1⟩
          · rw [List.getLast_cons (by simp)]; exact hl2
          · intro z hz
            rcases List.mem_cons.1 hz with rfl | hz
            · exact hx'
            · exact memL z (hl3 z hz)
        · obtain ⟨l, hl1, hl2, hl3⟩ := ih _ (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega)
            _ (seg_root _ _ _) y hy (bR y hy).1 (bR y hy).2.2.1
          refine ⟨((a + b) / 2, b, h0 + 1) :: l, ?_, ?_, ?_⟩
          · rw [List.isChain_cons_cons]
            exact ⟨⟨rfl, by simp; omega, le_refl _⟩, hl1⟩
          · rw [List.getLast_cons (by simp)]; exact hl2
          · intro z hz
            rcases List.mem_cons.1 hz with rfl | hz
            · exact hx'
            · exact memR z (hl3 z hz)
      · have bx := bL x hx
        rcases hy with rfl | hy | hy
        · simp at h1 h2; omega
        · obtain ⟨l, hl1, hl2, hl3⟩ := ih _ (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega)
            x hx y hy h1 h2
          exact ⟨l, hl1, hl2, fun z hz => memL z (hl3 z hz)⟩
        · have := bR y hy; omega
      · have bx := bR x hx
        rcases hy with rfl | hy | hy
        · simp at h1 h2; omega
        · have := bL y hy; omega
        · obtain ⟨l, hl1, hl2, hl3⟩ := ih _ (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega)
            x hx y hy h1 h2
          exact ⟨l, hl1, hl2, fun z hz => memR z (hl3 z hz)⟩
    · simp only [List.mem_singleton] at hx hy
      subst hx; subst hy
      exact ⟨[], by simp, rfl, by simp [hx']⟩

theorem edge_mem {A : Type} (es : List A) (p : ℕ × ℕ × ℕ) (i : ℕ) (h1 : p.1 ≤ i) (h2 : i < p.2.1)
    (hi : i < es.length) : es[i] ∈ intervalEdges es p := by
  unfold intervalEdges
  have hlen : i - p.1 < ((es.drop p.1).take (p.2.1 - p.1)).length := by
    simp; omega
  have : ((es.drop p.1).take (p.2.1 - p.1))[i - p.1] = es[i] := by
    simp [List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← this]; exact List.getElem_mem hlen

theorem leaf_edges {A : Type} (es : List A) (i h : ℕ) (hi : i < es.length) :
    intervalEdges es (i, i + 1, h) = [es[i]] := by
  unfold intervalEdges
  simp only [Nat.add_sub_cancel_left]
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

end L43

namespace L43
open DirectedGlobalMincut.Sampling BasicPackArb.Main

section HL
variable {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))

def st (x y : Fin n) : Prop := ∃ a ∈ T, G.tail a = x ∧ G.head a = y

structure TF : Prop where
  sub : T ⊆ G.arcs
  root : ∀ a ∈ T, G.head a ≠ r
  par : ∀ v, v ≠ r → ∃! a, a ∈ T ∧ G.head a = v
  reach : ∀ v, Relation.ReflTransGen (st G T) r v

theorem tf_of {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (hT : IsTree G r T) : TF G r T := by
  obtain ⟨A, hv, hr, ha⟩ := hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ha]; exact A.arcs_subset
  · intro a h; rw [← ha] at h; rw [← hr]; exact A.root_inDeg a h
  · intro v hv'; rw [← ha]; exact A.inDeg_one v (by rw [hv]; exact Finset.mem_univ _) (by rw [hr]; exact hv')
  · intro v
    have := A.reach v (by rw [hv]; exact Finset.mem_univ _)
    rw [hr, ha] at this; exact this

variable {G r T}

theorem in_unique (h : TF G r T) {a b : Fin m} (ha : a ∈ T) (hb : b ∈ T)
    (hab : G.head a = G.head b) : a = b := by
  obtain ⟨c, _, hc⟩ := h.par (G.head a) (h.root a ha)
  exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm

theorem st_in (h : TF G r T) {y y' u : Fin n} (h1 : st G T y u) (h2 : st G T y' u) : y = y' := by
  obtain ⟨a, ha, rfl, rfl⟩ := h1
  obtain ⟨b, hb, rfl, hab⟩ := h2
  rw [in_unique h ha hb hab.symm]

theorem acyc (h : TF G r T) (v : Fin n) : ¬ Relation.TransGen (st G T) v v := by
  have key : ∀ x, Relation.ReflTransGen (st G T) r x → ¬ Relation.TransGen (st G T) x x := by
    intro x hx
    induction hx with
    | refl =>
      intro hc
      obtain ⟨b, _, a, ha, _, hh⟩ := Relation.TransGen.tail'_iff.1 hc
      exact h.root a ha hh
    | tail _ hyx ih =>
      intro hc
      obtain ⟨b, hb1, hb2⟩ := Relation.TransGen.tail'_iff.1 hc
      have := st_in h hb2 hyx
      subst this
      exact ih (Relation.TransGen.head'_iff.2 ⟨_, hyx, hb1⟩)
  exact key v (h.reach v)

theorem rtg_antisymm (h : TF G r T) {a b : Fin n} (h1 : Relation.ReflTransGen (st G T) a b)
    (h2 : Relation.ReflTransGen (st G T) b a) : a = b := by
  rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨c, hac, hcb⟩
  · rfl
  · exact absurd (Relation.TransGen.head'_iff.2 ⟨c, hac, hcb.trans h2⟩) (acyc h a)

theorem comparable (h : TF G r T) {a u : Fin n} (h1 : Relation.ReflTransGen (st G T) a u) :
    ∀ b, Relation.ReflTransGen (st G T) b u →
      Relation.ReflTransGen (st G T) a b ∨ Relation.ReflTransGen (st G T) b a := by
  induction h1 with
  | refl => intro b hb; exact Or.inr hb
  | @tail y u hay hyu ih =>
    intro b hb
    rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨y', hby', hy'u⟩
    · exact Or.inl (hay.tail hyu)
    · have := st_in h hy'u hyu
      subst this
      exact ih b hby'

noncomputable def sub (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => Relation.ReflTransGen (st G T) v u)

theorem mem_sub {v u : Fin n} : u ∈ sub (G := G) (T := T) v ↔ Relation.ReflTransGen (st G T) v u := by
  unfold sub; simp

theorem size_eq (v : Fin n) : subtreeSize G T v = (sub (G := G) (T := T) v).card := by
  unfold subtreeSize sub
  congr 1

theorem sub_child (h : TF G r T) {e : Fin m} (he : e ∈ T) :
    sub (G := G) (T := T) (G.head e) ⊆ (sub (G := G) (T := T) (G.tail e)).erase (G.tail e) := by
  intro u hu
  rw [mem_sub] at hu
  rw [Finset.mem_erase, mem_sub]
  refine ⟨?_, Relation.ReflTransGen.head ⟨e, he, rfl, rfl⟩ hu⟩
  rintro rfl
  exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨e, he, rfl, rfl⟩, hu⟩)

theorem card_child (h : TF G r T) {e : Fin m} (he : e ∈ T) :
    (sub (G := G) (T := T) (G.head e)).card + 1 ≤ (sub (G := G) (T := T) (G.tail e)).card := by
  have h1 := Finset.card_le_card (sub_child h he)
  have h2 : G.tail e ∈ sub (G := G) (T := T) (G.tail e) := mem_sub.2 Relation.ReflTransGen.refl
  rw [Finset.card_erase_of_mem h2] at h1
  have := Finset.card_pos.2 ⟨_, h2⟩
  omega

theorem mem_heavy {e : Fin m} : e ∈ heavyEdges G T ↔
    e ∈ T ∧ (sub (G := G) (T := T) (G.tail e)).card < 2 * (sub (G := G) (T := T) (G.head e)).card := by
  unfold heavyEdges
  rw [Finset.mem_filter, size_eq, size_eq]

theorem heavy_unique (h : TF G r T) {e1 e2 : Fin m} (h1 : e1 ∈ heavyEdges G T)
    (h2 : e2 ∈ heavyEdges G T) (ht : G.tail e1 = G.tail e2) : e1 = e2 := by
  by_contra hne
  rw [mem_heavy] at h1 h2
  have hc : G.head e1 ≠ G.head e2 := fun hh => hne (in_unique h h1.1 h2.1 hh)
  have hdisj : Disjoint (sub (G := G) (T := T) (G.head e1)) (sub (G := G) (T := T) (G.head e2)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [mem_sub] at hu1 hu2
    have hback : ∀ {x y : Fin m}, x ∈ T → y ∈ T → G.tail x = G.tail y → G.head x ≠ G.head y →
        Relation.ReflTransGen (st G T) (G.head x) (G.head y) → False := by
      intro x y hx hy hxy hne' hr
      rcases Relation.ReflTransGen.cases_tail hr with heq | ⟨c, hc1, hc2⟩
      · exact hne' heq.symm
      · have := st_in h hc2 ⟨y, hy, rfl, rfl⟩
        subst this
        rw [← hxy] at hc1
        exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨x, hx, rfl, rfl⟩, hc1⟩)
    rcases comparable h hu1 _ hu2 with hr | hr
    · exact hback h1.1 h2.1 ht hc hr
    · exact hback h2.1 h1.1 ht.symm (Ne.symm hc) hr
  have hu := Finset.card_union_of_disjoint hdisj
  have hsub : sub (G := G) (T := T) (G.head e1) ∪ sub (G := G) (T := T) (G.head e2) ⊆
      (sub (G := G) (T := T) (G.tail e1)).erase (G.tail e1) := by
    apply Finset.union_subset (sub_child h h1.1)
    rw [ht]; exact sub_child h h2.1
  have := Finset.card_le_card hsub
  have h3 : G.tail e1 ∈ sub (G := G) (T := T) (G.tail e1) := mem_sub.2 Relation.ReflTransGen.refl
  rw [Finset.card_erase_of_mem h3] at this
  rw [ht] at h1 this
  omega

def hs (x y : Fin n) : Prop := ∃ e ∈ heavyEdges G T, G.tail e = x ∧ G.head e = y

theorem hs_st {x y : Fin n} (hh : hs (G := G) (T := T) x y) : st G T x y := by
  obtain ⟨e, he, h1, h2⟩ := hh
  exact ⟨e, (Finset.mem_filter.1 he).1, h1, h2⟩

theorem hr_rt {x y : Fin n} (hh : Relation.ReflTransGen (hs (G := G) (T := T)) x y) :
    Relation.ReflTransGen (st G T) x y := Relation.ReflTransGen.mono (fun _ _ h => hs_st h) _ _ hh

theorem chain_sub : ∀ (fuel : ℕ) (v : Fin n) (e : Fin m), e ∈ heavyChain G T fuel v →
    e ∈ heavyEdges G T ∧ Relation.ReflTransGen (hs (G := G) (T := T)) v (G.tail e) := by
  intro fuel
  induction fuel with
  | zero => intro v e he; simp [heavyChain] at he
  | succ k ih =>
    intro v e he
    simp only [heavyChain] at he
    split at he
    · simp at he
    · rename_i e0 he0
      have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
      rw [Finset.mem_filter] at hm
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨hm.1, by rw [hm.2]⟩
      · obtain ⟨h1, h2⟩ := ih _ e he
        exact ⟨h1, Relation.ReflTransGen.head ⟨e0, hm.1, hm.2, rfl⟩ h2⟩

theorem chain_nodup (h : TF G r T) : ∀ (fuel : ℕ) (v : Fin n), (heavyChain G T fuel v).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro v; simp [heavyChain]
  | succ k ih =>
    intro v
    simp only [heavyChain]
    split
    · simp
    · rename_i e0 he0
      have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
      rw [Finset.mem_filter] at hm
      refine List.nodup_cons.2 ⟨?_, ih _⟩
      intro hin
      obtain ⟨_, h2⟩ := chain_sub k _ e0 hin
      exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, hs_st ⟨e0, hm.1, rfl, rfl⟩, hr_rt h2⟩)

theorem chain_complete (h : TF G r T) : ∀ (fuel : ℕ) (v : Fin n),
    (sub (G := G) (T := T) v).card ≤ fuel → ∀ e, e ∈ heavyEdges G T →
    Relation.ReflTransGen (hs (G := G) (T := T)) v (G.tail e) → e ∈ heavyChain G T fuel v := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv
    have : v ∈ sub (G := G) (T := T) v := mem_sub.2 Relation.ReflTransGen.refl
    have := Finset.card_pos.2 ⟨_, this⟩
    omega
  | succ k ih =>
    intro v hv e he hp
    simp only [heavyChain]
    split
    · rename_i hnone
      exfalso
      have hex : ∃ e' ∈ heavyEdges G T, G.tail e' = v := by
        rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c, ⟨e', he', h1, _⟩, _⟩
        · exact ⟨e, he, heq.symm⟩
        · exact ⟨e', he', h1⟩
      obtain ⟨e', he', h1⟩ := hex
      have : e' ∈ ((heavyEdges G T).filter (fun e => G.tail e = v)).sort (· ≤ ·) := by
        rw [Finset.mem_sort, Finset.mem_filter]; exact ⟨he', h1⟩
      rw [List.head?_eq_none_iff] at hnone
      rw [hnone] at this; simp at this
    · rename_i e0 he0
      have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
      rw [Finset.mem_filter] at hm
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c, ⟨e', he', h1, h2⟩, hc⟩
      · have : e = e0 := heavy_unique h he hm.1 (by rw [hm.2, heq])
        subst this; exact List.mem_cons_self
      · have : e' = e0 := heavy_unique h he' hm.1 (by rw [hm.2, h1])
        subst this
        apply List.mem_cons_of_mem
        have hc0 := card_child h (Finset.mem_filter.1 hm.1).1
        rw [hm.2] at hc0
        exact ih _ (by omega) e he (by rw [← h2] at hc; exact hc)

def Top (v : Fin n) : Prop := v = r ∨ ∃ e ∈ T \ heavyEdges G T, G.head e = v

theorem top_exists (h : TF G r T) (x : Fin n) :
    ∃ t, Top (G := G) (r := r) (T := T) t ∧ Relation.ReflTransGen (hs (G := G) (T := T)) t x := by
  induction h.reach x with
  | refl => exact ⟨r, Or.inl rfl, Relation.ReflTransGen.refl⟩
  | @tail y x _ hyx ih =>
    obtain ⟨a, ha, h1, h2⟩ := hyx
    by_cases hh : a ∈ heavyEdges G T
    · obtain ⟨t, ht, hp⟩ := ih
      exact ⟨t, ht, hp.tail ⟨a, hh, h1, h2⟩⟩
    · exact ⟨x, Or.inr ⟨a, Finset.mem_sdiff.2 ⟨ha, hh⟩, h2⟩, Relation.ReflTransGen.refl⟩

theorem pass (h : TF G r T) {a x : Fin n} (hp : Relation.ReflTransGen (hs (G := G) (T := T)) a x) :
    ∀ b, Relation.ReflTransGen (st G T) a b → Relation.ReflTransGen (st G T) b x →
      b = a ∨ ∃ e ∈ heavyEdges G T, G.head e = b := by
  induction hp with
  | refl => intro b h1 h2; exact Or.inl (rtg_antisymm h h1 h2).symm
  | @tail y x _ hyx ih =>
    intro b h1 h2
    obtain ⟨e, he, het, heh⟩ := hyx
    rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨y', hby', hy'⟩
    · exact Or.inr ⟨e, he, heh⟩
    · have := st_in h hy' ⟨e, (Finset.mem_filter.1 he).1, het, heh⟩
      subst this
      exact ih b h1 hby'

theorem top_unique (h : TF G r T) {t1 t2 x : Fin n} (ht1 : Top (G := G) (r := r) (T := T) t1)
    (ht2 : Top (G := G) (r := r) (T := T) t2)
    (h1 : Relation.ReflTransGen (hs (G := G) (T := T)) t1 x)
    (h2 : Relation.ReflTransGen (hs (G := G) (T := T)) t2 x) : t1 = t2 := by
  have key : ∀ {s1 s2 : Fin n}, Top (G := G) (r := r) (T := T) s2 →
      Relation.ReflTransGen (hs (G := G) (T := T)) s1 x →
      Relation.ReflTransGen (st G T) s1 s2 → Relation.ReflTransGen (st G T) s2 x → s2 = s1 := by
    intro s1 s2 hs2 hp hr1 hr2
    rcases pass h hp s2 hr1 hr2 with heq | ⟨e, he, hh⟩
    · exact heq
    · exfalso
      have heT := (Finset.mem_filter.1 he).1
      rcases hs2 with rfl | ⟨l, hl, hlh⟩
      · exact h.root e heT hh
      · rw [Finset.mem_sdiff] at hl
        have := in_unique h heT hl.1 (by rw [hh, hlh])
        subst this; exact hl.2 he
  rcases comparable h (hr_rt h1) _ (hr_rt h2) with hr | hr
  · exact (key ht2 h1 hr (hr_rt h2)).symm
  · exact key ht1 h2 hr (hr_rt h1)

theorem pieceEdges_pos {v : Fin n} (ht : Top (G := G) (r := r) (T := T) v) :
    pieceEdges G r T (.inl v) = heavyChain G T n v := by
  unfold Top at ht; simp only [pieceEdges]; rw [if_pos ht]

theorem pieceEdges_neg {v : Fin n} (ht : ¬ Top (G := G) (r := r) (T := T) v) :
    pieceEdges G r T (.inl v) = [] := by
  unfold Top at ht; simp only [pieceEdges]; rw [if_neg ht]

theorem piece_sub (key : PieceKey n m) (f : Fin m) (hf : f ∈ pieceEdges G r T key) : f ∈ T := by
  cases key with
  | inl v =>
    by_cases ht : Top (G := G) (r := r) (T := T) v
    · rw [pieceEdges_pos ht] at hf
      exact (Finset.mem_filter.1 (chain_sub n v f hf).1).1
    · rw [pieceEdges_neg ht] at hf; simp at hf
  | inr e =>
    simp only [pieceEdges] at hf
    split_ifs at hf with hh
    · rw [List.mem_singleton] at hf; subst hf; exact (Finset.mem_sdiff.1 hh).1
    · simp at hf

theorem piece_nodup (h : TF G r T) (key : PieceKey n m) : (pieceEdges G r T key).Nodup := by
  cases key with
  | inl v =>
    by_cases ht : Top (G := G) (r := r) (T := T) v
    · rw [pieceEdges_pos ht]; exact chain_nodup h n v
    · rw [pieceEdges_neg ht]; simp
  | inr e =>
    simp only [pieceEdges]; split_ifs <;> simp

theorem piece_exists (h : TF G r T) (f : Fin m) (hf : f ∈ T) : ∃ key, f ∈ pieceEdges G r T key := by
  by_cases hh : f ∈ heavyEdges G T
  · obtain ⟨t, ht, hp⟩ := top_exists h (G.tail f)
    refine ⟨.inl t, ?_⟩
    rw [pieceEdges_pos ht]
    apply chain_complete h n t _ f hh hp
    calc (sub (G := G) (T := T) t).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  · refine ⟨.inr f, ?_⟩
    simp only [pieceEdges]
    rw [if_pos (Finset.mem_sdiff.2 ⟨hf, hh⟩)]; simp

theorem piece_unique (h : TF G r T) (f : Fin m) (k1 k2 : PieceKey n m)
    (h1 : f ∈ pieceEdges G r T k1) (h2 : f ∈ pieceEdges G r T k2) : k1 = k2 := by
  cases k1 with
  | inl t1 =>
    by_cases ht1 : Top (G := G) (r := r) (T := T) t1
    swap; · rw [pieceEdges_neg ht1] at h1; simp at h1
    rw [pieceEdges_pos ht1] at h1
    obtain ⟨hh1, hp1⟩ := chain_sub n t1 f h1
    cases k2 with
    | inl t2 =>
      by_cases ht2 : Top (G := G) (r := r) (T := T) t2
      swap; · rw [pieceEdges_neg ht2] at h2; simp at h2
      rw [pieceEdges_pos ht2] at h2
      obtain ⟨_, hp2⟩ := chain_sub n t2 f h2
      rw [top_unique h ht1 ht2 hp1 hp2]
    | inr e2 =>
      simp only [pieceEdges] at h2
      split_ifs at h2 with he2
      · rw [List.mem_singleton] at h2; subst h2
        exact absurd hh1 (Finset.mem_sdiff.1 he2).2
      · simp at h2
  | inr e1 =>
    simp only [pieceEdges] at h1
    split_ifs at h1 with he1
    swap; · simp at h1
    rw [List.mem_singleton] at h1; subst h1
    cases k2 with
    | inl t2 =>
      by_cases ht2 : Top (G := G) (r := r) (T := T) t2
      · rw [pieceEdges_pos ht2] at h2
        exact absurd (chain_sub n t2 f h2).1 (Finset.mem_sdiff.1 he1).2
      · rw [pieceEdges_neg ht2] at h2; simp at h2
    | inr e2 =>
      simp only [pieceEdges] at h2
      split_ifs at h2 with he2
      · rw [List.mem_singleton] at h2; rw [h2]
      · simp at h2

end HL

end L43

open scoped ENNReal NNReal

namespace L43
open DirectedGlobalMincut.Sampling BasicPackArb.Main MenuPricing

section Aux
variable {n m : ℕ} {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

theorem mem_positions {key : PieceKey n m} {z : ℕ × ℕ × ℕ} :
    (key, z) ∈ segmentPositions G r T ↔ z ∈ segmentIntervals (pieceEdges G r T key) := by
  unfold segmentPositions
  simp

theorem mem_segInt {A : Type} {es : List A} {z : ℕ × ℕ × ℕ} :
    z ∈ segmentIntervals es ↔ es ≠ [] ∧ z ∈ segTree 0 es.length 0 := by
  unfold segmentIntervals; cases es <;> simp

theorem segInt_bounds {A : Type} {es : List A} {z : ℕ × ℕ × ℕ} (h : z ∈ segmentIntervals es) :
    z.1 < z.2.1 ∧ z.2.1 ≤ es.length := by
  rw [mem_segInt] at h
  have hl : 0 < es.length := List.length_pos_iff.2 h.1
  have := seg_bounds _ 0 es.length 0 rfl hl z h.2
  omega

theorem segInt_same {A : Type} {es : List A} {z z' : ℕ × ℕ × ℕ} (h : z ∈ segmentIntervals es)
    (h' : z' ∈ segmentIntervals es) (h1 : z.1 = z'.1) (h2 : z.2.1 = z'.2.1) : z = z' := by
  rw [mem_segInt] at h h'
  exact seg_sameint _ 0 es.length 0 rfl (List.length_pos_iff.2 h.1) z h.2 z' h'.2 h1 h2

theorem pos_mem (p : SegmentNode G r T) : p.val.2 ∈ segmentIntervals (pieceEdges G r T p.val.1) :=
  mem_positions.1 p.2

def Leaf (p : SegmentNode G r T) : Prop := p.val.2.2.1 = p.val.2.1 + 1

def HasEdge (p : SegmentNode G r T) (f : Fin m) : Prop :=
  ∃ hi : p.val.2.1 < (pieceEdges G r T p.val.1).length, (pieceEdges G r T p.val.1)[p.val.2.1] = f

theorem leaf_exists (hT : TF G r T) (f : Fin m) (hf : f ∈ T) :
    ∃ p : SegmentNode G r T, Leaf p ∧ HasEdge p f := by
  obtain ⟨key, hk⟩ := piece_exists hT f hf
  obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hk
  have hne : pieceEdges G r T key ≠ [] := List.ne_nil_of_mem hk
  obtain ⟨h, hh⟩ := seg_leaf _ 0 _ 0 rfl i (Nat.zero_le _) hi
  exact ⟨⟨(key, (i, i + 1, h)), mem_positions.2 (mem_segInt.2 ⟨hne, hh⟩)⟩, rfl, hi, hfi⟩

theorem leaf_unique (hT : TF G r T) {f : Fin m} {p p' : SegmentNode G r T} (hp : Leaf p)
    (hp' : Leaf p') (he : HasEdge p f) (he' : HasEdge p' f) : p = p' := by
  obtain ⟨⟨k, i, j, h⟩, hpos⟩ := p
  obtain ⟨⟨k', i', j', h'⟩, hpos'⟩ := p'
  obtain ⟨hi, hfi⟩ := he
  obtain ⟨hi', hfi'⟩ := he'
  simp only [Leaf] at hp hp' hi hi' hfi hfi'
  have hk : k = k' := piece_unique hT f _ _ (hfi ▸ List.getElem_mem hi) (hfi' ▸ List.getElem_mem hi')
  subst hk
  have hii : i = i' := by
    rw [← hfi'] at hfi
    exact (List.Nodup.getElem_inj_iff (piece_nodup hT k)).1 hfi
  subst hii
  have := segInt_same (mem_positions.1 hpos) (mem_positions.1 hpos') rfl (by simp [hp, hp'])
  apply Subtype.ext
  simp only at this ⊢
  rw [this]

noncomputable def leafOf (hT : TF G r T) (f : {f // f ∈ T}) : SegmentNode G r T :=
  (leaf_exists hT f.1 f.2).choose

theorem leafOf_spec (hT : TF G r T) (f : {f // f ∈ T}) : Leaf (leafOf hT f) ∧ HasEdge (leafOf hT f) f.1 :=
  (leaf_exists hT f.1 f.2).choose_spec

theorem leafOf_inj (hT : TF G r T) : Function.Injective (leafOf hT) := by
  intro f f' h
  obtain ⟨_, hi, hf⟩ := (leafOf_spec hT f)
  obtain ⟨_, hi', hf'⟩ := (leafOf_spec hT f')
  apply Subtype.ext
  rw [← hf, ← hf']
  simp only [h]

theorem leaf_is_leafOf (hT : TF G r T) {p : SegmentNode G r T} (hp : Leaf p) :
    ∃ f, p = leafOf hT f := by
  have hb := segInt_bounds (pos_mem p)
  have hi : p.val.2.1 < (pieceEdges G r T p.val.1).length := by
    unfold Leaf at hp; omega
  have hfT := piece_sub (G := G) (r := r) (T := T) _ _ (List.getElem_mem hi)
  refine ⟨⟨_, hfT⟩, leaf_unique hT hp (leafOf_spec hT _).1 ⟨hi, rfl⟩ (leafOf_spec hT _).2⟩

def rank : CompressedNode G r T → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr p) => p.val.2.2.2 + 2

theorem rank_lt {u w : CompressedNode G r T} (h : compressedAdj G r T u w) : rank u < rank w := by
  rcases u with u | u | u <;> rcases w with w | w | w <;>
    simp [compressedAdj, intervalChild, rank] at h ⊢
  omega

theorem cacyc (v : CompressedNode G r T) : ¬ Relation.TransGen (compressedAdj G r T) v v := by
  have : ∀ u w, Relation.TransGen (compressedAdj G r T) u w → rank u < rank w := by
    intro u w h
    induction h with
    | single h => exact rank_lt h
    | tail _ h ih => exact ih.trans (rank_lt h)
  exact fun h => lt_irrefl _ (this v v h)

theorem cadj_not_inl (u : CompressedNode G r T) (v : {v : Fin n // v ≠ r}) :
    ¬ compressedAdj G r T u (.inl v) := by
  rcases u with u | u | u <;> simp [compressedAdj]

theorem leaf_noout {p : SegmentNode G r T} (hp : Leaf p) (w : CompressedNode G r T) :
    ¬ compressedAdj G r T (.inr (.inr p)) w := by
  rcases w with w | w | q <;> simp only [compressedAdj, not_false_eq_true, not_and]
  intro hk hch
  obtain ⟨hh, h1, h2⟩ := hch
  have hq := pos_mem q
  rw [← hk] at hq
  have bq := segInt_bounds hq
  unfold Leaf at hp
  have := segInt_same hq (pos_mem p) (by omega) (by omega)
  rw [this] at hh; omega

theorem reach_y {e : Fin m} {x : CompressedNode G r T}
    (h : Relation.TransGen (compressedAdj G r T) (.inr (.inl e)) x) :
    ∃ q : SegmentNode G r T, x = .inr (.inr q) ∧ e ∈ G.arcs ∧ ∃ p : SegmentNode G r T,
      p.val.2 ∈ intervalCover (pieceEdges G r T p.val.1) (pathEdges G T e) ∧ p.val.1 = q.val.1 ∧
      p.val.2.1 ≤ q.val.2.1 ∧ q.val.2.2.1 ≤ p.val.2.2.1 := by
  induction h with
  | @single b hab =>
    rcases b with b | b | q <;> simp only [compressedAdj] at hab
    exact ⟨q, rfl, hab.1, q, hab.2, rfl, le_refl _, le_refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨q, rfl, he, p, hp1, hp2, hp3, hp4⟩ := ih
    rcases c with c | c | c <;> simp only [compressedAdj] at hbc
    obtain ⟨hk, _, h1, h2⟩ := hbc
    exact ⟨c, rfl, he, p, hp1, hp2.trans hk, hp3.trans h1, h2.trans hp4⟩

theorem cover_sub {A : Type} [DecidableEq A] {es : List A} {F : Finset A} {z : ℕ × ℕ × ℕ}
    (h : z ∈ intervalCover es F) : (intervalEdges es z).toFinset ⊆ F := by
  simp only [intervalCover, Finset.mem_filter] at h
  exact h.2.1

theorem reach_leaf (hT : TF G r T) {e : Fin m} {f : {f // f ∈ T}}
    (h : Relation.TransGen (compressedAdj G r T) (.inr (.inl e)) (.inr (.inr (leafOf hT f)))) :
    e ∈ G.arcs ∧ f.val ∈ pathEdges G T e := by
  obtain ⟨q, hq, he, p, hp1, hp2, hp3, hp4⟩ := reach_y h
  simp only [Sum.inr.injEq] at hq
  refine ⟨he, ?_⟩
  obtain ⟨hl, hi, hf⟩ := leafOf_spec hT f
  rw [← hq] at hp2 hp3 hp4
  unfold Leaf at hl
  have hi' : (leafOf hT f).val.2.1 < (pieceEdges G r T p.val.1).length := by rw [hp2]; exact hi
  have hm := edge_mem (pieceEdges G r T p.val.1) p.val.2 _ hp3 (by omega) hi'
  have : (pieceEdges G r T p.val.1)[(leafOf hT f).val.2.1] = f.val := by
    rw [← hf]; congr 1 <;> rw [hp2]
  rw [this] at hm
  exact cover_sub hp1 (List.mem_toFinset.2 hm)

end Aux

end L43

open scoped ENNReal NNReal

namespace L43
open DirectedGlobalMincut.Sampling BasicPackArb.Main MenuPricing

section PathEx
variable {n m : ℕ} {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

noncomputable def ndOf (k : PieceKey n m) (e : Fin m) (z : ℕ × ℕ × ℕ) : CompressedNode G r T := by
  classical
  exact if h : (k, z) ∈ segmentPositions G r T then .inr (.inr ⟨(k, z), h⟩) else .inr (.inl e)

theorem ndOf_pos {k : PieceKey n m} {e : Fin m} {z : ℕ × ℕ × ℕ}
    (h : (k, z) ∈ segmentPositions G r T) : ndOf (G := G) (r := r) (T := T) k e z = .inr (.inr ⟨(k, z), h⟩) := by
  unfold ndOf; rw [dif_pos h]

theorem map_chain (k : PieceKey n m) (e : Fin m) :
    ∀ L : List (ℕ × ℕ × ℕ), (∀ z ∈ L, (k, z) ∈ segmentPositions G r T) → L.IsChain intervalChild →
      (L.map (ndOf (G := G) (r := r) (T := T) k e)).IsChain (compressedAdj G r T)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, hm, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · rw [ndOf_pos (hm a (by simp)), ndOf_pos (hm b (by simp))]
      simp only [compressedAdj]
      exact ⟨trivial, hc.1⟩
    · have := map_chain k e (b :: rest) (fun z hz => hm z (List.mem_cons_of_mem _ hz)) hc.2
      simpa using this

theorem path_exists (hT : TF G r T) {e : Fin m} (he : e ∈ G.arcs) (f : {f // f ∈ T})
    (hf : f.val ∈ pathEdges G T e) :
    ∃ l : List (CompressedNode G r T), (∀ x ∈ l, ∃ p, x = .inr (.inr p)) ∧
      ((.inr (.inl e)) :: l).IsChain (compressedAdj G r T) ∧
      ((.inr (.inl e)) :: l).getLast (by simp) = .inr (.inr (leafOf hT f)) := by
  classical
  obtain ⟨hl, hi, hfe⟩ := leafOf_spec hT f
  have hℓpos := pos_mem (leafOf hT f)
  have hℓeq : (leafOf hT f).val.2 = ((leafOf hT f).val.2.1, (leafOf hT f).val.2.1 + 1, (leafOf hT f).val.2.2.2) := by
    unfold Leaf at hl; rw [← hl]
  let S := (segmentIntervals (pieceEdges G r T (leafOf hT f).val.1)).toFinset.filter (fun z =>
    z.1 ≤ (leafOf hT f).val.2.1 ∧ (leafOf hT f).val.2.2.1 ≤ z.2.1 ∧
      (intervalEdges (pieceEdges G r T (leafOf hT f).val.1) z).toFinset ⊆ pathEdges G T e)
  have hℓS : (leafOf hT f).val.2 ∈ S := by
    simp only [S, Finset.mem_filter, List.mem_toFinset]
    refine ⟨hℓpos, le_refl _, le_refl _, ?_⟩
    rw [hℓeq, leaf_edges _ _ _ hi, hfe]
    simpa using hf
  obtain ⟨z, hzS, hzmin⟩ := Finset.exists_min_image S (fun z => z.2.2) ⟨_, hℓS⟩
  have hzS' := hzS
  simp only [S, Finset.mem_filter, List.mem_toFinset] at hzS'
  obtain ⟨hzpos, hz1, hz2, hzF⟩ := hzS'
  have hzc : z ∈ intervalCover (pieceEdges G r T (leafOf hT f).val.1) (pathEdges G T e) := by
    simp only [intervalCover, Finset.mem_filter, List.mem_toFinset]
    refine ⟨hzpos, hzF, fun par hpar hch hparF => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hch
    have hparS : par ∈ S := by
      simp only [S, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hpar, by omega, by omega, hparF⟩
    have := hzmin par hparS
    omega
  have hzT := mem_segInt.1 hzpos
  have hℓT := mem_segInt.1 hℓpos
  obtain ⟨l, hc, hlast, hmem⟩ := seg_chain _ 0 _ 0 rfl (List.length_pos_iff.2 hzT.1) z hzT.2 _ hℓT.2 hz1 hz2
  have hmemP : ∀ z' ∈ z :: l, ((leafOf hT f).val.1, z') ∈ segmentPositions G r T :=
    fun z' hz' => mem_positions.2 (mem_segInt.2 ⟨hzT.1, hmem z' hz'⟩)
  refine ⟨(z :: l).map (ndOf (G := G) (r := r) (T := T) (leafOf hT f).val.1 e), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hx
    rw [ndOf_pos (hmemP z' hz')]
    exact ⟨_, rfl⟩
  · rw [List.map_cons, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · rw [ndOf_pos (hmemP z (by simp))]
      simp only [compressedAdj]
      exact ⟨he, hzc⟩
    · have := map_chain (G := G) (r := r) (T := T) (leafOf hT f).val.1 e (z :: l) hmemP hc
      simpa using this
  · rw [List.getLast_cons (by simp), List.getLast_map, hlast]
    rw [ndOf_pos (by exact (leafOf hT f).2)]

end PathEx

end L43

open scoped ENNReal NNReal

namespace L43
open DirectedGlobalMincut.Sampling BasicPackArb.Main MenuPricing

section Dirs
variable {n m : ℕ} {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

theorem c_arcs (q : Fin m → ℝ) (a) :
    a ∈ (compressedNetwork G r T q).graph.arcs ↔ compressedAdj G r T a.1 a.2 := by
  simp [compressedNetwork]

theorem w_arcs (q : Fin m → ℝ) (a) : a ∈ (warmNetwork G r T q).graph.arcs ↔ warmAdj G r T a.1 a.2 := by
  simp [warmNetwork]

section WS
variable (g : WarmNode r T × WarmNode r T → ℝ) (hoff : ∀ a, ¬ warmAdj G r T a.1 a.2 → g a = 0)
include hoff

theorem ws_in_inl (v) : ∑ u, g (u, .inl v) = 0 := by
  apply Finset.sum_eq_zero; intro u _
  apply hoff; rcases u with u | u | u <;> simp [warmAdj]

theorem ws_out_inl (v) : ∑ w, g (.inl v, w) = ∑ e, g (.inl v, .inr (.inl e)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (fun w _ => hoff (.inl v, .inl w) (by simp [warmAdj])),
    Finset.sum_eq_zero (s := Finset.univ) (fun w _ => hoff (.inl v, .inr (.inr w)) (by simp [warmAdj]))]
  simp

theorem ws_in_y (e) : ∑ u, g (u, .inr (.inl e)) = ∑ v, g (.inl v, .inr (.inl e)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (fun w _ => hoff (.inr (.inl w), .inr (.inl e)) (by simp [warmAdj])),
    Finset.sum_eq_zero (s := Finset.univ) (fun w _ => hoff (.inr (.inr w), .inr (.inl e)) (by simp [warmAdj]))]
  simp

theorem ws_out_y (e) : ∑ w, g (.inr (.inl e), w) = ∑ f, g (.inr (.inl e), .inr (.inr f)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (fun w _ => hoff (.inr (.inl e), .inl w) (by simp [warmAdj])),
    Finset.sum_eq_zero (s := Finset.univ) (fun w _ => hoff (.inr (.inl e), .inr (.inl w)) (by simp [warmAdj]))]
  simp

theorem ws_in_t (f) : ∑ u, g (u, .inr (.inr f)) = ∑ e, g (.inr (.inl e), .inr (.inr f)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (fun w _ => hoff (.inl w, .inr (.inr f)) (by simp [warmAdj])),
    Finset.sum_eq_zero (s := Finset.univ) (fun w _ => hoff (.inr (.inr w), .inr (.inr f)) (by simp [warmAdj]))]
  simp

theorem ws_out_t (f) : ∑ w, g (.inr (.inr f), w) = 0 := by
  apply Finset.sum_eq_zero; intro u _
  apply hoff; rcases u with u | u | u <;> simp [warmAdj]

end WS

section CS
variable (g : CompressedNode G r T × CompressedNode G r T → ℝ)
  (hoff : ∀ a, ¬ compressedAdj G r T a.1 a.2 → g a = 0)
include hoff

theorem cs_in_inl (v) : ∑ u, g (u, .inl v) = 0 := by
  apply Finset.sum_eq_zero; intro u _
  apply hoff; rcases u with u | u | u <;> simp [compressedAdj]

theorem cs_out_inl (v) : ∑ w, g (.inl v, w) = ∑ e, g (.inl v, .inr (.inl e)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (fun w _ => hoff (.inl v, .inl w) (by simp [compressedAdj])),
    Finset.sum_eq_zero (s := Finset.univ) (fun w _ => hoff (.inl v, .inr (.inr w)) (by simp [compressedAdj]))]
  simp

theorem cs_in_y (e) : ∑ u, g (u, .inr (.inl e)) = ∑ v, g (.inl v, .inr (.inl e)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (fun w _ => hoff (.inr (.inl w), .inr (.inl e)) (by simp [compressedAdj])),
    Finset.sum_eq_zero (s := Finset.univ) (fun w _ => hoff (.inr (.inr w), .inr (.inl e)) (by simp [compressedAdj]))]
  simp

end CS

noncomputable def gsB (G : Graph n m) (g0 : WarmNode r T × WarmNode r T → ℝ) :
    CompressedNode G r T × CompressedNode G r T → ℝ
  | (.inl v, .inr (.inl e)) => g0 (.inl v, .inr (.inl e))
  | _ => 0

theorem sum3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (c : β → γ → ℝ)
    (F : β → γ → α → ℝ) :
    ∑ u, ∑ e, ∑ f, c e f * F e f u = ∑ e, ∑ f, c e f * ∑ u, F e f u := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem dir_back [DecidableEq (WarmNode r T)] [DecidableEq (CompressedNode G r T)]
    (hT : TF G r T) (q : Fin m → ℝ) (g0 : WarmNode r T × WarmNode r T → ℝ)
    (hg0 : FeasibleFlow (warmNetwork G r T q) g0) :
    ∃ g, FeasibleFlow (compressedNetwork G r T q) g ∧
      compressedProjection G r T g = warmProjection G r T g0 := by
  obtain ⟨⟨hnn, hoff, hbal⟩, hcap⟩ := hg0
  have woff : ∀ a, ¬ warmAdj G r T a.1 a.2 → g0 a = 0 :=
    fun a ha => hoff a (by rw [w_arcs]; exact ha)
  have wbal : ∀ x, (∑ u, g0 (u, x)) - ∑ w, g0 (x, w) = ((warmNetwork G r T q).demand x : ℝ) := by
    intro x; rw [← bal_eq _ rfl rfl g0 hoff x]; exact hbal x
  have hpath : ∀ (e : Fin m) (f : {f // f ∈ T}), ∃ l : List (CompressedNode G r T),
      (∀ x ∈ l, ∃ p, x = .inr (.inr p)) ∧ ((.inr (.inl e)) :: l).IsChain (compressedAdj G r T) ∧
      (g0 (.inr (.inl e), .inr (.inr f)) ≠ 0 →
        ((.inr (.inl e)) :: l).getLast (by simp) = .inr (.inr (leafOf hT f))) := by
    intro e f
    by_cases hv : e ∈ G.arcs ∧ f.val ∈ pathEdges G T e
    · obtain ⟨l, h1, h2, h3⟩ := path_exists hT hv.1 f hv.2
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨[], by simp, by simp, fun hne => absurd (woff _ (by simpa [warmAdj] using hv)) hne⟩
  choose P hP1 hP2 hP3 using hpath
  let gc : CompressedNode G r T × CompressedNode G r T → ℝ := fun a =>
    gsB G g0 a + ∑ e : Fin m, ∑ f : {f // f ∈ T},
      g0 (.inr (.inl e), .inr (.inr f)) * pathFlow (.inr (.inl e) :: P e f) a.1 a.2
  have gsoff : ∀ a, ¬ compressedAdj G r T a.1 a.2 → gsB G g0 a = 0 := by
    rintro ⟨u | u | u, w | w | w⟩ ha <;> simp only [gsB]
    exact woff _ (by simpa [warmAdj, compressedAdj] using ha)
  have gsnn : ∀ a, 0 ≤ gsB G g0 a := by
    rintro ⟨u | u | u, w | w | w⟩ <;> simp only [gsB, le_refl]
    exact hnn _
  have pfoff : ∀ (e : Fin m) (f : {f // f ∈ T}) (a : CompressedNode G r T × CompressedNode G r T), ¬ compressedAdj G r T a.1 a.2 → pathFlow (.inr (.inl e) :: P e f) a.1 a.2 = 0 := by
    intro e f a ha
    by_contra hne
    exact ha (pathFlow_supp _ _ (hP2 e f) a.1 a.2 hne).1
  have gcoff : ∀ a, ¬ compressedAdj G r T a.1 a.2 → gc a = 0 := by
    intro a ha
    simp only [gc, gsoff a ha, pfoff _ _ a ha, mul_zero, Finset.sum_const_zero, add_zero]
  have hkey : ∀ (x : CompressedNode G r T) (e : Fin m) (f : {f // f ∈ T}), g0 (.inr (.inl e), .inr (.inr f)) *
      ((∑ u, pathFlow (.inr (.inl e) :: P e f) u x) - ∑ w, pathFlow (.inr (.inl e) :: P e f) x w) =
      g0 (.inr (.inl e), .inr (.inr f)) *
        ((if x = .inr (.inr (leafOf hT f)) then 1 else 0) - (if x = .inr (.inl e) then 1 else 0)) := by
    intro x e f
    rw [pathFlow_bal]
    by_cases h0 : g0 (.inr (.inl e), .inr (.inr f)) = 0
    · simp [h0]
    · rw [hP3 e f h0]
  have hsplit : ∀ x : CompressedNode G r T, (∑ u, gc (u, x)) - ∑ w, gc (x, w) =
      ((∑ u, gsB G g0 (u, x)) - ∑ w, gsB G g0 (x, w)) +
      ∑ e, ∑ f, g0 (.inr (.inl e), .inr (.inr f)) *
        ((if x = .inr (.inr (leafOf hT f)) then 1 else 0) - (if x = .inr (.inl e) then 1 else 0)) := by
    intro x
    simp only [gc, Finset.sum_add_distrib]
    rw [sum3 (fun e f => g0 (.inr (.inl e), .inr (.inr f))) (fun e f u => pathFlow (.inr (.inl e) :: P e f) u x),
      sum3 (fun e f => g0 (.inr (.inl e), .inr (.inr f))) (fun e f w => pathFlow (.inr (.inl e) :: P e f) x w)]
    rw [← Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => hkey x e f))]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨gc, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro a
    exact add_nonneg (gsnn a) (Finset.sum_nonneg (fun e _ => Finset.sum_nonneg
      (fun f _ => mul_nonneg (hnn _) (pathFlow_nonneg _ _ _))))
  · intro a ha
    exact gcoff a (by rwa [c_arcs] at ha)
  · intro x
    rw [bal_eq _ rfl rfl gc (fun a ha => gcoff a (by rwa [c_arcs] at ha)) x, hsplit x]
    rcases x with v | e0 | p
    · 
      have h1 : ∑ u, gsB G g0 (u, .inl v) = 0 := by
        apply Finset.sum_eq_zero; intro u _; rcases u with u | u | u <;> rfl
      have h2 : ∑ w, gsB G g0 (.inl v, w) = ∑ e, g0 (.inl v, .inr (.inl e)) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [gsB]
      have h3 := wbal (.inl v)
      rw [ws_in_inl g0 woff, ws_out_inl g0 woff] at h3
      rw [h1, h2]
      simp only [reduceCtorEq, if_false, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
      rw [show ((compressedNetwork G r T q).demand (.inl v) : ℝ) = -1 from by simp [compressedNetwork]]
      rw [show ((warmNetwork G r T q).demand (.inl v) : ℝ) = -1 from by simp [warmNetwork]] at h3
      linarith
    · 
      have h1 : ∑ u, gsB G g0 (u, .inr (.inl e0)) = ∑ v, g0 (.inl v, .inr (.inl e0)) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [gsB]
      have h2 : ∑ w, gsB G g0 (.inr (.inl e0), w) = 0 := by
        apply Finset.sum_eq_zero; intro u _; rcases u with u | u | u <;> rfl
      have h3 := wbal (.inr (.inl e0))
      rw [ws_in_y g0 woff, ws_out_y g0 woff] at h3
      rw [h1, h2]
      have h4 : ∑ e, ∑ f, g0 (.inr (.inl e), .inr (.inr f)) *
          ((if (Sum.inr (Sum.inl e0) : CompressedNode G r T) = .inr (.inr (leafOf hT f)) then (1:ℝ) else 0) -
            (if (Sum.inr (Sum.inl e0) : CompressedNode G r T) = .inr (.inl e) then 1 else 0)) =
          -∑ f, g0 (.inr (.inl e0), .inr (.inr f)) := by
        rw [Finset.sum_eq_single e0]
        · simp
        · intro b _ hb
          apply Finset.sum_eq_zero; intro f _
          simp [Ne.symm hb]
        · simp
      rw [h4]
      rw [show ((compressedNetwork G r T q).demand (.inr (.inl e0)) : ℝ) = 0 from by simp [compressedNetwork]]
      rw [show ((warmNetwork G r T q).demand (.inr (.inl e0)) : ℝ) = 0 from by simp [warmNetwork]] at h3
      linarith
    · 
      have h1 : ∑ u, gsB G g0 (u, .inr (.inr p)) = 0 := by
        apply Finset.sum_eq_zero; intro u _; rcases u with u | u | u <;> rfl
      have h2 : ∑ w, gsB G g0 (.inr (.inr p), w) = 0 := by
        apply Finset.sum_eq_zero; intro u _; rcases u with u | u | u <;> rfl
      rw [h1, h2, sub_self, zero_add]
      simp only [reduceCtorEq, if_false, sub_zero, Sum.inr.injEq]
      rw [show ((compressedNetwork G r T q).demand (.inr (.inr p)) : ℝ) =
        if p.val.2.2.1 = p.val.2.1 + 1 then 1 else 0 from by simp [compressedNetwork]]
      by_cases hp : Leaf p
      · obtain ⟨f0, rfl⟩ := leaf_is_leafOf hT hp
        have hp' := hp; simp only [Leaf] at hp'; rw [if_pos hp']
        have h3 := wbal (.inr (.inr f0))
        rw [ws_in_t g0 woff, ws_out_t g0 woff] at h3
        rw [show ((warmNetwork G r T q).demand (.inr (.inr f0)) : ℝ) = 1 from by simp [warmNetwork]] at h3
        have h5 : ∀ e, ∑ f, g0 (.inr (.inl e), .inr (.inr f)) *
            (if leafOf hT f0 = leafOf hT f then (1:ℝ) else 0) = g0 (.inr (.inl e), .inr (.inr f0)) := by
          intro e
          rw [Finset.sum_eq_single f0]
          · simp
          · intro b _ hb
            rw [if_neg (fun h => hb ((leafOf_inj hT) h.symm)), mul_zero]
          · simp
        rw [Finset.sum_congr rfl (fun e _ => h5 e)]
        linarith
      · have hp' := hp; simp only [Leaf] at hp'; rw [if_neg hp']
        apply Finset.sum_eq_zero; intro e _
        apply Finset.sum_eq_zero; intro f _
        rw [if_neg (fun (h : p = leafOf hT f) => hp (by rw [h]; exact (leafOf_spec hT f).1)), mul_zero]
  · intro a ha
    rw [c_arcs] at ha
    rcases a with ⟨u | u | u, w | w | w⟩ <;> try exact le_top
    simp only [compressedAdj] at ha
    have hw : (Sum.inl u, Sum.inr (Sum.inl w)) ∈ (warmNetwork G r T q).graph.arcs := by
      rw [w_arcs]; simpa [warmAdj] using ha
    have := hcap _ hw
    have hpf : ∀ e f, pathFlow (.inr (.inl e) :: P e f) (Sum.inl u) (Sum.inr (Sum.inl w)) = 0 := by
      intro e f
      by_contra hne
      have hm := (pathFlow_supp _ _ (hP2 e f) _ _ hne).2
      rcases List.mem_cons.1 hm with h | h
      · cases h
      · obtain ⟨p, hp⟩ := hP1 e f _ h; cases hp
    simp only [gc, hpf, mul_zero, Finset.sum_const_zero, add_zero, gsB]
    exact this
  · funext e
    unfold compressedProjection warmProjection
    split_ifs with hh
    · have hpf : ∀ e' f, pathFlow (.inr (.inl e') :: P e' f) (Sum.inl ⟨G.head e, hh⟩)
          (Sum.inr (Sum.inl e)) = 0 := by
        intro e' f
        by_contra hne
        have hm := (pathFlow_supp _ _ (hP2 e' f) _ _ hne).2
        rcases List.mem_cons.1 hm with h | h
        · cases h
        · obtain ⟨p, hp⟩ := hP1 e' f _ h; cases hp
      simp only [gc, hpf, mul_zero, Finset.sum_const_zero, add_zero, gsB]
    · rfl

def IsInt (x : CompressedNode G r T) : Prop := ∃ p, x = .inr (.inr p) ∧ ¬ Leaf p

noncomputable def gwF (G : Graph n m) (gc : CompressedNode G r T × CompressedNode G r T → ℝ)
    (g' : CompressedNode G r T → CompressedNode G r T → ℝ) (lf : {f // f ∈ T} → SegmentNode G r T) :
    WarmNode r T × WarmNode r T → ℝ
  | (.inl v, .inr (.inl e)) => gc (.inl v, .inr (.inl e))
  | (.inr (.inl e), .inr (.inr f)) => g' (.inr (.inl e)) (.inr (.inr (lf f)))
  | _ => 0

theorem dir_fwd [DecidableEq (WarmNode r T)] [DecidableEq (CompressedNode G r T)]
    (hT : TF G r T) (q : Fin m → ℝ) (gc : CompressedNode G r T × CompressedNode G r T → ℝ)
    (hgc : FeasibleFlow (compressedNetwork G r T q) gc) :
    ∃ g, FeasibleFlow (warmNetwork G r T q) g ∧
      warmProjection G r T g = compressedProjection G r T gc := by
  obtain ⟨⟨hnn, hoff, hbal⟩, hcap⟩ := hgc
  have coff : ∀ a, ¬ compressedAdj G r T a.1 a.2 → gc a = 0 :=
    fun a ha => hoff a (by rw [c_arcs]; exact ha)
  have cbal : ∀ x, (∑ u, gc (u, x)) - ∑ w, gc (x, w) = ((compressedNetwork G r T q).demand x : ℝ) := by
    intro x; rw [← bal_eq _ rfl rfl gc hoff x]; exact hbal x
  classical
  let I : Finset (CompressedNode G r T) := Finset.univ.filter (fun x => IsInt x)
  have hI : ∀ x, x ∈ I ↔ IsInt x := by intro x; simp [I]
  have hcons : ∀ v ∈ I, ∑ u, gc (u, v) = ∑ w, gc (v, w) := by
    intro v hv
    obtain ⟨p, rfl, hp⟩ := (hI v).1 hv
    have := cbal (.inr (.inr p))
    have hd : ((compressedNetwork G r T q).demand (.inr (.inr p)) : ℝ) = 0 := by
      simp only [Leaf] at hp; simp [compressedNetwork, hp]
    linarith
  obtain ⟨g', h0, hsupp, hin, hout, hkeep⟩ := elim (compressedAdj G r T) cacyc
    (fun u w => gc (u, w)) (fun u w => hnn _)
    (fun u w h => by by_contra hc; exact h (coff (u, w) hc)) I hcons
  have notI_inl : ∀ v, (.inl v : CompressedNode G r T) ∉ I := by
    intro v h; obtain ⟨p, hp, _⟩ := (hI _).1 h; cases hp
  have notI_y : ∀ e, (.inr (.inl e) : CompressedNode G r T) ∉ I := by
    intro v h; obtain ⟨p, hp, _⟩ := (hI _).1 h; cases hp
  have notI_leaf : ∀ f, (.inr (.inr (leafOf hT f)) : CompressedNode G r T) ∉ I := by
    intro f h; obtain ⟨p, hp, hnl⟩ := (hI _).1 h
    simp only [Sum.inr.injEq] at hp; subst hp; exact hnl (leafOf_spec hT f).1
  let gw := gwF G gc g' (leafOf hT)
  have gwoff : ∀ a, ¬ warmAdj G r T a.1 a.2 → gw a = 0 := by
    rintro ⟨u | u | u, w | w | w⟩ ha <;> simp only [gw, gwF]
    · exact coff _ (by simpa [compressedAdj, warmAdj] using ha)
    · by_contra hne
      have := reach_leaf hT (hsupp _ _ hne).2.2
      exact ha (by simpa [warmAdj] using this)
  have hY : ∀ e, ∑ w, g' (.inr (.inl e)) w = ∑ f, g' (.inr (.inl e)) (.inr (.inr (leafOf hT f))) := by
    intro e
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have z1 : ∀ x, g' (.inr (.inl e)) (.inl x) = 0 := by
      intro x; by_contra hne
      obtain ⟨q', hq', _⟩ := reach_y (hsupp _ _ hne).2.2; cases hq'
    have z2 : ∀ x, g' (.inr (.inl e)) (.inr (.inl x)) = 0 := by
      intro x; by_contra hne
      obtain ⟨q', hq', _⟩ := reach_y (hsupp _ _ hne).2.2; cases hq'
    simp only [z1, z2, Finset.sum_const_zero, zero_add]
    symm
    apply Finset.sum_of_injOn (leafOf hT) (leafOf_inj hT).injOn (fun _ _ => Finset.mem_univ _)
    · intro p _ hp
      by_cases hl : Leaf p
      · obtain ⟨f, rfl⟩ := leaf_is_leafOf hT hl
        exact absurd ⟨f, Finset.mem_univ _, rfl⟩ hp
      · by_contra hne
        exact (hsupp _ _ hne).2.1 ((hI _).2 ⟨p, rfl, hl⟩)
    · intro f _; rfl
  have hL : ∀ f, ∑ u, g' u (.inr (.inr (leafOf hT f))) =
      ∑ e, g' (.inr (.inl e)) (.inr (.inr (leafOf hT f))) := by
    intro f
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have z1 : ∀ x, g' (.inl x) (.inr (.inr (leafOf hT f))) = 0 := by
      intro x
      rw [hkeep _ _ (notI_inl x) (fun y hy => by
        obtain ⟨p, rfl, _⟩ := (hI _).1 hy; simp [compressedAdj])]
      exact coff _ (by simp [compressedAdj])
    have z3 : ∀ p, g' (.inr (.inr p)) (.inr (.inr (leafOf hT f))) = 0 := by
      intro p; by_contra hne
      obtain ⟨hpI, -, htg⟩ := hsupp _ _ hne
      have hl : Leaf p := by
        by_contra hl; exact hpI ((hI _).2 ⟨p, rfl, hl⟩)
      obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 htg
      exact leaf_noout hl b hb
    simp only [z1, z3, Finset.sum_const_zero, zero_add, add_zero]
  refine ⟨gw, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨u | u | u, w | w | w⟩ <;> simp only [gw, gwF, le_refl]
    · exact hnn _
    · exact h0 _ _
  · intro a ha; exact gwoff a (by rwa [w_arcs] at ha)
  · intro x
    rw [bal_eq _ rfl rfl gw (fun a ha => gwoff a (by rwa [w_arcs] at ha)) x]
    rcases x with v | e0 | f0
    · rw [ws_in_inl gw gwoff, ws_out_inl gw gwoff]
      have h3 := cbal (.inl v)
      rw [cs_in_inl gc coff, cs_out_inl gc coff] at h3
      rw [show ((compressedNetwork G r T q).demand (.inl v) : ℝ) = -1 from by simp [compressedNetwork]] at h3
      rw [show ((warmNetwork G r T q).demand (.inl v) : ℝ) = -1 from by simp [warmNetwork]]
      simp only [gw, gwF]
      linarith
    · rw [ws_in_y gw gwoff, ws_out_y gw gwoff]
      have h3 := cbal (.inr (.inl e0))
      rw [cs_in_y gc coff, ← hout _ (notI_y e0), hY e0] at h3
      rw [show ((compressedNetwork G r T q).demand (.inr (.inl e0)) : ℝ) = 0 from by simp [compressedNetwork]] at h3
      rw [show ((warmNetwork G r T q).demand (.inr (.inl e0)) : ℝ) = 0 from by simp [warmNetwork]]
      simp only [gw, gwF]
      linarith
    · rw [ws_in_t gw gwoff, ws_out_t gw gwoff]
      have h3 := cbal (.inr (.inr (leafOf hT f0)))
      have hz : ∑ w, gc (.inr (.inr (leafOf hT f0)), w) = 0 :=
        Finset.sum_eq_zero (fun w _ => coff _ (leaf_noout (leafOf_spec hT f0).1 w))
      rw [hz, ← hin _ (notI_leaf f0), hL f0] at h3
      have hl := (leafOf_spec hT f0).1
      simp only [Leaf] at hl
      rw [show ((compressedNetwork G r T q).demand (.inr (.inr (leafOf hT f0))) : ℝ) = 1 from by
        simp [compressedNetwork, hl]] at h3
      rw [show ((warmNetwork G r T q).demand (.inr (.inr f0)) : ℝ) = 1 from by simp [warmNetwork]]
      simp only [gw, gwF]
      linarith
  · intro a ha
    rw [w_arcs] at ha
    rcases a with ⟨u | u | u, w | w | w⟩ <;> try exact le_top
    have hc : (Sum.inl u, Sum.inr (Sum.inl w)) ∈ (compressedNetwork G r T q).graph.arcs := by
      rw [c_arcs]; simpa [warmAdj, compressedAdj] using ha
    exact hcap _ hc
  · funext e
    unfold compressedProjection warmProjection
    split_ifs <;> rfl

end Dirs

open Classical in
theorem main_l43 {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e) (h : Fin m → ℝ) :
    (∃ g, FeasibleFlow (compressedNetwork G r T q) g ∧ compressedProjection G r T g = h) ↔
      (∃ g, FeasibleFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = h) := by
  have hT' := tf_of hT
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨g', hg', hp⟩ := dir_fwd hT' q g hg
    exact ⟨g', hg', hp⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨g', hg', hp⟩ := dir_back hT' q g hg
    exact ⟨g', hg', hp⟩

end L43

namespace L43
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem chain_trans {α : Type} {R : α → α → Prop} : ∀ (l : List α) (a : α),
    (a :: l).IsChain R → l ≠ [] → Relation.TransGen R a ((a :: l).getLast (by simp))
  | [], _, _, hl => absurd rfl hl
  | b :: l, a, h, _ => by
    rw [List.isChain_cons_cons] at h
    by_cases hl : l = []
    · subst hl; simpa using Relation.TransGen.single h.1
    · rw [List.getLast_cons_cons]
      exact Relation.TransGen.head h.1 (chain_trans l b h.2 hl)

theorem reach_iff {n m : ℕ} {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (hT : IsTree G r T)
    (e : Fin m) (p : SegmentNode G r T) (hleaf : p.val.2.2.1 = p.val.2.1 + 1) (f : Fin m)
    (hf : ∃ hi : p.val.2.1 < (pieceEdges G r T p.val.1).length,
      (pieceEdges G r T p.val.1)[p.val.2.1] = f) :
    Relation.TransGen (compressedAdj G r T) (.inr (.inl e)) (.inr (.inr p)) ↔
      e ∈ G.arcs ∧ f ∈ pathEdges G T e := by
  have h := tf_of hT
  obtain ⟨hi, hfi⟩ := hf
  have hfT : f ∈ T := piece_sub (G := G) (r := r) (T := T) _ _ (hfi ▸ List.getElem_mem hi)
  have hp : p = leafOf h ⟨f, hfT⟩ :=
    leaf_unique h hleaf (leafOf_spec h _).1 ⟨hi, hfi⟩ (leafOf_spec h _).2
  subst hp
  constructor
  · intro hr; exact reach_leaf h hr
  · rintro ⟨he, hpe⟩
    obtain ⟨l, h1, h2, h3⟩ := path_exists h he ⟨f, hfT⟩ hpe
    have hl : l ≠ [] := by
      rintro rfl
      simp at h3
    rw [← h3]
    exact chain_trans l _ h2 hl

end L43

open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (e : Fin m) (p : SegmentNode G r T) (hleaf : p.val.2.2.1 = p.val.2.1 + 1) (f : Fin m)
    (hf : ∃ hi : p.val.2.1 < (pieceEdges G r T p.val.1).length,
      (pieceEdges G r T p.val.1)[p.val.2.1] = f) :
    Relation.TransGen (compressedAdj G r T) (.inr (.inl e)) (.inr (.inr p)) ↔
      e ∈ G.arcs ∧ f ∈ pathEdges G T e :=
  L43.reach_iff hT e p hleaf f hf
