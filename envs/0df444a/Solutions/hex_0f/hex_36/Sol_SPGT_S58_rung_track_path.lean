-- Prove2me | solution 1 for SPGT.S58.rung_track_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:19:15.554378+00:00
-- url     : https://prove2.me/submissions/d465abe6-cb80-43d8-9f7b-fa0b7c1726e4

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58gTr

theorem idx_inj {V : Type*} {l : List V} (hnd : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : l[i] = l[j]) : i = j := (hnd.getElem_inj_iff).mp h

theorem ip_append {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V} (h1 : IsInducedPath G l₁)
    (h2 : IsInducedPath G l₂) (hd : ∀ x ∈ l₁, x ∉ l₂)
    (hadj : ∀ x ∈ l₁, ∀ y ∈ l₂, G.Adj x y ↔ (l₁.getLast? = some x ∧ l₂.head? = some y)) :
    IsInducedPath G (l₁ ++ l₂) := by
  have hp1 : 0 < l₁.length := List.length_pos_iff.mpr h1.1
  have hp2 : 0 < l₂.length := List.length_pos_iff.mpr h2.1
  refine ⟨by simp [h1.1], ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨h1.2.1, h2.2.1, fun x hx y hy e => hd x hx (e ▸ hy)⟩
  · have key : ∀ i j (hi : i < l₁.length) (hj : j < l₂.length),
        G.Adj l₁[i] l₂[j] ↔ (i + 1 = l₁.length ∧ j = 0) := by
      intro i j hi hj
      rw [hadj _ (List.getElem_mem hi) _ (List.getElem_mem hj), List.getLast?_eq_getElem?,
        List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : l₁.length - 1 < l₁.length),
        List.getElem?_eq_getElem hp2, Option.some_inj, Option.some_inj]
      constructor
      · rintro ⟨e1, e2⟩
        have := idx_inj h1.2.1 (by omega) hi e1
        have := idx_inj h2.2.1 hp2 hj e2
        omega
      · rintro ⟨e1, e2⟩
        subst e2
        refine ⟨?_, rfl⟩
        congr 1; omega
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 l₁.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 l₁.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact h1.2.2 ⟨i, hil⟩ ⟨j, hjl⟩
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ _ hil (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ _ hjl (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      have := h2.2.2 ⟨i - l₁.length, by omega⟩ ⟨j - l₁.length, by omega⟩
      simp only [List.get_eq_getElem] at this
      rw [this]; omega

theorem chain_zip {α : Type*} (R : α → α → Prop) : ∀ l : List α, l.IsChain R → ∀ x ∈ l.zip l.tail, R x.1 x.2
  | [], _, x, hx => by simp at hx
  | [_], _, x, hx => by simp at hx
  | a :: b :: t, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact chain_zip R (b :: t) h.2 x hx

end S58gTr

open S58gTr

theorem solution {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (hR : IsAppearance J G R) (T : List W) (h2 : 2 ≤ T.length) (hnd : T.Nodup)
    (hch : T.IsChain J.Adj) :
    IsInducedPath G ((T.zip T.tail).flatMap (fun e => R e.1 e.2)) := by
  induction T with
  | nil => simp at h2
  | cons a T ih =>
    rcases T with _ | ⟨b, t⟩
    · simp at h2
    rw [List.isChain_cons_cons] at hch
    have hab : J.Adj a b := hch.1
    rcases t with _ | ⟨c, t'⟩
    · simpa using (hR.1 a b hab).1
    · have hnd' : (b :: c :: t').Nodup := (List.nodup_cons.mp hnd).2
      have ha : a ∉ b :: c :: t' := (List.nodup_cons.mp hnd).1
      have hb : b ∉ c :: t' := (List.nodup_cons.mp hnd').1
      have hIH := ih (by simp) hnd' hch.2
      have hbc : J.Adj b c := (List.isChain_cons_cons.mp hch.2).1
      have hsplit : ((a :: b :: c :: t').zip (a :: b :: c :: t').tail).flatMap (fun e => R e.1 e.2)
          = R a b ++ ((b :: c :: t').zip (b :: c :: t').tail).flatMap (fun e => R e.1 e.2) := by
        simp
      rw [hsplit]
      set rest := ((b :: c :: t').zip (b :: c :: t').tail).flatMap (fun e => R e.1 e.2) with hrest
      have hrest' : rest = R b c ++ ((c :: t').zip (c :: t').tail).flatMap (fun e => R e.1 e.2) := by
        simp [hrest]
      have hedge : ∀ e ∈ (b :: c :: t').zip (b :: c :: t').tail, J.Adj e.1 e.2 :=
        chain_zip J.Adj _ hch.2
      -- every later edge avoids a, and edges other than bc avoid a and b
      have hmemR : ∀ z ∈ rest, ∃ e ∈ (b :: c :: t').zip (b :: c :: t').tail, z ∈ R e.1 e.2 := by
        intro z hz; rw [List.mem_flatMap] at hz; exact hz
      have hne_ab : ∀ e ∈ (b :: c :: t').zip (b :: c :: t').tail, s(a, b) ≠ s(e.1, e.2) := by
        intro e he heq
        have h1 : e.1 ∈ b :: c :: t' := List.of_mem_zip he |>.1
        have h2' : e.2 ∈ (b :: c :: t').tail := List.of_mem_zip he |>.2
        rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨h, -⟩
        · exact ha (by rw [h]; exact h1)
        · exact ha (by rw [h]; exact List.mem_of_mem_tail h2')
      have hcases : ∀ e ∈ (b :: c :: t').zip (b :: c :: t').tail, e = (b, c) ∨
          (e.1 ∈ c :: t' ∧ e.2 ∈ c :: t') := by
        intro e he
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
        rcases he with rfl | he
        · left; rfl
        · right
          exact ⟨(List.of_mem_zip he).1, List.mem_of_mem_tail (List.of_mem_zip he).2⟩
      have hhead : rest.head? = (R b c).head? := by
        rw [hrest']
        obtain ⟨hne, -⟩ := (hR.1 b c hbc).1
        cases hl : R b c with
        | nil => exact absurd hl hne
        | cons x l => simp
      refine ip_append (hR.1 a b hab).1 hIH ?_ ?_
      · intro x hx hx'
        obtain ⟨e, he, hxe⟩ := hmemR x hx'
        exact hR.2.1 a b e.1 e.2 hab (hedge e he) (hne_ab e he) x hx hxe
      · intro x hx z hz
        obtain ⟨e, he, hze⟩ := hmemR z hz
        rcases hcases e he with rfl | ⟨he1, he2⟩
        · -- shared end b
          have hac : a ≠ c := fun h => ha (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self))
          have hxba : x ∈ R b a := by rw [(hR.1 a b hab).2]; exact List.mem_reverse.mpr hx
          rw [hR.2.2.2.1 b a c hab.symm hbc hac x hxba z hze, hhead, (hR.1 a b hab).2,
            List.head?_reverse]
        · -- disjoint edges
          have hea : e.1 ≠ a := fun h => ha (h ▸ List.mem_cons_of_mem _ he1)
          have heb : e.1 ≠ b := fun h => hb (h ▸ he1)
          have hea' : e.2 ≠ a := fun h => ha (h ▸ List.mem_cons_of_mem _ he2)
          have heb' : e.2 ≠ b := fun h => hb (h ▸ he2)
          have hno := hR.2.2.1 a b e.1 e.2 hab (hedge e he) hea.symm hea'.symm heb.symm heb'.symm x hx z hze
          simp only [hno, false_iff, not_and]
          intro _ hz'
          rw [hhead] at hz'
          have hzbc : z ∈ R b c := List.mem_of_head? hz'
          have hne : s(b, c) ≠ s(e.1, e.2) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨h, -⟩
            · exact heb h.symm
            · exact heb' h.symm
          exact hR.2.1 b c e.1 e.2 hbc (hedge e he) hne z hzbc hze
