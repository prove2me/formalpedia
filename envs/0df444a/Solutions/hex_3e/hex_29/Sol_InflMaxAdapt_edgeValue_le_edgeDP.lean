-- Prove2me | solution 1 for InflMaxAdapt.edgeValue_le_edgeDP
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:20:36.172496+00:00
-- url     : https://prove2.me/submissions/83f3a4be-684c-4186-afc9-9f823a7b1af4

import Mathlib
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern
import Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP
import Definitions.hex_98.hex_33.Def_InflMaxAdapt_arcValue
import Definitions.hex_1d.hex_be.Def_InflMaxAdapt_edgeValue
import Definitions.hex_7a.hex_e8.Def_InflMaxAdapt_Policy_IsMeasurable

open MeasureTheory

namespace IMAValDP
open InflMaxAdapt InflMaxAdapt.FinBern

set_option linter.unusedSectionVars false

section Pol
variable {V Ω : Type} [DecidableEq V]

/-- The continuation of a policy after the first observation `o`. -/
def tail {m : ℕ} (π : Policy V (m + 1) Ω) (o : Finset V) : Policy V m Ω :=
  ⟨fun i ω h => π.rule i.succ ω (fun j => if hj : j.val = 0 then o else
    h ⟨j.val - 1, by have := j.isLt; simp only [Fin.val_succ] at this; omega⟩)⟩

theorem run_zero_indep {m : ℕ} (π : Policy V (m + 1) Ω) (ω : Ω) (C C' : V → Finset V) :
    π.run ω C 0 = π.run ω C' 0 := by
  rw [Policy.run_eq, Policy.run_eq]
  congr 1
  funext j
  exact absurd j.isLt (by simp)

theorem run_succ {m : ℕ} (π : Policy V (m + 1) Ω) (ω : Ω) (C : V → Finset V) :
    ∀ (n : ℕ) (i : Fin m), i.val = n →
      π.run ω C i.succ = (tail π (C (π.run ω C 0))).run ω C i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    rw [Policy.run_eq, Policy.run_eq (tail π _)]
    show π.rule i.succ ω _ = π.rule i.succ ω _
    congr 1
    funext j
    rcases j with ⟨j, hj⟩
    rcases j with _ | j
    · simp only [dite_true]
      congr 2
    · have hj' : j < i.val := by simp only [Fin.val_succ] at hj; omega
      simp only [Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
      congr 1
      have := ih j (by omega) ⟨j, lt_trans hj' i.isLt⟩ rfl
      rw [← this]
      rfl

theorem seeds_succ {m : ℕ} (π : Policy V (m + 1) Ω) (ω : Ω) (C : V → Finset V) :
    π.seeds ω C = insert (π.run ω C 0) ((tail π (C (π.run ω C 0))).seeds ω C) := by
  ext x
  simp only [Policy.seeds, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  rw [Fin.exists_fin_succ]
  constructor
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨i, by rw [← run_succ π ω C _ i rfl]; exact h⟩
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨i, by rw [run_succ π ω C _ i rfl]; exact h⟩

end Pol

section Core
variable {ι V Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The dynamic-programming bound for deterministic (fixed-`ω`) adaptive policies, abstracted over
the percolation model. -/
theorem core (r : ι → ℝ) (cl : Finset ι → V → Finset V) (R : Finset V → Finset ι)
    (New : Finset ι → Finset V → V → Finset V) (Closed : Finset ι → Finset V → Prop)
    (DP : ℕ → Finset V → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hR_mono : ∀ W W', W ⊆ W' → R W ⊆ R W')
    (hClosed_union : ∀ B W v, Closed B W → Closed B (W ∪ cl B v))
    (hNew : ∀ B W v, Closed B W → W ∪ cl B v = W ∪ New B W v)
    (hNew_dep : ∀ B B' W v, B \ R W = B' \ R W → New B W v = New B' W v)
    (hcl_dep : ∀ B B' v, B ∩ R (cl B v) = B' ∩ R (cl B v) → cl B' v = cl B v)
    (hClosed_dep : ∀ B B' W, B ∩ R W = B' ∩ R W → Closed B W → Closed B' W)
    (hDP0 : ∀ W, DP 0 W = W.card)
    (hDP : ∀ m W v, ∑ A, pw r A * DP m (W ∪ New A W v) ≤ DP (m + 1) W) :
    ∀ (m : ℕ) (π : Policy V m Ω) (ω : Ω) (W : Finset V) (A0 : Finset ι), Closed A0 W →
      ∑ A, pw r A * ((W ∪ (π.seeds ω (cl (splice (R W) A0 A))).biUnion
          (cl (splice (R W) A0 A))).card : ℝ) ≤ DP m W := by
  intro m
  induction m with
  | zero =>
    intro π ω W A0 _
    have hs : ∀ C, π.seeds ω C = ∅ := fun C => by simp [Policy.seeds]
    simp only [hs, Finset.biUnion_empty, Finset.union_empty, hDP0]
    rw [← Finset.sum_mul, sum_pw, one_mul]
  | succ m ih =>
    intro π ω W A0 hW
    obtain ⟨v, hv⟩ : ∃ v, ∀ C, π.run ω C 0 = v :=
      ⟨π.run ω (fun _ => ∅) 0, fun C => run_zero_indep π ω C _⟩
    obtain ⟨A', hA'⟩ : ∃ f : Finset ι → Finset ι, ∀ A, f A = splice (R W) A0 A :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : Finset ι → Finset ι, ∀ A, S A = R (W ∪ cl (A' A) v) :=
      ⟨_, fun _ => rfl⟩
    have hRS : ∀ A, R W ⊆ S A := fun A => (hS A) ▸ hR_mono _ _ Finset.subset_union_left
    have hclS : ∀ A, R (cl (A' A) v) ⊆ S A :=
      fun A => (hS A) ▸ hR_mono _ _ Finset.subset_union_right
    have hagree : ∀ A Â, A ∩ S A = Â ∩ S A → A' Â ∩ S A = A' A ∩ S A := by
      intro A Â h
      ext i
      have h1 := Finset.ext_iff.mp h i
      have h2 := @hRS A i
      simp only [hA', splice, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at h1 h2 ⊢
      tauto
    have hcl : ∀ A Â, A ∩ S A = Â ∩ S A → cl (A' Â) v = cl (A' A) v := by
      intro A Â h
      apply hcl_dep
      have h3 := hagree A Â h
      ext i
      have h4 := Finset.ext_iff.mp h3 i
      have h5 := @hclS A i
      simp only [Finset.mem_inter] at h4 ⊢
      tauto
    have hstop : IsStopping S := by
      intro A Â h
      rw [hS, hS, hcl A Â h]
    obtain ⟨F, hF⟩ : ∃ F : Finset ι → Finset ι → ℝ, ∀ A X, F A X =
        (((W ∪ cl (A' A) v) ∪ ((tail π (cl (A' A) v)).seeds ω
          (cl (splice (S A) (A' A) X))).biUnion (cl (splice (S A) (A' A) X))).card : ℝ) :=
      ⟨_, fun _ _ => rfl⟩
    have hFA : ∀ A, ((W ∪ (π.seeds ω (cl (splice (R W) A0 A))).biUnion
        (cl (splice (R W) A0 A))).card : ℝ) = F A A := by
      intro A
      rw [hF, ← hA']
      have hsp : splice (S A) (A' A) A = A' A := by
        ext i
        have := @hRS A i
        simp only [hA', splice, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at this ⊢
        tauto
      rw [hsp, seeds_succ, hv, Finset.biUnion_insert, Finset.union_assoc]
    have h1 : ∀ A Â X, A ∩ S A = Â ∩ S A → F Â X = F A X := by
      intro A Â X h
      have hS' : S Â = S A := hstop A Â h
      have hsp : splice (S A) (A' Â) X = splice (S A) (A' A) X := by
        unfold splice; rw [hagree A Â h]
      rw [hF, hF, hS', hsp, hcl A Â h]
    have h2 : ∀ A X X', X \ S A = X' \ S A → F A X = F A X' := by
      intro A X X' h
      have hsp : splice (S A) (A' A) X = splice (S A) (A' A) X' := by
        unfold splice; rw [h]
      rw [hF, hF, hsp]
    have hres := resample (r := r) hstop F h1 h2
    calc ∑ A, pw r A * ((W ∪ (π.seeds ω (cl (splice (R W) A0 A))).biUnion
          (cl (splice (R W) A0 A))).card : ℝ)
        = ∑ A, pw r A * F A A := Finset.sum_congr rfl fun A _ => by rw [hFA]
      _ = ∑ A, pw r A * ∑ B, pw r B * F A B := hres
      _ ≤ ∑ A, pw r A * DP m (W ∪ New A W v) := by
          apply Finset.sum_le_sum
          intro A _
          apply mul_le_mul_of_nonneg_left _ (pw_nonneg hr A)
          have hcA : Closed (A' A) W :=
            hClosed_dep A0 (A' A) W (by rw [hA', splice_inter]) hW
          have := ih (tail π (cl (A' A) v)) ω (W ∪ cl (A' A) v) (A' A)
            (hClosed_union _ _ _ hcA)
          have hW' : W ∪ cl (A' A) v = W ∪ New A W v := by
            rw [hNew _ _ _ hcA, hNew_dep (A' A) A W v (by rw [hA', splice_sdiff])]
          rw [← hW']
          simp only [hF, hS]
          exact this
      _ ≤ DP (m + 1) W := hDP m W v

end Core

section Reach
variable {V : Type}

theorem rtg_closed (Rel : V → V → Prop) (P : V → Prop) (hP : ∀ x y, Rel x y → P x → P y)
    {v w : V} (h : Relation.ReflTransGen Rel v w) (hv : P v) : P w := by
  induction h with
  | refl => exact hv
  | tail _ hxy ih => exact hP _ _ hxy ih

theorem rtg_split (Rel : V → V → Prop) (P : V → Prop) (hP : ∀ x y, Rel x y → P x → P y)
    {v w : V} (hv : ¬ P v) (h : Relation.ReflTransGen Rel v w) :
    P w ∨ (¬ P w ∧ Relation.ReflTransGen (fun x y => Rel x y ∧ ¬ P x ∧ ¬ P y) v w) := by
  induction h with
  | refl => exact Or.inr ⟨hv, Relation.ReflTransGen.refl⟩
  | @tail x y _ hxy ih =>
    rcases ih with hx | ⟨hx, hr⟩
    · exact Or.inl (hP _ _ hxy hx)
    · by_cases hy : P y
      · exact Or.inl hy
      · exact Or.inr ⟨hy, hr.tail ⟨hxy, hx, hy⟩⟩

theorem rtg_dep (Rel Rel' : V → V → Prop) {v : V}
    (h : ∀ x y, Relation.ReflTransGen Rel v x → (Rel x y ↔ Rel' x y)) (w : V) :
    Relation.ReflTransGen Rel' v w ↔ Relation.ReflTransGen Rel v w := by
  constructor
  · intro hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact ih.tail ((h _ _ ih).mpr hxy)
  · intro hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail hvx hxy ih => exact ih.tail ((h _ _ hvx).mp hxy)

theorem rtg_mono {Rel Rel' : V → V → Prop} (h : ∀ x y, Rel x y → Rel' x y) {v w : V}
    (hw : Relation.ReflTransGen Rel v w) : Relation.ReflTransGen Rel' v w := by
  induction hw with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail (h _ _ hxy)

end Reach

section Edge
variable {V : Type} [Fintype V] [DecidableEq V]

def edgeR (W : Finset V) : Finset (Sym2 V) := Finset.univ.filter fun e => ∃ x ∈ e, x ∈ W

def edgeClosed (B : Finset (Sym2 V)) (W : Finset V) : Prop :=
  ∀ x y, s(x, y) ∈ B → x ∈ W → y ∈ W

theorem mem_edgeCascade_single (B : Finset (Sym2 V)) (v w : V) :
    w ∈ edgeCascade B {v} ↔
      Relation.ReflTransGen (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Adj v w := by
  simp only [edgeCascade, ConnSet, Conn, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, exists_eq_left]
  rw [SimpleGraph.reachable_comm, SimpleGraph.reachable_iff_reflTransGen]

theorem mem_edgeCascade (B : Finset (Sym2 V)) (S : Finset V) (w : V) :
    w ∈ edgeCascade B S ↔ ∃ s ∈ S, Conn B w s := by
  classical
  unfold edgeCascade
  rw [Finset.mem_filter]
  simp [ConnSet]

theorem edgeCascade_eq_biUnion (B : Finset (Sym2 V)) (S : Finset V) :
    edgeCascade B S = S.biUnion fun v => edgeCascade B {v} := by
  ext w
  simp only [mem_edgeCascade, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left]

theorem edge_value_pointwise (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {Ω : Type} {k : ℕ} (π : Policy V k Ω) (ω : Ω) :
    ∑ E : Finset (Sym2 V), edgeWeight q E *
      ((edgeCascade E (π.seeds ω (fun v => edgeCascade E {v}))).card : ℝ) ≤ edgeDP q k ∅ := by
  have hcore := core (Ω := Ω) q (fun B v => edgeCascade B {v}) edgeR
    edgeNew edgeClosed (edgeDP q) hq
    (by
      intro W W' h e he
      simp only [edgeR, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨x, hx, hxW⟩ := he
      exact ⟨x, hx, h hxW⟩)
    (by
      intro B W v hW x y hxy hx
      rw [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (hW x y hxy hx)
      · right
        rw [mem_edgeCascade_single] at hx ⊢
        by_cases hne : x = y
        · exact hne ▸ hx
        · exact hx.tail ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hxy, hne⟩))
    (by
      intro B W v hW
      have hW' : ∀ x y, (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Adj x y → x ∈ W → y ∈ W :=
        fun x y hxy hx => hW x y ((SimpleGraph.fromEdgeSet_adj _).mp hxy).1 hx
      unfold edgeNew
      split_ifs with hv
      · rw [Finset.union_empty, Finset.union_eq_left]
        intro w hw
        rw [mem_edgeCascade_single] at hw
        exact rtg_closed _ (· ∈ W) hW' hw hv
      · ext w
        simp only [Finset.mem_union, mem_edgeCascade_single]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · rcases rtg_split _ (· ∈ W) hW' hv h with h' | ⟨_, h'⟩
            · exact Or.inl h'
            · refine Or.inr (rtg_mono (fun x y hxy => ?_) h')
              obtain ⟨hxy, hx, hy⟩ := hxy
              rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
              refine ⟨?_, hxy.2⟩
              simp only [Finset.coe_filter, Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp,
                forall_eq]
              exact ⟨hxy.1, hx, hy⟩
        · rintro (h | h)
          · exact Or.inl h
          · refine Or.inr (rtg_mono (fun x y hxy => ?_) h)
            rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hxy
            exact ⟨hxy.1.1, hxy.2⟩)
    (by
      intro B B' W v h
      unfold edgeNew
      split_ifs
      · rfl
      · congr 1
        ext e
        have := Finset.ext_iff.mp h e
        simp only [edgeR, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          not_exists, not_and] at this ⊢
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨(this.mp ⟨h1, h2⟩).1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨(this.mpr ⟨h1, h2⟩).1, h2⟩)
    (by
      intro B B' v h
      ext w
      rw [mem_edgeCascade_single, mem_edgeCascade_single]
      apply rtg_dep
      intro x y hx
      have := Finset.ext_iff.mp h s(x, y)
      have hx' : x ∈ edgeCascade B {v} := (mem_edgeCascade_single B v x).mpr hx
      have hR : s(x, y) ∈ edgeR (edgeCascade B {v}) := by
        simp only [edgeR, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x, Sym2.mem_mk_left x y, hx'⟩
      simp only [Finset.mem_inter] at this
      rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.mem_coe]
      constructor
      · rintro ⟨hb, hne⟩; exact ⟨(this.mp ⟨hb, hR⟩).1, hne⟩
      · rintro ⟨hb, hne⟩; exact ⟨(this.mpr ⟨hb, hR⟩).1, hne⟩)
    (by
      intro B B' W h hW x y hxy hx
      have := Finset.ext_iff.mp h s(x, y)
      have hR : s(x, y) ∈ edgeR W := by
        simp only [edgeR, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x, Sym2.mem_mk_left x y, hx⟩
      simp only [Finset.mem_inter] at this
      exact hW x y (this.mpr ⟨hxy, hR⟩).1 hx)
    (fun W => rfl)
    (by
      intro m W v
      show _ ≤ edgeDP q (m + 1) W
      rw [edgeDP, dif_pos ⟨v, Finset.mem_univ v⟩]
      exact Finset.le_sup' (fun v => ∑ E : Finset (Sym2 V), edgeWeight q E *
        edgeDP q m (W ∪ edgeNew E W v)) (Finset.mem_univ v))
  have := hcore k π ω ∅ ∅ (by intro x y _ hx; simp at hx)
  have hsp : ∀ A : Finset (Sym2 V), splice (edgeR (∅ : Finset V)) ∅ A = A := by
    intro A; ext a; simp [splice, edgeR]
  simp only [hsp, Finset.empty_union] at this
  refine le_of_eq_of_le (Finset.sum_congr rfl fun A _ => ?_) this
  rw [edgeCascade_eq_biUnion]
  rfl

end Edge
end IMAValDP

open InflMaxAdapt IMAValDP in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (π : Policy V k Ω) (hπ : π.IsMeasurable) :
    edgeValue q μ π ≤ edgeDP q k ∅ := by
  unfold edgeValue
  have hnn : ∀ ω, 0 ≤ ∑ E : Finset (Sym2 V), edgeWeight q E *
      ((edgeCascade E (π.seeds ω (fun v => edgeCascade E {v}))).card : ℝ) := fun ω =>
    Finset.sum_nonneg fun E _ => mul_nonneg
      (InflMaxAdapt.FinBern.pw_nonneg (r := q) hq E) (Nat.cast_nonneg _)
  calc ∫ ω, ∑ E : Finset (Sym2 V), edgeWeight q E *
        ((edgeCascade E (π.seeds ω (fun v => edgeCascade E {v}))).card : ℝ) ∂μ
      ≤ ∫ _ω, edgeDP q k ∅ ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ hnn) (integrable_const _)
          (ae_of_all _ fun ω => edge_value_pointwise q hq π ω)
    _ = edgeDP q k ∅ := by simp
