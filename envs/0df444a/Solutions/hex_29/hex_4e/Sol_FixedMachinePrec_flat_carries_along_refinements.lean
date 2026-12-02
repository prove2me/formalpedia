-- Prove2me | solution 1 for FixedMachinePrec.flat_carries_along_refinements
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T09:45:15.101673+00:00
-- url     : https://prove2.me/submissions/db205868-ef89-42c9-b4e8-56d56f3a99f3

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator


open FixedMachinePrec

private abbrev Entries (N : ℕ) := List (Finset (Fin N) × Finset (Fin N))
private def agree {N} (W : Finset (Fin N)) (l : Entries N) :=
  ∀ i x, x∈W → ((∃ e∈l.drop i, x∈e.1) ↔ ∃ e∈l.drop i, x∈e.2)

private theorem agree_cons {N} {W : Finset (Fin N)} {l : Entries N} {A B} : agree W ((A,B)::l) ↔
    (∀ x∈W, (x∈A ∨ ∃ e∈l,x∈e.1) ↔ (x∈B ∨ ∃ e∈l,x∈e.2)) ∧ agree W l := by
  constructor
  · intro h;exact ⟨fun x hW => by simpa using h 0 x hW,fun i x hx => by simpa only [List.drop_succ_cons] using h (i+1) x hx⟩
  · rintro ⟨h,tl⟩ i x hx;cases i with
    | zero => simpa using h x hx
    | succ i => exact tl i x hx

private def trimFirst {N} (R : Finset (Fin N)) : Entries N → Entries N
  | [] => []
  | (a,b)::tail => (a ∩ R,b ∩ R)::tail

private theorem restrict_first {N} (W R : Finset (Fin N)) (l : Entries N) (h : agree W l) :
    agree W (trimFirst R l) := by
  cases l with
  | nil => exact h
  | cons a l =>
    obtain ⟨a,b⟩ := a;obtain ⟨head,tl⟩ := agree_cons.mp h
    apply agree_cons.mpr;refine ⟨?_,tl⟩; intro x hx
    have e := head x hx
    have t : (∃ u∈l,x∈u.1) ↔ ∃ u∈l,x∈u.2 := by simpa using tl 0 x hx
    simp only [Finset.mem_inter];by_cases inR : x∈R <;> simp_all only [and_true,and_false,false_or]

private theorem prune_agrees {N} (W : Finset (Fin N)) (l : Entries N) (h : agree W l) :
    agree W (l.filter fun e => (e.1 ∩ W).Nonempty) ∧
    ∀ x∈W, ((∃ e∈l.filter (fun e => (e.1 ∩ W).Nonempty),x∈e.1) ↔ ∃ e∈l,x∈e.1) ∧
            ((∃ e∈l.filter (fun e => (e.1 ∩ W).Nonempty),x∈e.2) ↔ ∃ e∈l,x∈e.2) := by
  induction l with
  | nil => exact ⟨h,by simp⟩
  | cons a l ih =>
    obtain ⟨a,b⟩ := a;obtain ⟨head,tl⟩ := agree_cons.mp h;obtain ⟨ht,rest⟩ := ih tl
    by_cases keep : (a ∩ W).Nonempty
    · simp only [List.filter_cons,decide_eq_true_eq,if_pos keep];refine ⟨agree_cons.mpr ⟨?_,ht⟩,?_⟩
      · intro x hx;simpa only [(rest x hx).1,(rest x hx).2] using head x hx
      · intro x hx;simp only [List.mem_cons,exists_eq_or_imp,Prod.fst,Prod.snd,(rest x hx).1,(rest x hx).2];tauto
    · simp only [List.filter_cons,decide_eq_true_eq,if_neg keep];refine ⟨ht,?_⟩
      intro x hx;have na : x∉a := fun h => keep ⟨x,Finset.mem_inter.mpr ⟨h,hx⟩⟩
      have t := tl 0 x hx;have e := head x hx; obtain ⟨left,right⟩ := rest x hx
      simp only [List.drop_zero] at t
      simp only [List.mem_cons,exists_eq_or_imp,Prod.fst,Prod.snd,na,false_or,left,right];exact ⟨trivial,⟨Or.inr,fun hb => t.mp ((e.mpr hb).resolve_left na)⟩⟩

private theorem append_agrees {N} (W : Finset (Fin N)) (l : Entries N) (h : agree W l) (I F : Finset (Fin N))
    (fresh : ∀ x∈W, x∈I ↔ x∈F) : agree W (l++[(I,F)]) := by
  intro i x hx
  by_cases lt : i ≤ l.length
  · rw [List.drop_append_of_le_length lt];simp only [List.mem_append,List.mem_singleton,exists_or,exists_eq_right,Prod.fst,Prod.snd];have := h i x hx;have := fresh x hx;grind
  · have e : (l++[(I,F)]).length ≤ i := by simp;omega
    rw [List.drop_eq_nil_of_le e];simp

set_option maxHeartbeats 2000000 in
theorem solution {N : ℕ} (rank : Fin N → ℕ) (V G D : Finset (Fin N)) (h : ℕ) (birth : V \ D ⊆ G) :
    let pair := fun (E F : Finset (Fin N)) => (E,F)
    let rs := fun t => Atom.rankSuffixSet rank t
    let init := [pair (G ∩ rs h) (rs h),pair D D]
    let trim := fun (l : List (Finset (Fin N) × Finset (Fin N))) (i t : ℕ) => match l.drop i with
      | [] => [] | (a,b)::tail => (a ∩ rs t,b ∩ rs t)::tail
    let prune := fun (W : Finset (Fin N)) (l : List (Finset (Fin N) × Finset (Fin N))) => l.filter (fun e => (e.1 ∩ W).Nonempty)
    let step := fun (u v : Finset (Fin N) × List (Finset (Fin N) × Finset (Fin N))) =>
      v.1 ⊆ u.1 ∧ ∃ (i t : ℕ) (I F : Finset (Fin N)), (∀ x∈v.1, x∈I ↔ x∈F) ∧ v.2=prune v.1 (trim u.2 i t ++ [pair I F])
    ∀ W l, Relation.ReflTransGen step (V,init) (W,l) →
      (∀ i x, x∈W → ((∃ e∈l.drop i, x∈e.1) ↔ ∃ e∈l.drop i, x∈e.2)) ∧
      ∀ i t x, x∈W → ((∃ e∈trim l i t, x∈e.1) ↔ ∃ e∈trim l i t, x∈e.2) := by
  classical
  let rs := Atom.rankSuffixSet rank
  let trim (l : Entries N) (i t : ℕ) := match l.drop i with | [] => [] | (a,b)::tail => (a ∩ rs t,b ∩ rs t)::tail
  have trimOK (W) (l : Entries N) (hl : agree W l) (i t) : agree W (trim l i t) := by
    have hd : agree W (l.drop i) := fun j x hx => by simpa only [List.drop_drop] using hl (i+j) x hx
    have pr := restrict_first W (rs t) (l.drop i) hd
    unfold trim;generalize he : l.drop i = z at pr ⊢;cases z with
    | nil => exact pr
    | cons e l => obtain ⟨a,b⟩ := e;exact pr
  let init : Entries N := [(G ∩ rs h,rs h),(D,D)]
  have start : agree V init := by
    apply agree_cons.mpr;constructor
    · intro x hx;simp;by_cases d : x∈D <;> simp [d];have := birth (Finset.mem_sdiff.mpr ⟨hx,d⟩);tauto
    · intro i x hx;cases i <;> simp
  let step := fun (u v : Finset (Fin N) × Entries N) => v.1 ⊆ u.1 ∧ ∃ (i t : ℕ) (I F : Finset (Fin N)), (∀ x∈v.1,x∈I ↔ x∈F) ∧ v.2=(trim u.2 i t ++ [(I,F)]).filter fun e => (e.1 ∩ v.1).Nonempty
  have invariant (state : Finset (Fin N) × Entries N) (path : Relation.ReflTransGen step (V,init) state) : agree state.1 state.2 := by
    induction path with
    | refl => exact start
    | tail path single ih =>
      obtain ⟨sub,i,t,I,F,fresh,eq⟩ := single
      rw [eq];apply (prune_agrees _ _ ?_).1;apply append_agrees _ _ _ _ _ fresh
      exact trimOK _ _ (fun j x hx => ih j x (sub hx)) i t
  dsimp only;intro W l path
  have hl := invariant (W,l) path
  refine ⟨hl,?_⟩;intro i t x hx;simpa only [List.drop_zero] using trimOK W l hl i t 0 x hx
