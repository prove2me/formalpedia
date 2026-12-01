-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.uniform_causal_history_with_legality_only_on_refuted_rounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:57:11.277634+00:00
-- url     : https://prove2.me/submissions/c1dc2eb8-7808-4c39-b64a-a99a523dee4a

import Theorems.hex_06.hex_77.Thm_StudentTeacher976_Adaptivity_uniform_causal_history_until_test_pass_or_illegal_reply
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalHonestTeacherRun
open QAdvFew.PoQOracle
def history (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := history f teacher x t
    H ++ [teacher x t H (f x t H)]

theorem history_length (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (t : ℕ) :
    (history f teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history,ih]

theorem history_take (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (s t : ℕ) (hst : s≤t) :
    (history f teacher x t).take s=history f teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [history_length])
    · rw [history,List.take_append_of_le_length (by rw [history_length];omega)]
      exact ih (by omega)

theorem history_getD (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (s t : ℕ) (hst : s<t) :
    (history f teacher x t).getD s []=teacher x s (history f teacher x s) (f x s (history f teacher x s)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [history,List.getD_append_right _ _ _ _ (by rw [history_length])]
      simp [history_length]
    · rw [history,List.getD_append _ _ _ _ (by rw [history_length];omega)]
      exact ih (by omega)

theorem history_eq_rec (f : Student)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    history f teacher x = Nat.rec [] (fun t past => past ++ [teacher x t past (f x t past)]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [history,ih]


end StudentTeacher976.Adaptivity.CausalHonestTeacherRun
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CheckedHistoryConnection
open QAdvFew.PoQOracle
open CausalHonestTeacherRun (history history_length history_eq_rec)
private theorem shape_until {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word)
    (N : ℕ) (hN : N≤resource r x.length)
    (hw : ∀ t,t<N →
      (teacher x t (history f teacher x t) (f x t (history f teacher x t))).length=
        (f x t (history f teacher x t)).length ∧
      ∀ z∈teacher x t (history f teacher x t) (f x t (history f teacher x t)),
        z.length=P.refutationLength.eval x.length)
    (t : ℕ) (ht : t≤N) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (history f teacher x t) := by
  refine ⟨history_length _ _ _ _,?_⟩
  induction t with
  | zero => simp [history]
  | succ t ih =>
    have hprev : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length)
        (history f teacher x t) := ⟨history_length _ _ _ _,ih (by omega)⟩
    have hlen := (hshape.1.choose_spec x t _ (by omega) hprev).1
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · exact (ih (by omega)) B hB
    · have he : B=teacher x t (history f teacher x t) (f x t (history f teacher x t)) := by simpa using hB
      subst B
      exact ⟨(hw t (by omega)).1.trans hlen,(hw t (by omega)).2⟩

theorem realization (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s≤t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    ∃ U : Word → Word,InFP i U ∧ ∀ x∈domain,∃ j,0<j ∧ j≤resource r x.length ∧
      U x=tup [x,tup ((H x j).map tup)] ∧
      HistoryShape (j-1) (resource q x.length) (P.refutationLength.eval x.length) (H x (j-1)) ∧
      (∃ t,t<j ∧ ∃ k,k<(f x t (H x t)).length ∧
        P.test x ((f x t (H x t)).getD k []) ((teacher x t (H x t) (f x t (H x t))).getD k [])) ∧
      ∀ s,s+1<j → ∀ k,k<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD k []) ((teacher x s (H x s) (f x s (H x s))).getD k []) := by
  dsimp only
  intro hwidth
  have hrec (x : Word) (t : ℕ) : history f teacher x t=Nat.rec []
      (fun u past => past ++ [teacher x u past (f x u past)]) t :=
    congrFun (history_eq_rec f teacher x) t
  simp_rw [← hrec] at hwidth ⊢
  obtain ⟨U,hU,hUs⟩ := uniform_causal_history_until_test_pass_or_illegal_reply
    i P r q hr hq f hf hshape hwin teacher hTeacher
  simp_rw [← hrec] at hUs
  refine ⟨U,hU,?_⟩
  intro x hx
  obtain ⟨j,hpos,hj,hUj,hBefore,hTerm,hPre⟩ := hUs x
  have hpass : ∃ t,t<j ∧ ∃ k,k<(f x t (history f teacher x t)).length ∧
      P.test x ((f x t (history f teacher x t)).getD k [])
        ((teacher x t (history f teacher x t) (f x t (history f teacher x t))).getD k []) := by
    by_contra hn
    have hno := hn
    push_neg at hno
    have hw : ∀ t,t<j →
        (teacher x t (history f teacher x t) (f x t (history f teacher x t))).length=
          (f x t (history f teacher x t)).length ∧
        ∀ z∈teacher x t (history f teacher x t) (f x t (history f teacher x t)),
          z.length=P.refutationLength.eval x.length := by
      intro t ht
      apply hwidth x hx t (by omega)
      intro s hs k hk
      exact hno s (by omega) k hk
    have hlegal := shape_until P r q f hshape teacher x j hj hw j le_rfl
    exact hTerm.elim hn (fun hbad => hbad hlegal)
  exact ⟨j,hpos,hj,hUj,hBefore,hpass,hPre⟩
end StudentTeacher976.Adaptivity.CheckedHistoryConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s≤t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    ∃ U : Word → Word,InFP i U ∧ ∀ x∈domain,∃ j,0<j ∧ j≤resource r x.length ∧
      U x=tup [x,tup ((H x j).map tup)] ∧
      HistoryShape (j-1) (resource q x.length) (P.refutationLength.eval x.length) (H x (j-1)) ∧
      (∃ t,t<j ∧ ∃ k,k<(f x t (H x t)).length ∧
        P.test x ((f x t (H x t)).getD k []) ((teacher x t (H x t) (f x t (H x t))).getD k [])) ∧
      ∀ s,s+1<j → ∀ k,k<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD k []) ((teacher x s (H x s) (f x s (H x s))).getD k []) := CheckedHistoryConnection.realization i P r q hr hq f hf hshape hwin teacher domain hTeacher
end
