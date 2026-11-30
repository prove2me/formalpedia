-- Prove2me | solution 1 for SetCoverThreshold.MaxCover.MCT.parseCNF_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:10:19.074556+00:00
-- url     : https://prove2.me/submissions/d7300fd3-7777-4eef-bf87-f048b6e018a2

import Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat

set_option autoImplicit false

namespace SetCoverThreshold.MaxCover.MCT.P_PARSE

open CookPvsNP Turing.MultiTapeTM

abbrev Lit := Bool × ℕ
abbrev encLit : Lit ↪ List Bool := encPair encBool encUnary
abbrev CState := Bool × Bool × List Lit × List (List Lit)
abbrev encCS : CState ↪ List Bool :=
  encPair encBool (encPair encBool (encPair (encList encLit) (encList (encList encLit))))

def incHead (cur : List Lit) : List Lit :=
  if cur.isEmpty then [] else ((cur.headD (false, 0)).1, (cur.headD (false, 0)).2 + 1) :: cur.tail

def cstep (st : CState) (b : Bool) : CState :=
  if st.1 then
    if st.2.1 then
      if b then (false, false, [], st.2.2.1.reverse :: st.2.2.2)
      else (false, false, incHead st.2.2.1, st.2.2.2)
    else (false, false, (!b, 0) :: st.2.2.1, st.2.2.2)
  else (true, b, st.2.2.1, st.2.2.2)

def parseC (w : List Bool) : List (List Lit) :=
  (w.foldl cstep (false, false, [], [])).2.2.2.reverse

@[fun_prop] theorem incHead_poly : ComputableInPolyTime incHead (encList encLit) (encList encLit) := by
  unfold incHead
  fun_prop

theorem cstep_poly : ComputableInPolyTime (fun p : CState × Bool => cstep p.1 p.2)
    (encPair encCS encBool) encCS := by
  unfold cstep
  fun_prop


theorem lenB (b : Bool) : (encBool b).length = 1 := rfl

theorem lenU (n : ℕ) : (encUnary n).length = n := by simp

theorem encList_append' {α : Type} (e : α ↪ List Bool) (l₁ l₂ : List α) :
    encList e (l₁ ++ l₂) = encList e l₁ ++ encList e l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih]

theorem lenRev {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l.reverse).length = (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, encList_append', List.length_append, ih]
    simp only [encList_cons, encList_nil, List.length_append, List.length_nil]
    omega

theorem lenCons {α : Type} (e : α ↪ List Bool) (a : α) (l : List α) :
    (encList e (a :: l)).length = 2 * (e a).length + 1 + (encList e l).length := by
  simp only [encList_cons, List.length_append, length_frame]

theorem incHead_growth (cur : List Lit) :
    (encList encLit (incHead cur)).length ≤ (encList encLit cur).length + 4 := by
  cases cur with
  | nil => simp [incHead]
  | cons a t =>
    simp only [incHead, List.isEmpty_cons, Bool.false_eq_true, if_false, List.headD_cons,
      List.tail_cons, lenCons, length_encPair, lenB, lenU]
    omega

theorem parseC_poly : ComputableInPolyTime parseC encBits (encList (encList encLit)) := by
  have hfold : ComputableInPolyTime (fun w : List Bool => w.foldl cstep (false, false, [], []))
      encBits encCS := by
    refine .of_tidy (ComputableTidilyInPolyTime.foldl_of_bounded_growth
      (encA := encBool) (encL := encBits) (growth := 16)
      (ComputableInPolyTime.id').tidy (ComputableInPolyTime.const _).tidy cstep_poly.tidy ?_)
    intro st b
    rcases st with ⟨p, q, cur, acc⟩
    have hi := incHead_growth cur
    have hr := lenRev encLit cur
    unfold cstep
    split_ifs <;> simp only [length_encPair, lenB, lenU, lenCons, encList_nil, List.length_nil]
      at hi hr ⊢ <;> omega
  unfold parseC
  fun_prop

theorem ones_spec (n : ℕ) (s : Bool) (m : ℕ) (cur : List Lit) (acc : List (List Lit)) :
    ((List.replicate n SatSym.one).flatMap satBits).foldl cstep (false, false, (s, m) :: cur, acc)
      = (false, false, (s, m + n) :: cur, acc) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, List.foldl_append]
    simp only [satBits, List.foldl_cons, List.foldl_nil, cstep, incHead, if_true, if_false,
      Bool.false_eq_true, List.isEmpty_cons, List.headD_cons, List.tail_cons]
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 n]

theorem lit_spec (l : Lit) (cur : List Lit) (acc : List (List Lit)) :
    ((encodeLiteral l).flatMap satBits).foldl cstep (false, false, cur, acc)
      = (false, false, l :: cur, acc) := by
  rcases l with ⟨s, n⟩
  simp only [encodeLiteral, List.flatMap_cons, List.foldl_append]
  have h0 : (satBits (if s = true then SatSym.pos else SatSym.neg)).foldl cstep
      (false, false, cur, acc) = (false, false, (s, 0) :: cur, acc) := by
    cases s <;> simp [satBits, cstep]
  rw [h0, ones_spec]
  simp

theorem clause_spec (C : List Lit) (cur : List Lit) (acc : List (List Lit)) :
    ((C.flatMap encodeLiteral).flatMap satBits).foldl cstep (false, false, cur, acc)
      = (false, false, C.reverse ++ cur, acc) := by
  induction C generalizing cur with
  | nil => simp
  | cons l C ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.foldl_append, lit_spec, ih]
    simp

theorem cnf_spec (F : CNF) (acc : List (List Lit)) :
    ((encodeCNF F).flatMap satBits).foldl cstep (false, false, [], acc)
      = (false, false, [], F.reverse ++ acc) := by
  induction F generalizing acc with
  | nil => simp [encodeCNF]
  | cons C F ih =>
    have h1 : encodeCNF (C :: F) = (C.flatMap encodeLiteral ++ [SatSym.endClause]) ++ encodeCNF F := by
      simp [encodeCNF]
    rw [h1, List.flatMap_append, List.flatMap_append, List.foldl_append, List.foldl_append,
      clause_spec]
    have h2 : ([SatSym.endClause].flatMap satBits).foldl cstep (false, false, C.reverse ++ [], acc)
        = (false, false, [], C :: acc) := by simp [satBits, cstep]
    rw [h2, ih]
    simp

theorem parseC_spec (F : CNF) : parseC ((encodeCNF F).flatMap satBits) = F := by
  unfold parseC
  rw [cnf_spec]
  simp

end SetCoverThreshold.MaxCover.MCT.P_PARSE

namespace SetCoverThreshold.MaxCover.MCT

open CookPvsNP Turing.MultiTapeTM

theorem parseCNF_exists_pf : ∃ pY : List Bool → List (List (Bool × ℕ)),
    ComputableInPolyTime pY encBits (encList (encList (encPair encBool encUnary))) ∧
      ∀ F : CNF, pY ((encodeCNF F).flatMap satBits) = F :=
  ⟨P_PARSE.parseC, P_PARSE.parseC_poly, P_PARSE.parseC_spec⟩

end SetCoverThreshold.MaxCover.MCT


open CookPvsNP Turing.MultiTapeTM SetCoverThreshold.SetCover SetCoverThreshold.MaxCover.MCT in
theorem solution : ∃ pY : List Bool → List (List (Bool × ℕ)),
    ComputableInPolyTime pY encBits (encList (encList (encPair encBool encUnary))) ∧ ∀ F : CNF, pY ((encodeCNF F).flatMap satBits) = F := by
  apply SetCoverThreshold.MaxCover.MCT.parseCNF_exists_pf <;> assumption
