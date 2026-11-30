-- Prove2me | solution 1 for BinaryTM2.inline_oracle_with_prefix
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:08:36.293496+00:00
-- url     : https://prove2.me/submissions/fe276d8d-d69b-4573-8ed2-0dca32b35d6a

import Mathlib
import Definitions.hex_45.hex_18.Def_HMBinPacking_OracleMachine
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

/-! The disjoint stacks and call/return simulation are adapted from the public
proof of IntConeFPT.oracle_substitution, submission 74be09e8-3417-4cfa-9e0c-ea7789b15925.
Its call/return construction in turn credits IntConeFPT.threshold_bisection_machine (Apache-2.0).
Here both interfaces are Boolean. A per-instruction growth estimate eliminates the
separate assumption on answer lengths. -/

open Turing Function

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

namespace HMBinPacking.ContextSubstitution
noncomputable section

abbrev Machine := Turing.TM2ComputableAux Bool Bool
inductive Glue | g0 | g1 | g2 | g3 | boot | copy | restore | clean
  deriving DecidableEq

instance : Fintype Glue :=
  Fintype.ofList [.g0, .g1, .g2, .g3, .boot, .copy, .restore, .clean] (by intro x; cases x <;> simp)

variable (OM : OracleMachine) (P : Machine)

abbrev KW := OM.M.tm.K ⊕ (P.tm.K ⊕ Bool)
abbrev GW : KW OM P → Type
  | .inl k => OM.M.tm.Γ k
  | .inr (.inl k) => P.tm.Γ k
  | .inr (.inr _) => Bool
abbrev LW := OM.M.tm.Λ ⊕ (P.tm.Λ ⊕ Glue)
abbrev SW := (OM.M.tm.σ × P.tm.σ) × Option Bool
abbrev Code := TM2.Stmt (GW OM P) (LW OM P) (SW OM P)
abbrev CW := TM2.Cfg (GW OM P) (LW OM P) (SW OM P)

def pack (saved : List Bool) (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool) :
    ∀ k, List (GW OM P k)
  | .inl k => sO k
  | .inr (.inl k) => sP k
  | .inr (.inr false) => sT
  | .inr (.inr true) => saved

variable {OM P}

lemma updO (saved : List Bool) (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool)
    (k : OM.M.tm.K) (v : List (OM.M.tm.Γ k)) :
    update (pack OM P saved sO sP sT) (.inl k) v = pack OM P saved (update sO k v) sP sT := by
  funext i
  rcases i with i | i | i
  · by_cases h : i = k
    · subst i; simp [pack]
    · simp [pack, update, h]
  · simp [pack]
  · cases i <;> rfl

lemma updP (saved : List Bool) (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool)
    (k : P.tm.K) (v : List (P.tm.Γ k)) :
    update (pack OM P saved sO sP sT) (.inr (.inl k)) v = pack OM P saved sO (update sP k v) sT := by
  funext i
  rcases i with i | i | i
  · simp [pack]
  · by_cases h : i = k
    · subst i; simp [pack]
    · simp [pack, update, h]
  · cases i <;> rfl

lemma updT (saved : List Bool) (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT v : List Bool) :
    update (pack OM P saved sO sP sT) (.inr (.inr false)) v = pack OM P saved sO sP v := by
  funext i; rcases i with i|i|i; rfl; rfl; cases i <;> rfl

lemma updC (saved : List Bool) (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT v : List Bool) :
    update (pack OM P saved sO sP sT) (.inr (.inr true)) v = pack OM P v sO sP sT := by
  funext i; rcases i with i|i|i; rfl; rfl; cases i <;> rfl

variable (OM P)

def trO : TM2.Stmt OM.M.tm.Γ OM.M.tm.Λ OM.M.tm.σ → Code OM P
  | .push k f q => .push (.inl k) (fun s => f s.1.1) (trO q)
  | .peek k f q => .peek (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (trO q)
  | .pop k f q => .pop (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (trO q)
  | .load f q => .load (fun s => ((f s.1.1, s.1.2), s.2)) (trO q)
  | .branch f q r => .branch (fun s => f s.1.1) (trO q) (trO r)
  | .goto f => .goto (fun s => .inl (f s.1.1))
  | .halt => .goto (fun _ => .inr (.inr .clean))

def trP : TM2.Stmt P.tm.Γ P.tm.Λ P.tm.σ → Code OM P
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.1.2) (trP q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => ((s.1.1, f s.1.2 o), s.2)) (trP q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => ((s.1.1, f s.1.2 o), s.2)) (trP q)
  | .load f q => .load (fun s => ((s.1.1, f s.1.2), s.2)) (trP q)
  | .branch f q r => .branch (fun s => f s.1.2) (trP q) (trP r)
  | .goto f => .goto (fun s => .inr (.inl (f s.1.2)))
  | .halt => .goto (fun _ => .inr (.inr .g2))

def mv (a b : KW OM P) (f : GW OM P a → Bool) (g : Bool → GW OM P b) (here next : LW OM P) :
    Code OM P :=
  .pop a (fun s o => (s.1, o.map f)) (.branch (fun s => s.2.isSome)
     (.push b (fun s => g (s.2.getD false)) (.load (fun s => (s.1, none)) (.goto fun _ => here)))
     (.goto fun _ => next))

abbrev tmpK : KW OM P := .inr (.inr false)

abbrev ctxK : KW OM P := .inr (.inr true)
abbrev tag (l : Glue) : LW OM P := .inr (.inr l)

def copyCell : Code OM P :=
  .pop (ctxK OM P) (fun s o => (s.1,o)) (.branch (fun s => s.2.isSome)
    (.push (.inr (.inl P.tm.k₀)) (fun s => P.inputAlphabet.symm (s.2.getD false))
      (.push (tmpK OM P) (fun s => s.2.getD false)
        (.load (fun s => (s.1,none)) (.goto fun _ => tag OM P .copy))))
    (.goto fun _ => tag OM P .restore))

def bootCell : Code OM P :=
  .pop (.inl OM.M.tm.k₀) (fun s o => (s.1,o.map OM.M.inputAlphabet))
    (.branch (fun s => s.2.getD false)
      (.pop (.inl OM.M.tm.k₀) (fun s o => (s.1,o.map OM.M.inputAlphabet))
        (.push (ctxK OM P) (fun s => s.2.getD false)
          (.load (fun s => (s.1,none)) (.goto fun _ => tag OM P .boot))))
      (.load (fun s => (s.1,none)) (.goto fun _ => .inl OM.M.tm.main)))

def cleanCell : Code OM P :=
  .pop (ctxK OM P) (fun s o => (s.1,o)) (.branch (fun s => s.2.isSome)
    (.load (fun s => (s.1,none)) (.goto fun _ => tag OM P .clean))
    (.load (fun s => (s.1,none)) .halt))

def prog : LW OM P → Code OM P
  | .inl l => @ite _ (l = OM.ask) (OM.decEqΛ l OM.ask) (.goto (fun _ => .inr (.inr .g0)))
      (trO OM P (OM.M.tm.m l))
  | .inr (.inl l) => trP OM P (P.tm.m l)
  | .inr (.inr .g0) => mv OM P (.inl OM.qs) (tmpK OM P) OM.qsAlphabet (fun a => a)
      (.inr (.inr .g0)) (.inr (.inr .g1))
  | .inr (.inr .g1) => mv OM P (tmpK OM P) (.inr (.inl P.tm.k₀)) (fun a => a) P.inputAlphabet.symm
      (.inr (.inr .g1)) (tag OM P .copy)
  | .inr (.inr .g2) => mv OM P (.inr (.inl P.tm.k₁)) (tmpK OM P) P.outputAlphabet (fun a => a)
      (.inr (.inr .g2)) (.inr (.inr .g3))
  | .inr (.inr .g3) => mv OM P (tmpK OM P) (.inl OM.qs) (fun a => a) OM.qsAlphabet.symm
      (.inr (.inr .g3)) (.inl OM.resume)
  | .inr (.inr .copy) => copyCell OM P
  | .inr (.inr .restore) => mv OM P (tmpK OM P) (ctxK OM P) id id (tag OM P .restore) (.inr (.inl P.tm.main))
  | .inr (.inr .boot) => bootCell OM P
  | .inr (.inr .clean) => cleanCell OM P

def W : Machine where
  tm := { K := KW OM P, k₀ := .inl OM.M.tm.k₀, k₁ := .inl OM.M.tm.k₁, Γ := GW OM P,
          Λ := LW OM P, main := tag OM P .boot, σ := SW OM P,
          initialState := ((OM.M.tm.initialState, P.tm.initialState), none),
          Γk₀Fin := OM.M.tm.Γk₀Fin, m := prog OM P }
  inputAlphabet := OM.M.inputAlphabet
  outputAlphabet := OM.M.outputAlphabet

def Reach {α : Type} (f : α → Option α) (n : ℕ) (u v : α) :=
  ∃ k ≤ n, (flip Option.bind f)^[k] (some u) = some v
namespace Reach
variable {α : Type} {f : α → Option α} {a b c : α} {h k : ℕ}
theorem refl : Reach f 0 a a := ⟨0,le_rfl,rfl⟩
theorem one (he : f a = some b) : Reach f 1 a b := ⟨1,le_rfl,he⟩
theorem trans (x : Reach f h a b) (y : Reach f k b c) : Reach f (h+k) a c := by
  obtain ⟨h',hl,he⟩ := x; obtain ⟨k',kl,ke⟩ := y
  exact ⟨k'+h',by omega,by rw [Function.iterate_add_apply,he,ke]⟩
theorem mono (x : Reach f h a b) (hl : h ≤ k) : Reach f k a b := by
  obtain ⟨t,ht,he⟩ := x; exact ⟨t,ht.trans hl,he⟩
end Reach

abbrev stepW := TM2.step (prog OM P)

def locO : Option OM.M.tm.Λ → Option (LW OM P)
  | none => some (tag OM P .clean)
  | some l => some (.inl l)

def liftO (saved : List Bool) (c : OCfg OM) (w : P.tm.σ) (o : Option Bool) (sP : ∀ k, List (P.tm.Γ k))
    (sT : List Bool) : CW OM P :=
  ⟨locO OM P c.l, ((c.var, w), o), pack OM P saved c.stk sP sT⟩

def locP : Option P.tm.Λ → Option (LW OM P)
  | none => some (.inr (.inr .g2))
  | some l => some (.inr (.inl l))

def liftP (saved : List Bool) (u : OM.M.tm.σ) (sO : ∀ k, List (OM.M.tm.Γ k)) (c : P.tm.Cfg) (sT : List Bool) :
    CW OM P :=
  ⟨locP OM P c.l, ((u, c.var), none), pack OM P saved sO c.stk sT⟩

variable {OM P}

lemma trO_step (saved : List Bool) (q : TM2.Stmt OM.M.tm.Γ OM.M.tm.Λ OM.M.tm.σ) (v : OM.M.tm.σ) (w : P.tm.σ)
    (o : Option Bool) (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool) :
    TM2.stepAux (trO OM P q) ((v, w), o) (pack OM P saved sO sP sT) =
      liftO OM P saved (TM2.stepAux q v sO) w o sP sT := by
  induction q generalizing v sO with
  | push k f q ih => simp only [trO, TM2.stepAux, updO]; exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => simp only [trO, TM2.stepAux, updO]; exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ih jh => cases h : f v <;> simp [trO, TM2.stepAux, h, ih, jh]
  | goto f => rfl
  | halt => rfl

lemma trP_step (saved : List Bool) (q : TM2.Stmt P.tm.Γ P.tm.Λ P.tm.σ) (u : OM.M.tm.σ) (v : P.tm.σ)
    (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool) :
    TM2.stepAux (trP OM P q) ((u, v), none) (pack OM P saved sO sP sT) =
      liftP OM P saved u sO (TM2.stepAux q v sP) sT := by
  induction q generalizing v sP with
  | push k f q ih => simp only [trP, TM2.stepAux, updP]; exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => simp only [trP, TM2.stepAux, updP]; exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ih jh => cases h : f v <;> simp [trP, TM2.stepAux, h, ih, jh]
  | goto f => rfl
  | halt => rfl

lemma mv_run {a b : KW OM P} (hab : a ≠ b) (f : GW OM P a → Bool) (g : Bool → GW OM P b)
    (here next : LW OM P) (hm : prog OM P here = mv OM P a b f g here next)
    (u : OM.M.tm.σ × P.tm.σ) :
    ∀ (xs : List (GW OM P a)) (S : ∀ k, List (GW OM P k)), S a = xs →
      Reach (stepW OM P) (xs.length + 1) ⟨some here, (u, none), S⟩
        ⟨some next, (u, none), update (update S a []) b ((xs.map (g ∘ f)).reverse ++ S b)⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro S hS
    apply Reach.one
    simp [stepW, TM2.step, hm, mv, TM2.stepAux, hS, update_of_ne hab.symm]
  | cons x xs ih =>
    intro S hS
    let S' := update (update S a xs) b (g (f x) :: S b)
    have h1 : stepW OM P ⟨some here, (u, none), S⟩ = some ⟨some here, (u, none), S'⟩ := by
      simp [stepW, TM2.step, hm, mv, TM2.stepAux, hS, S', update_of_ne hab.symm]
    have h2 := ih S' (by simp [S', update_of_ne hab])
    have e : update (update S' a []) b ((xs.map (g ∘ f)).reverse ++ S' b) =
        update (update S a []) b (((x :: xs).map (g ∘ f)).reverse ++ S b) := by
      funext k
      by_cases hb : k = b
      · subst hb; simp [S']
      · by_cases ha : k = a
        · subst ha; simp [S', update_of_ne hab]
        · simp [S', update_of_ne ha, update_of_ne hb]
    rw [e] at h2
    exact ((Reach.one h1).trans h2).mono (by simp <;> omega)

lemma init_stk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = update (fun _ => []) tm.k₀ s := by
  funext k; by_cases h : k = tm.k₀
  · subst k; simp [initList]
  · simp [h, initList, update]

lemma halt_stk (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = update (fun _ => []) tm.k₁ s := by
  funext k; by_cases h : k = tm.k₁
  · subst k; simp [haltList]
  · simp [h, haltList, update]

lemma upd_nil {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) :
    update (fun j => ([] : List (Γ j))) k ([] : List (Γ k)) = fun _ => [] := by
  funext j; by_cases h : j = k
  · subst h; simp
  · simp [update_of_ne h]

lemma simP (saved : List Bool) (u : OM.M.tm.σ) (sO : ∀ k, List (OM.M.tm.Γ k)) (sT : List Bool)
    (n : ℕ) (c d : P.tm.Cfg) (hr : (flip Option.bind P.tm.step)^[n] (some c) = some d) :
    Reach (stepW OM P) n (liftP OM P saved u sO c sT) (liftP OM P saved u sO d sT) := by
  induction n generalizing c with
  | zero => have he : c = d := Option.some.inj hr; subst c; exact Reach.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hr
    rcases c with ⟨l, v, os⟩
    cases l with
    | none =>
      have hh : ∀ n, (flip Option.bind P.tm.step)^[n] none = none := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply]; exact ih
      change (flip Option.bind P.tm.step)^[n] none = some d at hr
      rw [hh] at hr; contradiction
    | some l =>
      let t := TM2.stepAux (P.tm.m l) v os
      have hstep : stepW OM P (liftP OM P saved u sO ⟨some l, v, os⟩ sT) = some (liftP OM P saved u sO t sT) :=
        congrArg some (trP_step saved _ u v sO os sT)
      exact ((Reach.one hstep).trans (ih t hr)).mono (by omega)

lemma copy_run (sO : ∀ k,List (OM.M.tm.Γ k)) (v : OM.M.tm.σ) (saved : List Bool) :
    ∀ (q tmp : List Bool), Reach (stepW OM P) (saved.length+1)
      ⟨some (tag OM P .copy),((v,P.tm.initialState),none),pack OM P saved sO
        (update (fun _ => []) P.tm.k₀ (q.map P.inputAlphabet.symm)) tmp⟩
      ⟨some (tag OM P .restore),((v,P.tm.initialState),none),pack OM P [] sO
        (update (fun _ => []) P.tm.k₀ ((saved.reverse++q).map P.inputAlphabet.symm)) (saved.reverse++tmp)⟩ := by
  induction saved with
  | nil =>
    intro q tmp
    apply Reach.one
    simp [stepW,TM2.step,prog,tag,copyCell,TM2.stepAux,updC,pack]
  | cons b bs ih =>
    intro q tmp
    have h : stepW OM P ⟨some (tag OM P .copy),((v,P.tm.initialState),none),pack OM P (b::bs) sO
        (update (fun _ => []) P.tm.k₀ (q.map P.inputAlphabet.symm)) tmp⟩ =
        some ⟨some (tag OM P .copy),((v,P.tm.initialState),none),pack OM P bs sO
        (update (fun _ => []) P.tm.k₀ ((b::q).map P.inputAlphabet.symm)) (b::tmp)⟩ := by
      simp [stepW,TM2.step,prog,tag,copyCell,TM2.stepAux,updC,updP,updT,pack]
    have comb := (Reach.one h).trans (ih (b::q) (b::tmp))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using comb

lemma prefix_run (saved : List Bool) (sO : ∀ k,List (OM.M.tm.Γ k)) (v : OM.M.tm.σ) (q : List Bool) :
    Reach (stepW OM P) (2*saved.length+2)
      ⟨some (tag OM P .copy),((v,P.tm.initialState),none),pack OM P saved sO
        (update (fun _ => []) P.tm.k₀ (q.map P.inputAlphabet.invFun)) []⟩
      (liftP OM P saved v sO (initList P.tm ((saved.reverse++q).map P.inputAlphabet.invFun)) []) := by
  have h₁ := copy_run (OM := OM) (P := P) sO v saved q []
  simp only [List.append_nil] at h₁
  have h₂ := mv_run (OM := OM) (P := P) (a := tmpK OM P) (b := ctxK OM P) (by simp [tmpK,ctxK])
    id id (tag OM P .restore) (.inr (.inl P.tm.main)) rfl (v,P.tm.initialState)
    saved.reverse (pack OM P [] sO
      (update (fun _ => []) P.tm.k₀ ((saved.reverse++q).map P.inputAlphabet.symm)) saved.reverse) rfl
  simp only [updT,updC,pack,Function.comp_id,List.map_id_fun, List.map_id,
    List.reverse_reverse,List.length_reverse,List.append_nil] at h₂
  have he : (⟨some (.inr (.inl P.tm.main)),((v,P.tm.initialState),none),
      pack OM P saved sO (update (fun _ => []) P.tm.k₀ ((saved.reverse++q).map P.inputAlphabet.symm)) []⟩ : CW OM P) =
      liftP OM P saved v sO (initList P.tm ((saved.reverse++q).map P.inputAlphabet.invFun)) [] := by
    simp [liftP,locP,init_stk] <;> exact ⟨rfl,rfl⟩
  rw [he] at h₂
  exact (h₁.trans h₂).mono (by omega)

lemma call_run (saved : List Bool) (O : List Bool → List Bool) (c : OCfg OM) (hc : c.l = some OM.ask) (n : ℕ)
    (hP : TM2OutputsInTime P.tm ((saved.reverse ++ (c.stk OM.qs).map OM.qsAlphabet).map P.inputAlphabet.invFun)
      (some ((O ((c.stk OM.qs).map OM.qsAlphabet)).map P.outputAlphabet.invFun)) n) :
    Reach (stepW OM P)
      (2 * (c.stk OM.qs).length + 2 * (O ((c.stk OM.qs).map OM.qsAlphabet)).length + n + 2 * saved.length + 7)
      (liftO OM P saved c P.tm.initialState none (fun _ => []) [])
      (liftO OM P saved ⟨some OM.resume, c.var, update c.stk OM.qs
        ((O ((c.stk OM.qs).map OM.qsAlphabet)).map OM.qsAlphabet.symm)⟩
        P.tm.initialState none (fun _ => []) []) := by
  obtain ⟨l, v, sO⟩ := c
  simp only at hc; subst hc
  simp only at hP ⊢
  set q := (sO OM.qs).map OM.qsAlphabet with hq
  set r := O q with hr
  have h0 : Reach (stepW OM P) 1 (liftO OM P saved ⟨some OM.ask, v, sO⟩ P.tm.initialState none
      (fun _ => []) [])
      ⟨some (.inr (.inr .g0)), ((v, P.tm.initialState), none), pack OM P saved sO (fun _ => []) []⟩ := by
    apply Reach.one
    simp [liftO, locO, stepW, TM2.step, prog, TM2.stepAux]
  have h1 := mv_run (OM := OM) (P := P) (a := .inl OM.qs) (b := tmpK OM P) (by simp)
    OM.qsAlphabet (fun a => a) (.inr (.inr .g0)) (.inr (.inr .g1)) rfl (v, P.tm.initialState)
    (sO OM.qs) (pack OM P saved sO (fun _ => []) []) rfl
  simp only [updO, updT, pack] at h1
  have h2 := mv_run (OM := OM) (P := P) (a := tmpK OM P) (b := .inr (.inl P.tm.k₀)) (by simp)
    (fun a => a) P.inputAlphabet.symm (.inr (.inr .g1)) (tag OM P .copy) rfl
    (v, P.tm.initialState) _ (pack OM P saved (update sO OM.qs []) (fun _ => [])
      ((List.map ((fun a => a) ∘ OM.qsAlphabet) (sO OM.qs)).reverse ++ [])) rfl
  simp only [updP, updT, pack] at h2
  have e2 : (⟨some (tag OM P .copy), ((v, P.tm.initialState), none),
      pack OM P saved (update sO OM.qs [])
          (update (fun x => []) P.tm.k₀
            ((List.map (⇑P.inputAlphabet.symm ∘ fun a => a)
                  ((List.map ((fun a => a) ∘ ⇑OM.qsAlphabet) (sO OM.qs)).reverse ++ [])).reverse ++
              []))
          []⟩ : CW OM P) =
      ⟨some (tag OM P .copy), ((v,P.tm.initialState),none),pack OM P saved (update sO OM.qs [])
        (update (fun _ => []) P.tm.k₀ (q.map P.inputAlphabet.invFun)) []⟩ := by
    simp [hq,List.map_reverse,Function.comp_def]
  rw [e2] at h2
  have hpfx := prefix_run (OM := OM) (P := P) saved (update sO OM.qs []) v q
  have h3 := simP (OM := OM) (P := P) saved v (update sO OM.qs []) [] _ _ _ hP.evals_in_steps
  have h4 := mv_run (OM := OM) (P := P) (a := .inr (.inl P.tm.k₁)) (b := tmpK OM P) (by simp)
    P.outputAlphabet (fun a => a) (.inr (.inr .g2)) (.inr (.inr .g3)) rfl
    (v, P.tm.initialState) _ (pack OM P saved (update sO OM.qs [])
      (update (fun _ => []) P.tm.k₁ (r.map P.outputAlphabet.invFun)) []) rfl
  simp only [updP, updT, pack, update_idem, update_self] at h4
  rw [show update (fun _ => []) P.tm.k₁ [] = (fun _ => [] : ∀ k, List (P.tm.Γ k)) from
    upd_nil _] at h4
  have e3 : liftP OM P saved v (update sO OM.qs []) (haltList P.tm (r.map P.outputAlphabet.invFun)) [] =
      ⟨some (.inr (.inr .g2)), ((v, P.tm.initialState), none), pack OM P saved (update sO OM.qs [])
      (update (fun _ => []) P.tm.k₁ (r.map P.outputAlphabet.invFun)) []⟩ := by
    simp [liftP, locP, halt_stk] <;> exact ⟨rfl, rfl⟩
  simp only [Option.map_some] at h3
  rw [e3] at h3
  have h5 := mv_run (OM := OM) (P := P) (a := tmpK OM P) (b := .inl OM.qs) (by simp)
    (fun a => a) OM.qsAlphabet.symm (.inr (.inr .g3)) (.inl OM.resume) rfl
    (v, P.tm.initialState) _ (pack OM P saved (update sO OM.qs []) (fun _ => [])
      ((List.map ((fun a => a) ∘ ⇑P.outputAlphabet) (List.map P.outputAlphabet.invFun r)).reverse
        ++ [])) rfl
  simp only [updO, updT, pack, update_idem] at h5
  have e5 : (⟨some (.inl OM.resume), ((v, P.tm.initialState), none), pack OM P saved (update sO OM.qs
      ((List.map (⇑OM.qsAlphabet.symm ∘ fun a => a) ((List.map ((fun a => a) ∘ ⇑P.outputAlphabet)
        (List.map P.outputAlphabet.invFun r)).reverse ++ [])).reverse ++ update sO OM.qs [] OM.qs))
      (fun _ => []) []⟩ : CW OM P) =
      liftO OM P saved ⟨some OM.resume, v, update sO OM.qs (List.map (⇑OM.qsAlphabet.symm) r)⟩
        P.tm.initialState none (fun x => []) [] := by
    simp [liftO, locO, List.map_reverse, Function.comp_def]
  rw [e5] at h5
  refine (((((h0.trans h1).trans h2).trans hpfx).trans (h3.mono hP.steps_le_m)).trans (h4.trans h5)).mono ?_
  simp [hq]
  omega

lemma plain_step (saved : List Bool) (c c' : OCfg OM) (hc : c.l ≠ some OM.ask) (h : OM.M.tm.step c = some c') :
    stepW OM P (liftO OM P saved c P.tm.initialState none (fun _ => []) []) =
      some (liftO OM P saved c' P.tm.initialState none (fun _ => []) []) := by
  obtain ⟨l, v, sO⟩ := c
  cases l with
  | none => exact absurd h (by simp [FinTM2.step, TM2.step])
  | some l =>
    have hl : l ≠ OM.ask := fun e => hc (by simp [e])
    have h' : TM2.stepAux (OM.M.tm.m l) v sO = c' := Option.some.inj h
    change some (TM2.stepAux (prog OM P (.inl l)) _ _) = _
    simp only [prog, if_neg hl]
    rw [trO_step, h']

lemma pack_nil : pack OM P [] (fun _ => []) (fun _ => []) [] = fun _ => [] := by
  funext k; rcases k with k | k | k; rfl; rfl; cases k <;> rfl

lemma main_run (saved : List Bool) (O : List Bool → List Bool) (x : List Bool) (steps C : ℕ) (hC : 1 ≤ C)
    (hG : ∀ j < steps, ∀ c : OCfg OM, oRun OM O x j = some c → c.l = some OM.ask →
      ∃ n, 2 * (c.stk OM.qs).length + 2 * (O ((c.stk OM.qs).map OM.qsAlphabet)).length + n + 2 * saved.length + 7
        ≤ C ∧ Nonempty (TM2OutputsInTime P.tm
          ((saved.reverse ++ (c.stk OM.qs).map OM.qsAlphabet).map P.inputAlphabet.invFun)
          (some ((O ((c.stk OM.qs).map OM.qsAlphabet)).map P.outputAlphabet.invFun)) n)) :
    ∀ j ≤ steps, ∀ c, oRun OM O x j = some c →
      Reach (stepW OM P) (j * C)
        (liftO OM P saved (initList OM.M.tm (x.map OM.M.inputAlphabet.symm)) P.tm.initialState none
          (fun _ => []) [])
        (liftO OM P saved c P.tm.initialState none (fun _ => []) []) := by
  intro j
  induction j with
  | zero =>
    intro _ c hc
    have : c = initList OM.M.tm (x.map OM.M.inputAlphabet.symm) := (Option.some.inj hc).symm
    subst this; simpa using (Reach.refl (f := stepW OM P))
  | succ j ih =>
    intro hj c hc
    have hs : oRun OM O x (j + 1) = (flip bind (oStep OM O)) (oRun OM O x j) := by
      simp only [oRun]; rw [Function.iterate_succ_apply']
    cases hd : oRun OM O x j with
    | none => rw [hs, hd] at hc; exact absurd hc (by simp [flip])
    | some d =>
      have hr := ih (by omega) d hd
      rw [hs, hd] at hc
      change oStep OM O d = some c at hc
      by_cases hl : d.l = some OM.ask
      · obtain ⟨n, hn, ⟨hP⟩⟩ := hG j (by omega) d hd hl
        have hcc : c = ⟨some OM.resume, d.var, update d.stk OM.qs
            ((O ((d.stk OM.qs).map OM.qsAlphabet)).map OM.qsAlphabet.symm)⟩ := by
          simp only [oStep, hl] at hc; exact (Option.some.inj hc).symm
        subst hcc
        exact (hr.trans ((call_run saved O d hl n hP).mono hn)).mono (by rw [Nat.succ_mul])
      · simp only [oStep, hl] at hc
        exact (hr.trans (Reach.one (plain_step saved d c hl hc))).mono (by rw [Nat.succ_mul]; omega)

private def depth {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => depth q + 1
  | .pop _ _ q => depth q
  | .peek _ _ q => depth q
  | .load _ q => depth q
  | .branch _ q r => max (depth q) (depth r)
  | .goto _ | .halt => 0

private theorem stackBound {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (p : TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ i, List (Γ i)) (i : K) :
    ((TM2.stepAux p v s).stk i).length ≤ (s i).length + depth p := by
  induction p generalizing v s with
  | push k f p ih =>
    simp only [TM2.stepAux,depth]
    refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i
      simp <;> omega
    · simp [Function.update_of_ne h] <;> omega
  | pop k f p ih =>
    simp only [TM2.stepAux,depth]
    refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i
      simp <;> omega
    · simp [Function.update_of_ne h]
  | peek k f p ih => exact ih _ _
  | load f p ih => exact ih _ _
  | branch f p q hp hq =>
    cases h : f v
    · simpa only [TM2.stepAux,h,cond_false,depth] using
        (hq v s).trans (Nat.add_le_add_left (le_max_right (depth p) (depth q)) _)
    · simpa only [TM2.stepAux,h,cond_true,depth] using
        (hp v s).trans (Nat.add_le_add_left (le_max_left (depth p) (depth q)) _)
  | goto => simp [TM2.stepAux,depth]
  | halt => simp [TM2.stepAux,depth]

private def growth (P : Turing.TM2ComputableAux Bool Bool) : ℕ :=
  ∑ l, depth (P.tm.m l)

private theorem outputLength (P : Turing.TM2ComputableAux Bool Bool) {q w : List Bool} {N : ℕ}
    (h : OutputsWithin P q w N) : w.length ≤ q.length + N * growth P := by
  classical
  obtain ⟨h⟩ := h
  let c₀ := initList P.tm (q.map P.inputAlphabet.symm)
  have atStep (j : ℕ) (c : P.tm.Cfg)
      (hr : (flip Option.bind P.tm.step)^[j] (some c₀) = some c) (i : P.tm.K) :
      (c.stk i).length ≤ q.length + j * growth P := by
    induction j generalizing c with
    | zero =>
      change some c₀ = some c at hr
      cases hr
      change ((initList P.tm (q.map P.inputAlphabet.symm)).stk i).length ≤ _
      rw [init_stk]
      by_cases hi : i = P.tm.k₀
      · subst i; simp
      · simp [Function.update_of_ne hi]
    | succ j ih =>
      rw [Function.iterate_succ_apply'] at hr
      cases hp : (flip Option.bind P.tm.step)^[j] (some c₀) with
      | none => rw [hp] at hr; contradiction
      | some b =>
        rw [hp] at hr
        change P.tm.step b = some c at hr
        rcases b with ⟨l,v,s⟩
        cases l with
        | none => contradiction
        | some l =>
          change some (TM2.stepAux (P.tm.m l) v s) = some c at hr
          cases hr
          have hdep : depth (P.tm.m l) ≤ growth P := Finset.single_le_sum
            (f := fun l => depth (P.tm.m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          have hprev := ih _ hp
          have ht := stackBound (P.tm.m l) v s i
          change (s i).length ≤ _ at hprev
          rw [Nat.succ_mul]
          omega
  have hout := atStep h.steps (haltList P.tm (w.map P.outputAlphabet.symm))
    h.evals_in_steps P.tm.k₁
  rw [halt_stk] at hout
  simp only [Function.update_self,List.length_map] at hout
  exact hout.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

def frame (s x : List Bool) : List Bool := s.flatMap (fun b => [true,b]) ++ false::x

private def ioPack (saved x : List Bool) : ∀ k, List (GW OM P k) :=
  pack OM P saved (update (fun _ => []) OM.M.tm.k₀ (x.map OM.M.inputAlphabet.symm)) (fun _ => []) []

private def initVars : SW OM P := ((OM.M.tm.initialState,P.tm.initialState),none)

private lemma bootRun (s : List Bool) : ∀ acc x : List Bool,
    Reach (stepW OM P) (s.length+1)
      ⟨some (tag OM P .boot),initVars,ioPack acc (frame s x)⟩
      (liftO OM P (s.reverse++acc) (initList OM.M.tm (x.map OM.M.inputAlphabet.symm))
        P.tm.initialState none (fun _ => []) []) := by
  induction s with
  | nil =>
    intro acc x
    apply Reach.one
    simp [initVars,ioPack,liftO,locO,init_stk,frame,stepW,TM2.step,tag,prog,bootCell,
      TM2.stepAux,updO,updC,pack] <;> exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    intro acc x
    have h : stepW OM P ⟨some (tag OM P .boot),initVars,ioPack acc (frame (b::bs) x)⟩ =
        some ⟨some (tag OM P .boot),initVars,ioPack (b::acc) (frame bs x)⟩ := by
      simp [initVars,ioPack,frame,stepW,TM2.step,tag,prog,bootCell,TM2.stepAux,updO,updC,pack]
    have hr := (Reach.one h).trans (ih (b::acc) x)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hr

private lemma cleanRun (s : List Bool) (y : List Bool) :
    Reach (stepW OM P) (s.length+1)
      (liftO OM P s (haltList OM.M.tm (y.map OM.M.outputAlphabet.symm))
        P.tm.initialState none (fun _ => []) [])
      (haltList (W OM P).tm (y.map (W OM P).outputAlphabet.symm)) := by
  let so := (haltList OM.M.tm (y.map OM.M.outputAlphabet.symm)).stk
  have go : ∀ u : List Bool, Reach (stepW OM P) (u.length+1)
      ⟨some (tag OM P .clean),initVars,pack OM P u so (fun _ => []) []⟩
      ⟨none,initVars,pack OM P [] so (fun _ => []) []⟩ := by
    intro u
    induction u with
    | nil =>
      apply Reach.one
      simp [initVars,stepW,TM2.step,tag,prog,cleanCell,TM2.stepAux,updC,pack]
    | cons b bs ih =>
      have hs : stepW OM P ⟨some (tag OM P .clean),initVars,pack OM P (b::bs) so (fun _ => []) []⟩ =
        some ⟨some (tag OM P .clean),initVars,pack OM P bs so (fun _ => []) []⟩ := by
        simp [initVars,stepW,TM2.step,tag,prog,cleanCell,TM2.stepAux,updC,pack]
      exact ((Reach.one hs).trans ih).mono (by simp; omega)
  have he : (⟨none,initVars,pack OM P [] so (fun _ => []) []⟩ : CW OM P) =
      haltList (W OM P).tm (y.map (W OM P).outputAlphabet.symm) := by
    apply TM2.Cfg.mk.injEq .. |>.mpr
    refine ⟨rfl,rfl,Eq.trans ?_ (halt_stk (W OM P).tm _).symm⟩
    dsimp only [so]
    rw [halt_stk,← updO,pack_nil]
    rfl
  rw [← he]
  exact go s

private theorem startEnd (O : List Bool → List Bool) (s x y : List Bool) (t Q N : ℕ)
    (hr : ORunsWithin OM O x y t Q)
    (hP : ∀ q : List Bool, q.length ≤ Q → OutputsWithin P (s++q) (O q) N) :
    OutputsWithin (W OM P) (frame s x) y ((2*growth P+11)*(t+1)*(N+Q+s.length+1)) := by
  obtain ⟨steps,hst,he,hq⟩ := hr
  let R := s.length+Q+N*growth P
  let C := 2*Q+2*R+N+2*s.length+7
  have key := main_run (OM := OM) (P := P) s.reverse O x steps C (by dsimp [C]; omega)
    (fun j hj c hc hl => by
      have hlen := hq j hj c hc hl
      let q := (c.stk OM.qs).map OM.qsAlphabet
      have hql : q.length ≤ Q := by simpa [q] using hlen
      have run := hP q hql
      have hlr : (O q).length ≤ R := by
        have ho := outputLength P run
        simp only [List.length_append] at ho
        dsimp only [R]; omega
      refine ⟨N,?_,?_⟩
      rotate_left
      · rw [List.reverse_reverse]
        exact run
      change 2 * (c.stk OM.qs).length + 2 * (O q).length + N + 2*s.reverse.length + 7 ≤ C
      simp only [List.length_reverse]; dsimp only [C]; omega) steps le_rfl _ he
  have before := bootRun (OM := OM) (P := P) s [] x
  simp only [List.append_nil] at before
  have after := cleanRun (OM := OM) (P := P) s.reverse y
  have hi : initList (W OM P).tm ((frame s x).map (W OM P).inputAlphabet.invFun) =
      ⟨some (tag OM P .boot),initVars,ioPack [] (frame s x)⟩ := by
    apply TM2.Cfg.mk.injEq .. |>.mpr
    refine ⟨rfl,rfl,(init_stk (W OM P).tm _).trans ?_⟩
    dsimp only [ioPack]
    rw [← updO,pack_nil]; rfl
  have valid := (before.trans key).trans after
  obtain ⟨j,hj,hit⟩ := valid
  refine ⟨⟨⟨j,?_⟩,hj.trans ?_⟩⟩
  · exact (congrArg (fun c : (W OM P).tm.Cfg => (flip Option.bind (W OM P).tm.step)^[j] (some c)) hi).trans hit
  let B := N+Q+s.length+1
  have hc : C ≤ (2*growth P+7)*B := by
    dsimp only [C,R,B]; nlinarith [Nat.zero_le (growth P*Q),Nat.zero_le (growth P*s.length)]
  have ht := Nat.mul_le_mul hst hc
  have hs : s.length+1 ≤ B := by dsimp [B]; omega
  have hb : B ≤ (t+1)*B := Nat.le_mul_of_pos_left _ (by omega)
  simp only [List.length_reverse]
  change s.length+1+steps*C+(s.length+1) ≤ (2*growth P+11)*(t+1)*B
  calc
    _ ≤ B + t*((2*growth P+7)*B)+B := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (growth P*B),Nat.zero_le (t*B)]

end
end HMBinPacking.ContextSubstitution

open HMBinPacking HMBinPacking.ContextSubstitution in
theorem solution (A : HMBinPacking.OracleMachine) (S : Turing.TM2ComputableAux Bool Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ), ∀ (O : List Bool → List Bool)
      (s x y : List Bool) (t Q N : ℕ), HMBinPacking.ORunsWithin A O x y t Q →
      (∀ q : List Bool, q.length ≤ Q → HMBinPacking.OutputsWithin S (s++q) (O q) N) →
      HMBinPacking.OutputsWithin M (s.flatMap (fun b => [true,b]) ++ false::x) y
        (a*(t+1)*(N+Q+s.length+1)) := by
  exact ⟨W A S,_,startEnd⟩
