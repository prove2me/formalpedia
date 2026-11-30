-- Prove2me | solution 1 for BinaryTM2.run_dialogue_with_partial_subroutine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T16:17:37.701234+00:00
-- url     : https://prove2.me/submissions/323b709e-a79c-4aae-aebe-f82a01e38fc1

import Mathlib
import Definitions.hex_45.hex_18.Def_HMBinPacking_OracleMachine
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

section

/-! The disjoint stacks and call/return simulation are adapted from the public
proof of IntConeFPT.oracle_substitution, submission 74be09e8-3417-4cfa-9e0c-ea7789b15925.
Its call/return construction in turn credits IntConeFPT.threshold_bisection_machine (Apache-2.0).
Here both interfaces are Boolean. A per-instruction growth estimate eliminates the
separate assumption on answer lengths. -/

open Turing Function

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

namespace HMBinPacking.BooleanSubstitution
noncomputable section

abbrev Machine := Turing.TM2ComputableAux Bool Bool
inductive Glue | g0 | g1 | g2 | g3
  deriving DecidableEq

instance : Fintype Glue :=
  Fintype.ofList [.g0, .g1, .g2, .g3] (by intro x; cases x <;> simp)

variable (OM : OracleMachine) (P : Machine)

abbrev KW := OM.M.tm.K ⊕ (P.tm.K ⊕ Unit)
abbrev GW : KW OM P → Type
  | .inl k => OM.M.tm.Γ k
  | .inr (.inl k) => P.tm.Γ k
  | .inr (.inr _) => Bool
abbrev LW := OM.M.tm.Λ ⊕ (P.tm.Λ ⊕ Glue)
abbrev SW := (OM.M.tm.σ × P.tm.σ) × Option Bool
abbrev Code := TM2.Stmt (GW OM P) (LW OM P) (SW OM P)
abbrev CW := TM2.Cfg (GW OM P) (LW OM P) (SW OM P)

def pack (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool) :
    ∀ k, List (GW OM P k)
  | .inl k => sO k
  | .inr (.inl k) => sP k
  | .inr (.inr _) => sT

variable {OM P}

lemma updO (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool)
    (k : OM.M.tm.K) (v : List (OM.M.tm.Γ k)) :
    update (pack OM P sO sP sT) (.inl k) v = pack OM P (update sO k v) sP sT := by
  funext i
  rcases i with i | i | i
  · by_cases h : i = k
    · subst i; simp [pack]
    · simp [pack, update, h]
  · simp [pack]
  · simp [pack]

lemma updP (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool)
    (k : P.tm.K) (v : List (P.tm.Γ k)) :
    update (pack OM P sO sP sT) (.inr (.inl k)) v = pack OM P sO (update sP k v) sT := by
  funext i
  rcases i with i | i | i
  · simp [pack]
  · by_cases h : i = k
    · subst i; simp [pack]
    · simp [pack, update, h]
  · simp [pack]

lemma updT (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool)
    (v : List Bool) :
    update (pack OM P sO sP sT) (.inr (.inr ())) v = pack OM P sO sP v := by
  funext i
  rcases i with i | i | i
  · simp [pack]
  · simp [pack]
  · simp [pack]

variable (OM P)

def trO : TM2.Stmt OM.M.tm.Γ OM.M.tm.Λ OM.M.tm.σ → Code OM P
  | .push k f q => .push (.inl k) (fun s => f s.1.1) (trO q)
  | .peek k f q => .peek (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (trO q)
  | .pop k f q => .pop (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (trO q)
  | .load f q => .load (fun s => ((f s.1.1, s.1.2), s.2)) (trO q)
  | .branch f q r => .branch (fun s => f s.1.1) (trO q) (trO r)
  | .goto f => .goto (fun s => .inl (f s.1.1))
  | .halt => .halt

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

abbrev tmpK : KW OM P := .inr (.inr ())

def prog : LW OM P → Code OM P
  | .inl l => @ite _ (l = OM.ask) (OM.decEqΛ l OM.ask) (.goto (fun _ => .inr (.inr .g0)))
      (trO OM P (OM.M.tm.m l))
  | .inr (.inl l) => trP OM P (P.tm.m l)
  | .inr (.inr .g0) => mv OM P (.inl OM.qs) (tmpK OM P) OM.qsAlphabet (fun a => a)
      (.inr (.inr .g0)) (.inr (.inr .g1))
  | .inr (.inr .g1) => mv OM P (tmpK OM P) (.inr (.inl P.tm.k₀)) (fun a => a) P.inputAlphabet.symm
      (.inr (.inr .g1)) (.inr (.inl P.tm.main))
  | .inr (.inr .g2) => mv OM P (.inr (.inl P.tm.k₁)) (tmpK OM P) P.outputAlphabet (fun a => a)
      (.inr (.inr .g2)) (.inr (.inr .g3))
  | .inr (.inr .g3) => mv OM P (tmpK OM P) (.inl OM.qs) (fun a => a) OM.qsAlphabet.symm
      (.inr (.inr .g3)) (.inl OM.resume)

def W : Machine where
  tm := { K := KW OM P, k₀ := .inl OM.M.tm.k₀, k₁ := .inl OM.M.tm.k₁, Γ := GW OM P,
          Λ := LW OM P, main := .inl OM.M.tm.main, σ := SW OM P,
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

def liftO (c : OCfg OM) (w : P.tm.σ) (o : Option Bool) (sP : ∀ k, List (P.tm.Γ k))
    (sT : List Bool) : CW OM P :=
  ⟨c.l.map Sum.inl, ((c.var, w), o), pack OM P c.stk sP sT⟩

def locP : Option P.tm.Λ → Option (LW OM P)
  | none => some (.inr (.inr .g2))
  | some l => some (.inr (.inl l))

def liftP (u : OM.M.tm.σ) (sO : ∀ k, List (OM.M.tm.Γ k)) (c : P.tm.Cfg) (sT : List Bool) :
    CW OM P :=
  ⟨locP OM P c.l, ((u, c.var), none), pack OM P sO c.stk sT⟩

variable {OM P}

lemma trO_step (q : TM2.Stmt OM.M.tm.Γ OM.M.tm.Λ OM.M.tm.σ) (v : OM.M.tm.σ) (w : P.tm.σ)
    (o : Option Bool) (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool) :
    TM2.stepAux (trO OM P q) ((v, w), o) (pack OM P sO sP sT) =
      liftO OM P (TM2.stepAux q v sO) w o sP sT := by
  induction q generalizing v sO with
  | push k f q ih => simp only [trO, TM2.stepAux, updO]; exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => simp only [trO, TM2.stepAux, updO]; exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ih jh => cases h : f v <;> simp [trO, TM2.stepAux, h, ih, jh]
  | goto f => rfl
  | halt => rfl

lemma trP_step (q : TM2.Stmt P.tm.Γ P.tm.Λ P.tm.σ) (u : OM.M.tm.σ) (v : P.tm.σ)
    (sO : ∀ k, List (OM.M.tm.Γ k)) (sP : ∀ k, List (P.tm.Γ k)) (sT : List Bool) :
    TM2.stepAux (trP OM P q) ((u, v), none) (pack OM P sO sP sT) =
      liftP OM P u sO (TM2.stepAux q v sP) sT := by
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

lemma simP (u : OM.M.tm.σ) (sO : ∀ k, List (OM.M.tm.Γ k)) (sT : List Bool)
    (n : ℕ) (c d : P.tm.Cfg) (hr : (flip Option.bind P.tm.step)^[n] (some c) = some d) :
    Reach (stepW OM P) n (liftP OM P u sO c sT) (liftP OM P u sO d sT) := by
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
      have hstep : stepW OM P (liftP OM P u sO ⟨some l, v, os⟩ sT) = some (liftP OM P u sO t sT) :=
        congrArg some (trP_step _ u v sO os sT)
      exact ((Reach.one hstep).trans (ih t hr)).mono (by omega)

lemma call_run (O : List Bool → List Bool) (c : OCfg OM) (hc : c.l = some OM.ask) (n : ℕ)
    (hP : TM2OutputsInTime P.tm (((c.stk OM.qs).map OM.qsAlphabet).map P.inputAlphabet.invFun)
      (some ((O ((c.stk OM.qs).map OM.qsAlphabet)).map P.outputAlphabet.invFun)) n) :
    Reach (stepW OM P)
      (2 * (c.stk OM.qs).length + 2 * (O ((c.stk OM.qs).map OM.qsAlphabet)).length + n + 5)
      (liftO OM P c P.tm.initialState none (fun _ => []) [])
      (liftO OM P ⟨some OM.resume, c.var, update c.stk OM.qs
        ((O ((c.stk OM.qs).map OM.qsAlphabet)).map OM.qsAlphabet.symm)⟩
        P.tm.initialState none (fun _ => []) []) := by
  obtain ⟨l, v, sO⟩ := c
  simp only at hc; subst hc
  simp only at hP ⊢
  set q := (sO OM.qs).map OM.qsAlphabet with hq
  set r := O q with hr
  have h0 : Reach (stepW OM P) 1 (liftO OM P ⟨some OM.ask, v, sO⟩ P.tm.initialState none
      (fun _ => []) [])
      ⟨some (.inr (.inr .g0)), ((v, P.tm.initialState), none), pack OM P sO (fun _ => []) []⟩ := by
    apply Reach.one
    simp [liftO, stepW, TM2.step, prog, TM2.stepAux]
  have h1 := mv_run (OM := OM) (P := P) (a := .inl OM.qs) (b := tmpK OM P) (by simp)
    OM.qsAlphabet (fun a => a) (.inr (.inr .g0)) (.inr (.inr .g1)) rfl (v, P.tm.initialState)
    (sO OM.qs) (pack OM P sO (fun _ => []) []) rfl
  simp only [updO, updT, pack] at h1
  have h2 := mv_run (OM := OM) (P := P) (a := tmpK OM P) (b := .inr (.inl P.tm.k₀)) (by simp)
    (fun a => a) P.inputAlphabet.symm (.inr (.inr .g1)) (.inr (.inl P.tm.main)) rfl
    (v, P.tm.initialState) _ (pack OM P (update sO OM.qs []) (fun _ => [])
      ((List.map ((fun a => a) ∘ OM.qsAlphabet) (sO OM.qs)).reverse ++ [])) rfl
  simp only [updP, updT, pack] at h2
  have e2 : (⟨some (.inr (.inl P.tm.main)), ((v, P.tm.initialState), none),
      pack OM P (update sO OM.qs [])
          (update (fun x => []) P.tm.k₀
            ((List.map (⇑P.inputAlphabet.symm ∘ fun a => a)
                  ((List.map ((fun a => a) ∘ ⇑OM.qsAlphabet) (sO OM.qs)).reverse ++ [])).reverse ++
              []))
          []⟩ : CW OM P) =
      liftP OM P v (update sO OM.qs []) (initList P.tm (q.map P.inputAlphabet.invFun)) [] := by
    simp [liftP, locP, init_stk, hq, List.map_reverse, Function.comp_def] <;> exact ⟨rfl, rfl⟩
  rw [e2] at h2
  have h3 := simP (OM := OM) (P := P) v (update sO OM.qs []) [] _ _ _ hP.evals_in_steps
  have h4 := mv_run (OM := OM) (P := P) (a := .inr (.inl P.tm.k₁)) (b := tmpK OM P) (by simp)
    P.outputAlphabet (fun a => a) (.inr (.inr .g2)) (.inr (.inr .g3)) rfl
    (v, P.tm.initialState) _ (pack OM P (update sO OM.qs [])
      (update (fun _ => []) P.tm.k₁ (r.map P.outputAlphabet.invFun)) []) rfl
  simp only [updP, updT, pack, update_idem, update_self] at h4
  rw [show update (fun _ => []) P.tm.k₁ [] = (fun _ => [] : ∀ k, List (P.tm.Γ k)) from
    upd_nil _] at h4
  have e3 : liftP OM P v (update sO OM.qs []) (haltList P.tm (r.map P.outputAlphabet.invFun)) [] =
      ⟨some (.inr (.inr .g2)), ((v, P.tm.initialState), none), pack OM P (update sO OM.qs [])
      (update (fun _ => []) P.tm.k₁ (r.map P.outputAlphabet.invFun)) []⟩ := by
    simp [liftP, locP, halt_stk] <;> exact ⟨rfl, rfl⟩
  simp only [Option.map_some] at h3
  rw [e3] at h3
  have h5 := mv_run (OM := OM) (P := P) (a := tmpK OM P) (b := .inl OM.qs) (by simp)
    (fun a => a) OM.qsAlphabet.symm (.inr (.inr .g3)) (.inl OM.resume) rfl
    (v, P.tm.initialState) _ (pack OM P (update sO OM.qs []) (fun _ => [])
      ((List.map ((fun a => a) ∘ ⇑P.outputAlphabet) (List.map P.outputAlphabet.invFun r)).reverse
        ++ [])) rfl
  simp only [updO, updT, pack, update_idem] at h5
  have e5 : (⟨some (.inl OM.resume), ((v, P.tm.initialState), none), pack OM P (update sO OM.qs
      ((List.map (⇑OM.qsAlphabet.symm ∘ fun a => a) ((List.map ((fun a => a) ∘ ⇑P.outputAlphabet)
        (List.map P.outputAlphabet.invFun r)).reverse ++ [])).reverse ++ update sO OM.qs [] OM.qs))
      (fun _ => []) []⟩ : CW OM P) =
      liftO OM P ⟨some OM.resume, v, update sO OM.qs (List.map (⇑OM.qsAlphabet.symm) r)⟩
        P.tm.initialState none (fun x => []) [] := by
    simp [liftO, List.map_reverse, Function.comp_def]
  rw [e5] at h5
  refine ((((h0.trans h1).trans h2).trans (h3.mono hP.steps_le_m)).trans (h4.trans h5)).mono ?_
  simp [hq]
  omega

lemma plain_step (c c' : OCfg OM) (hc : c.l ≠ some OM.ask) (h : OM.M.tm.step c = some c') :
    stepW OM P (liftO OM P c P.tm.initialState none (fun _ => []) []) =
      some (liftO OM P c' P.tm.initialState none (fun _ => []) []) := by
  obtain ⟨l, v, sO⟩ := c
  cases l with
  | none => exact absurd h (by simp [FinTM2.step, TM2.step])
  | some l =>
    have hl : l ≠ OM.ask := fun e => hc (by simp [e])
    have h' : TM2.stepAux (OM.M.tm.m l) v sO = c' := Option.some.inj h
    change some (TM2.stepAux (prog OM P (.inl l)) _ _) = _
    simp only [prog, if_neg hl]
    rw [trO_step, h']

lemma pack_nil : pack OM P (fun _ => []) (fun _ => []) [] = fun _ => [] := by
  funext k; rcases k with k | k | k <;> rfl

lemma main_run (O : List Bool → List Bool) (x : List Bool) (steps C : ℕ) (hC : 1 ≤ C)
    (hG : ∀ j < steps, ∀ c : OCfg OM, oRun OM O x j = some c → c.l = some OM.ask →
      ∃ n, 2 * (c.stk OM.qs).length + 2 * (O ((c.stk OM.qs).map OM.qsAlphabet)).length + n + 5
        ≤ C ∧ Nonempty (TM2OutputsInTime P.tm
          (((c.stk OM.qs).map OM.qsAlphabet).map P.inputAlphabet.invFun)
          (some ((O ((c.stk OM.qs).map OM.qsAlphabet)).map P.outputAlphabet.invFun)) n)) :
    ∀ j ≤ steps, ∀ c, oRun OM O x j = some c →
      Reach (stepW OM P) (j * C)
        (liftO OM P (initList OM.M.tm (x.map OM.M.inputAlphabet.symm)) P.tm.initialState none
          (fun _ => []) [])
        (liftO OM P c P.tm.initialState none (fun _ => []) []) := by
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
        exact (hr.trans ((call_run O d hl n hP).mono hn)).mono (by rw [Nat.succ_mul])
      · simp only [oStep, hl] at hc
        exact (hr.trans (Reach.one (plain_step d c hl hc))).mono (by rw [Nat.succ_mul]; omega)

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

end
end HMBinPacking.BooleanSubstitution

open HMBinPacking HMBinPacking.BooleanSubstitution in
theorem PackingCallTrace.inline (A : HMBinPacking.OracleMachine) (S : Turing.TM2ComputableAux Bool Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ), ∀ (O : List Bool → List Bool)
      (x y : List Bool) (t Q N : ℕ), (∃ steps ≤ t, HMBinPacking.oRun A O x steps =
        some (Turing.haltList A.M.tm (y.map A.M.outputAlphabet.symm)) ∧
        ∀ j < steps, ∀ cfg : HMBinPacking.OCfg A, HMBinPacking.oRun A O x j=some cfg → cfg.l=some A.ask →
          (cfg.stk A.qs).length ≤ Q ∧ HMBinPacking.OutputsWithin S ((cfg.stk A.qs).map A.qsAlphabet)
            (O ((cfg.stk A.qs).map A.qsAlphabet)) N) →
      HMBinPacking.OutputsWithin M x y (a * (t + 1) * (N + Q + 1)) := by
  let a := 2 * growth S + 5
  refine ⟨W A S,a,?_⟩
  intro O x y t Q N hr
  obtain ⟨steps,hst,he,hq⟩ := hr
  let R := Q + N * growth S
  let C := 2*Q+2*R+N+5
  have key := main_run (OM := A) (P := S) O x steps C (by dsimp [C]; omega)
    (fun j hj c hc hl => by
      obtain ⟨hlen,hrun⟩ := hq j hj c hc hl
      let q := (c.stk A.qs).map A.qsAlphabet
      have hql : q.length ≤ Q := by simpa [q] using hlen
      have hres : (O q).length ≤ R := (outputLength S hrun).trans (Nat.add_le_add_right hql _)
      refine ⟨N,?_,hrun⟩
      change 2 * (c.stk A.qs).length + 2 * (O q).length + N + 5 ≤ C
      dsimp only [C]; omega) steps le_rfl _ he
  have hi : initList (W A S).tm (x.map (W A S).inputAlphabet.invFun) =
      liftO A S (initList A.M.tm (x.map A.M.inputAlphabet.symm)) S.tm.initialState none
        (fun _ => []) [] := by
    apply TM2.Cfg.mk.injEq .. |>.mpr
    refine ⟨rfl, rfl, (init_stk (W A S).tm _).trans ?_⟩
    rw [init_stk, ← updO, pack_nil]
    rfl
  have hf : liftO A S (haltList A.M.tm (y.map A.M.outputAlphabet.symm)) S.tm.initialState none
        (fun _ => []) [] = haltList (W A S).tm (y.map (W A S).outputAlphabet.invFun) := by
    apply TM2.Cfg.mk.injEq .. |>.mpr
    refine ⟨rfl, rfl, Eq.trans ?_ (halt_stk (W A S).tm _).symm⟩
    rw [halt_stk, ← updO, pack_nil]
    rfl
  rw [← hi,hf] at key
  obtain ⟨j,hj,hit⟩ := key
  have hcost : C ≤ a * (N + Q + 1) := by dsimp only [a,C,R]; nlinarith [Nat.zero_le (growth S * Q)]
  refine ⟨⟨⟨j,hit⟩,hj.trans ?_⟩⟩
  calc
    steps*C ≤ (t+1)*(a*(N+Q+1)) := Nat.mul_le_mul (by omega) hcost
    _ = _ := by ring

end
section

/-! The finite-state transport is adapted from the Apache-2.0 Prove2Me proof
of IntConeFPT.oracle_loop. Here every public word is Boolean and the time
and query bounds use HMBinPacking's ordinary and oracle TM2 semantics. -/
set_option autoImplicit false

open Turing HMBinPacking Function

namespace PackingBooleanDialog

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

inductive Aux | qs | ta | tb
  deriving DecidableEq

instance : Fintype Aux := ⟨{.qs, .ta, .tb}, fun x => by cases x <;> simp⟩

inductive WL | start | mark | U | U2 | V | ask | R | R2 | R3 | R4
  deriving DecidableEq

instance : Fintype WL :=
  ⟨{.start, .mark, .U, .U2, .V, .ask, .R, .R2, .R3, .R4}, fun x => by cases x <;> simp⟩

variable (M : Turing.TM2ComputableAux Bool Bool)

abbrev Key := M.tm.K ⊕ Aux
@[reducible] def GG : Key M → Type
  | .inl k => M.tm.Γ k
  | .inr _ => Bool
abbrev Lab := M.tm.Λ ⊕ WL
abbrev St := M.tm.σ × Option Bool
abbrev Code := TM2.Stmt (GG M) (Lab M) (St M)

def pack (s : ∀ k, List (M.tm.Γ k)) (qs ta tb : List Bool) : ∀ k, List (GG M k)
  | .inl k => s k
  | .inr .qs => qs
  | .inr .ta => ta
  | .inr .tb => tb

lemma upd_inl (s : ∀ k, List (M.tm.Γ k)) (qs ta tb : List Bool) (k : M.tm.K) (v : List (M.tm.Γ k)) :
    update (pack M s qs ta tb) (.inl k) v = pack M (update s k v) qs ta tb := by
  funext i; rcases i with i | a
  · by_cases h : i = k
    · subst i; simp [pack]
    · simp [pack, update, h]
  · cases a <;> rfl

lemma upd_qs (s : ∀ k, List (M.tm.Γ k)) (qs ta tb w : List Bool) :
    update (pack M s qs ta tb) (.inr .qs) w = pack M s w ta tb := by
  funext i; rcases i with i | a
  · rfl
  · cases a <;> rfl

lemma upd_ta (s : ∀ k, List (M.tm.Γ k)) (qs ta tb w : List Bool) :
    update (pack M s qs ta tb) (.inr .ta) w = pack M s qs w tb := by
  funext i; rcases i with i | a
  · rfl
  · cases a <;> rfl

lemma upd_tb (s : ∀ k, List (M.tm.Γ k)) (qs ta tb w : List Bool) :
    update (pack M s qs ta tb) (.inr .tb) w = pack M s qs ta w := by
  funext i; rcases i with i | a
  · rfl
  · cases a <;> rfl

def tr : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → Code M
  | .push k f q => .push (.inl k) (fun v => f v.1) (tr q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (tr q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (tr q)
  | .load f q => .load (fun v => (f v.1, v.2)) (tr q)
  | .branch f q r => .branch (fun v => f v.1) (tr q) (tr r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .mark)

def loc : Option M.tm.Λ → Option (Lab M)
  | none => some (.inr .mark)
  | some l => some (.inl l)

def liftCfg (c : M.tm.Cfg) (qs ta tb : List Bool) : TM2.Cfg (GG M) (Lab M) (St M) :=
  ⟨loc M c.l, (c.var, none), pack M c.stk qs ta tb⟩

lemma trStep (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (s : ∀ k, List (M.tm.Γ k))
    (qs ta tb : List Bool) :
    TM2.stepAux (tr M q) (v, none) (pack M s qs ta tb) =
      liftCfg M (TM2.stepAux q v s) qs ta tb := by
  induction q generalizing v s with
  | push k f q ih =>
      simp only [tr, TM2.stepAux, upd_inl]
      exact ih v (update s k (f v :: s k))
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
      simp only [tr, TM2.stepAux, upd_inl, pack]
      exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ih jh => cases h : f v <;> simp [tr, TM2.stepAux, h, ih, jh]
  | goto f => rfl
  | halt => rfl

def prog : Lab M → Code M
  | .inl l => tr M (M.tm.m l)
  | .inr .start =>
      .push (.inl M.tm.k₀) (fun _ => M.inputAlphabet.symm false) (.goto fun _ => .inl M.tm.main)
  | .inr .mark =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.branch (fun v => v.2 == some false)
          (.load (fun v => (v.1, none)) (.goto fun _ => .inr .U))
          (.load (fun v => (v.1, none)) .halt))
  | .inr .U =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.branch (fun v => v.2 == some true) (.goto fun _ => .inr .U2)
          (.branch (fun v => v.2 == some false) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .V))
            (.load (fun v => (v.1, none)) .halt)))
  | .inr .U2 =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.push (.inr .ta) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .U)))
  | .inr .V =>
      .pop (.inr .ta) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .qs) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .V)))
          (.goto fun _ => .inr .ask))
  | .inr .ask => .halt
  | .inr .R =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .ta) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R)))
          (.goto fun _ => .inr .R2))
  | .inr .R2 =>
      .pop (.inr .qs) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .tb) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R2)))
          (.goto fun _ => .inr .R3))
  | .inr .R3 =>
      .pop (.inr .tb) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.symm (v.2.getD true))
            (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R3)))
          (.push (.inl M.tm.k₀) (fun _ => M.inputAlphabet.symm false) (.goto fun _ => .inr .R4)))
  | .inr .R4 =>
      .pop (.inr .ta) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.symm (v.2.getD true))
            (.push (.inl M.tm.k₀) (fun _ => M.inputAlphabet.symm true)
              (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R4))))
          (.goto fun _ => .inl M.tm.main))

abbrev loopMachine : Turing.TM2ComputableAux Bool Bool where
  tm :=
    { K := Key M
      k₀ := .inl M.tm.k₀
      k₁ := .inl M.tm.k₁
      Γ := GG M
      Λ := Lab M
      main := .inr .start
      σ := St M
      initialState := (M.tm.initialState, none)
      m := prog M }
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

noncomputable def loopOM : OracleMachine where
  M := loopMachine M
  qs := .inr .qs
  qsAlphabet := Equiv.refl _
  ask := .inr .ask
  resume := .inr .R
  decEqΛ := Classical.decEq _

variable (O : List Bool → List Bool)

abbrev OC := OCfg (loopOM M)

abbrev mk (l : Lab M) (v : St M) (stk : ∀ k, List (GG M k)) : OC M := ⟨some l, v, stk⟩

noncomputable def oIt (n : ℕ) (c : Option (OC M)) : Option (OC M) :=
  (flip Option.bind (oStep (loopOM M) O))^[n] c

def Reach (G : List Bool → Prop) (c c' : OC M) (m : ℕ) : Prop :=
  oIt M O m (some c) = some c' ∧
    ∀ j < m, ∀ e : OC M, oIt M O j (some c) = some e → e.l = some (.inr .ask) →
      G (e.stk (.inr .qs))

lemma oIt_add (m n : ℕ) (c : Option (OC M)) : oIt M O (n + m) c = oIt M O n (oIt M O m c) := by
  unfold oIt; rw [Function.iterate_add_apply]

lemma Reach.refl (G : List Bool → Prop) (c : OC M) : Reach M O G c c 0 :=
  ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

lemma Reach.trans {G : List Bool → Prop} {c c' c'' : OC M} {m n : ℕ}
    (h1 : Reach M O G c c' m) (h2 : Reach M O G c' c'' n) : Reach M O G c c'' (m + n) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, oIt_add, h1.1, h2.1]
  · intro j hj e he hl
    by_cases hjm : j < m
    · exact h1.2 j hjm e he hl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + m := ⟨j - m, by omega⟩
      rw [oIt_add, h1.1] at he
      exact h2.2 j' (by omega) e he hl

lemma Reach.step_na {G : List Bool → Prop} {c c' : OC M} (h : oStep (loopOM M) O c = some c')
    (hl : c.l ≠ some (.inr .ask)) : Reach M O G c c' 1 := by
  refine ⟨h, ?_⟩
  intro j hj e he hle
  obtain rfl : j = 0 := by omega
  have : e = c := (Option.some.inj he).symm
  subst this
  exact absurd hle hl

lemma oStep_na (c : OC M) (hl : c.l ≠ some (.inr .ask)) :
    oStep (loopOM M) O c = (loopMachine M).tm.step c := by
  unfold oStep
  exact if_neg hl

lemma oStep_lab (L : Lab M) (hL : L ≠ .inr .ask) (v : St M) (stk : ∀ k, List (GG M k)) :
    oStep (loopOM M) O (mk M L v stk) = some (TM2.stepAux (prog M L) v stk) := by
  rw [oStep_na M O _ (fun h => hL (Option.some.inj h))]
  rfl

/-- one step from a non-ask label -/
lemma Reach.lab {G : List Bool → Prop} (L : Lab M) (hL : L ≠ .inr .ask) (v : St M)
    (stk : ∀ k, List (GG M k)) (c' : OC M) (h : TM2.stepAux (prog M L) v stk = c') :
    Reach M O G (mk M L v stk) c' 1 :=
  Reach.step_na M O (by rw [oStep_lab M O L hL]; exact congrArg some h) (fun h' => hL (Option.some.inj h'))

lemma nullIt : ∀ n, (flip Option.bind M.tm.step)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact nullIt n

lemma sim (G : List Bool → Prop) (qs ta tb : List Bool) :
    ∀ n (c d : M.tm.Cfg), (flip Option.bind M.tm.step)^[n] (some c) = some d → (∃ l, c.l = some l) ∨ n = 0 →
      Reach M O G (liftCfg M c qs ta tb) (liftCfg M d qs ta tb) n
  | 0, c, d, h, _ => by
      have he : c = d := Option.some.inj h
      subst d
      exact Reach.refl M O G _
  | n + 1, c, d, h, _ => by
      rw [Function.iterate_succ_apply] at h
      rcases c with ⟨l, v, s⟩
      cases l with
      | none =>
          change (flip Option.bind M.tm.step)^[n] none = some d at h
          rw [nullIt] at h
          contradiction
      | some l =>
          change (flip Option.bind M.tm.step)^[n] (some (TM2.stepAux (M.tm.m l) v s)) = some d at h
          have h1 : Reach M O G (liftCfg M ⟨some l, v, s⟩ qs ta tb)
              (liftCfg M (TM2.stepAux (M.tm.m l) v s) qs ta tb) 1 :=
            Reach.lab M O (.inl l) (by simp) (v, none) _ _ (trStep M _ v s qs ta tb)
          have h2 : Reach M O G (liftCfg M (TM2.stepAux (M.tm.m l) v s) qs ta tb) (liftCfg M d qs ta tb) n := by
            cases n with
            | zero =>
                have he : TM2.stepAux (M.tm.m l) v s = d := Option.some.inj h
                rw [he]; exact Reach.refl M O G _
            | succ n =>
                refine sim G qs ta tb (n + 1) _ d h (Or.inl ?_)
                rcases hc : TM2.stepAux (M.tm.m l) v s with ⟨l', v', s'⟩
                cases l' with
                | none =>
                    rw [hc, Function.iterate_succ_apply] at h
                    change (flip Option.bind M.tm.step)^[n] none = some d at h
                    rw [nullIt] at h
                    contradiction
                | some l' => exact ⟨l', rfl⟩
          have := Reach.trans M O h1 h2
          rwa [Nat.add_comm] at this

end PackingBooleanDialog

set_option autoImplicit false

open Turing HMBinPacking Function

namespace PackingBooleanDialog

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : Turing.TM2ComputableAux Bool Bool) (O : List Bool → List Bool) (G : List Bool → Prop)

/-- stacks of `M` holding only an output word -/
def H (w : List Bool) : ∀ k, List (M.tm.Γ k) :=
  update (fun _ => []) M.tm.k₁ (w.map M.outputAlphabet.symm)

/-- stacks of `M` holding only an input word -/
def I (w : List Bool) : ∀ k, List (M.tm.Γ k) :=
  update (fun _ => []) M.tm.k₀ (w.map M.inputAlphabet.symm)

lemma H_k1 (w : List Bool) : H M w M.tm.k₁ = w.map M.outputAlphabet.symm := by simp [H]
lemma H_upd (w w' : List Bool) : update (H M w) M.tm.k₁ (w'.map M.outputAlphabet.symm) = H M w' := by
  simp [H]
lemma I_k0 (w : List Bool) : I M w M.tm.k₀ = w.map M.inputAlphabet.symm := by simp [I]
lemma I_upd (w w' : List Bool) : update (I M w) M.tm.k₀ (w'.map M.inputAlphabet.symm) = I M w' := by
  simp [I]
lemma H_nil : H M [] = fun _ => [] := by
  funext k; by_cases h : k = M.tm.k₁ <;> simp [H, h]
lemma I_nil : I M [] = fun _ => [] := by
  funext k; by_cases h : k = M.tm.k₀ <;> simp [I, h]

variable (v1 : M.tm.σ)

lemma U_zero (b : Bool) (w qs ta tb : List Bool) :
    Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (true :: b :: w)) qs ta tb))
      (mk M (.inr .U) (v1, none) (pack M (H M w) qs (b :: ta) tb)) 2 := by
  have h1 : Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (true :: b :: w)) qs ta tb))
      (mk M (.inr .U2) (v1, some true) (pack M (H M (b :: w)) qs ta tb)) 1 := by
    apply Reach.lab M O (.inr .U) (by simp)
    simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
      Equiv.apply_symm_apply, upd_inl]
    rw [show (M.outputAlphabet.symm b :: List.map (⇑M.outputAlphabet.symm) w) =
      (b :: w).map M.outputAlphabet.symm from rfl, H_upd]
    rfl
  have h2 : Reach M O G (mk M (.inr .U2) (v1, some true) (pack M (H M (b :: w)) qs ta tb))
      (mk M (.inr .U) (v1, none) (pack M (H M w) qs (b :: ta) tb)) 1 := by
    apply Reach.lab M O (.inr .U2) (by simp)
    simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
      Equiv.apply_symm_apply, upd_inl, H_upd, upd_ta, Option.getD_some]
    rfl
  exact Reach.trans M O h1 h2

lemma U_loop (q rest qs tb : List Bool) : ∀ ta : List Bool,
    Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (q.flatMap (fun a => [true, a]) ++ rest)) qs ta tb))
      (mk M (.inr .U) (v1, none) (pack M (H M rest) qs (q.reverse ++ ta) tb)) (2 * q.length) := by
  induction q with
  | nil => intro ta; exact Reach.refl M O G _
  | cons a q ih =>
    intro ta
    have h1 := U_zero M O G v1 a (q.flatMap (fun a => [true, a]) ++ rest) qs ta tb
    have h2 := ih (a :: ta)
    have := Reach.trans M O h1 h2
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc,
      List.length_cons] at this ⊢
    rw [show 2 * (q.length + 1) = 2 + 2 * q.length by ring]
    exact this

lemma U_one (w qs ta tb : List Bool) :
    Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (false :: w)) qs ta tb))
      (mk M (.inr .V) (v1, none) (pack M (H M w) qs ta tb)) 1 := by
  apply Reach.lab M O (.inr .U) (by simp)
  simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, upd_inl, H_upd]
  rfl

lemma markDone (w : List Bool) :
    Reach M O G (mk M (.inr .mark) (v1, none) (pack M (H M (true :: w)) [] [] []))
      (⟨none, (v1, none), pack M (H M w) [] [] []⟩ : OC M) 1 := by
  apply Reach.lab M O (.inr .mark) (by simp)
  simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, upd_inl, H_upd]
  rfl

lemma markMore (w : List Bool) :
    Reach M O G (mk M (.inr .mark) (v1, none) (pack M (H M (false :: w)) [] [] []))
      (mk M (.inr .U) (v1, none) (pack M (H M w) [] [] [])) 1 := by
  apply Reach.lab M O (.inr .mark) (by simp)
  simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, upd_inl, H_upd]
  rfl

lemma V_loop (s : ∀ k, List (M.tm.Γ k)) (tb : List Bool) : ∀ ta qs : List Bool,
    Reach M O G (mk M (.inr .V) (v1, none) (pack M s qs ta tb))
      (mk M (.inr .ask) (v1, none) (pack M s (ta.reverse ++ qs) [] tb)) (ta.length + 1) := by
  intro ta
  induction ta with
  | nil =>
    intro qs
    apply Reach.lab M O (.inr .V) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_ta]
    rfl
  | cons a ta ih =>
    intro qs
    have h1 : Reach M O G (mk M (.inr .V) (v1, none) (pack M s qs (a :: ta) tb))
        (mk M (.inr .V) (v1, none) (pack M s (a :: qs) ta tb)) 1 := by
      apply Reach.lab M O (.inr .V) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_ta, upd_qs, Option.getD_some]
      rfl
    have := Reach.trans M O h1 (ih (a :: qs))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show ta.length + 1 + 1 = 1 + (ta.length + 1) by ring]
    exact this

lemma ask_step (s : ∀ k, List (M.tm.Γ k)) (q ta tb : List Bool) (v : St M) (hG : G q) :
    Reach M O G (mk M (.inr .ask) v (pack M s q ta tb))
      (mk M (.inr .R) v (pack M s (O q) ta tb)) 1 := by
  refine ⟨?_, ?_⟩
  · show oStep (loopOM M) O (mk M (.inr .ask) v (pack M s q ta tb)) = _
    have h : oStep (loopOM M) O (mk M (.inr .ask) v (pack M s q ta tb)) =
        some ⟨some (.inr .R), v, update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id)⟩ := by
      unfold oStep
      exact if_pos rfl
    refine h.trans (congrArg some ?_)
    show (⟨some (.inr .R), v, _⟩ : OC M) = ⟨some (.inr .R), v, _⟩
    congr 1
    funext i
    rcases i with i | a
    · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inl i) = _
      refine (Function.update_of_ne (by simp) _ _).trans ?_
      rfl
    · cases a
      · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inr .qs) = _
        rw [Function.update_self, List.map_id, List.map_id]
        rfl
      · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inr .ta) = _
        refine (Function.update_of_ne (by simp) _ _).trans ?_
        rfl
      · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inr .tb) = _
        refine (Function.update_of_ne (by simp) _ _).trans ?_
        rfl
  · intro j hj e he _
    obtain rfl : j = 0 := by omega
    have : e = mk M (.inr .ask) v (pack M s q ta tb) := (Option.some.inj he).symm
    subst this
    exact hG

lemma R_loop (qs tb : List Bool) : ∀ st ta : List Bool,
    Reach M O G (mk M (.inr .R) (v1, none) (pack M (H M st) qs ta tb))
      (mk M (.inr .R2) (v1, none) (pack M (H M []) qs (st.reverse ++ ta) tb)) (st.length + 1) := by
  intro st
  induction st with
  | nil =>
    intro ta
    apply Reach.lab M O (.inr .R) (by simp)
    simp only [prog, TM2.stepAux, pack, H_k1, List.map_nil, List.head?_nil, List.tail_nil, Option.map_none,
      upd_inl]
    rw [show ([] : List (M.tm.Γ M.tm.k₁)) = ([] : List Bool).map M.outputAlphabet.symm from rfl, H_upd]
    rfl
  | cons a st ih =>
    intro ta
    have h1 : Reach M O G (mk M (.inr .R) (v1, none) (pack M (H M (a :: st)) qs ta tb))
        (mk M (.inr .R) (v1, none) (pack M (H M st) qs (a :: ta) tb)) 1 := by
      apply Reach.lab M O (.inr .R) (by simp)
      simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Equiv.apply_symm_apply, upd_inl, H_upd, upd_ta, Option.getD_some]
      rfl
    have := Reach.trans M O h1 (ih (a :: ta))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show st.length + 1 + 1 = 1 + (st.length + 1) by ring]
    exact this

lemma R2_loop (s : ∀ k, List (M.tm.Γ k)) (ta : List Bool) : ∀ qs tb : List Bool,
    Reach M O G (mk M (.inr .R2) (v1, none) (pack M s qs ta tb))
      (mk M (.inr .R3) (v1, none) (pack M s [] ta (qs.reverse ++ tb))) (qs.length + 1) := by
  intro qs
  induction qs with
  | nil =>
    intro tb
    apply Reach.lab M O (.inr .R2) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_qs]
    rfl
  | cons a qs ih =>
    intro tb
    have h1 : Reach M O G (mk M (.inr .R2) (v1, none) (pack M s (a :: qs) ta tb))
        (mk M (.inr .R2) (v1, none) (pack M s qs ta (a :: tb))) 1 := by
      apply Reach.lab M O (.inr .R2) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_qs, upd_tb, Option.getD_some]
      rfl
    have := Reach.trans M O h1 (ih (a :: tb))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show qs.length + 1 + 1 = 1 + (qs.length + 1) by ring]
    exact this

lemma R3_loop (qs ta : List Bool) : ∀ tb w : List Bool,
    Reach M O G (mk M (.inr .R3) (v1, none) (pack M (I M w) qs ta tb))
      (mk M (.inr .R4) (v1, none) (pack M (I M (false :: (tb.reverse ++ w))) qs ta [])) (tb.length + 1) := by
  intro tb
  induction tb with
  | nil =>
    intro w
    apply Reach.lab M O (.inr .R3) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_tb, upd_inl, I_k0]
    rw [show M.inputAlphabet.symm false :: List.map (⇑M.inputAlphabet.symm) w =
      (false :: w).map M.inputAlphabet.symm from rfl, I_upd]
    rfl
  | cons a tb ih =>
    intro w
    have h1 : Reach M O G (mk M (.inr .R3) (v1, none) (pack M (I M w) qs ta (a :: tb)))
        (mk M (.inr .R3) (v1, none) (pack M (I M (a :: w)) qs ta tb)) 1 := by
      apply Reach.lab M O (.inr .R3) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_tb, upd_inl, I_k0,
        Option.getD_some]
      rw [show M.inputAlphabet.symm a :: List.map (⇑M.inputAlphabet.symm) w =
        (a :: w).map M.inputAlphabet.symm from rfl, I_upd]
      rfl
    have := Reach.trans M O h1 (ih (a :: w))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show tb.length + 1 + 1 = 1 + (tb.length + 1) by ring]
    exact this

lemma R4_loop (qs tb : List Bool) : ∀ ta w : List Bool,
    Reach M O G (mk M (.inr .R4) (v1, none) (pack M (I M w) qs ta tb))
      (mk M (.inl M.tm.main) (v1, none)
        (pack M (I M (ta.reverse.flatMap (fun a => [true, a]) ++ w)) qs [] tb)) (ta.length + 1) := by
  intro ta
  induction ta with
  | nil =>
    intro w
    apply Reach.lab M O (.inr .R4) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_ta]
    rfl
  | cons a ta ih =>
    intro w
    have h1 : Reach M O G (mk M (.inr .R4) (v1, none) (pack M (I M w) qs (a :: ta) tb))
        (mk M (.inr .R4) (v1, none) (pack M (I M (true :: a :: w)) qs ta tb)) 1 := by
      apply Reach.lab M O (.inr .R4) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_ta, upd_inl, I_k0,
        Option.getD_some]
      rw [show M.inputAlphabet.symm a :: List.map (⇑M.inputAlphabet.symm) w =
        (a :: w).map M.inputAlphabet.symm from rfl, I_upd, I_k0,
        show M.inputAlphabet.symm true :: List.map (⇑M.inputAlphabet.symm) (a :: w) =
        (true :: a :: w).map M.inputAlphabet.symm from rfl, I_upd]
      rfl
    have := Reach.trans M O h1 (ih (true :: a :: w))
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
      List.cons_append, List.nil_append, List.length_cons, List.append_nil] at this ⊢
    rw [show ta.length + 1 + 1 = 1 + (ta.length + 1) by ring]
    exact this

end PackingBooleanDialog

set_option autoImplicit false

open Turing HMBinPacking Function

namespace PackingBooleanDialog

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : Turing.TM2ComputableAux Bool Bool) (O : List Bool → List Bool) (G : List Bool → Prop)

def fr (x y : List Bool) : List Bool := x.flatMap (fun a => [true, a]) ++ false :: y

/-- configuration at the start of a round -/
abbrev roundCfg (σ : List Bool) : OC M :=
  mk M (.inl M.tm.main) (M.tm.initialState, none) (pack M (I M σ) [] [] [])

lemma initList_stk (σ : List Bool) : (initList M.tm (σ.map M.inputAlphabet.invFun)).stk = I M σ := by
  funext k
  by_cases h : k = M.tm.k₀
  · subst h; simp [initList, I]
  · simp [initList, I, h]

lemma haltList_stk (u : List Bool) : (haltList M.tm (u.map M.outputAlphabet.invFun)).stk = H M u := by
  funext k
  by_cases h : k = M.tm.k₁
  · subst h; simp [haltList, H]
  · simp [haltList, H, h]

lemma lift_init (σ : List Bool) :
    liftCfg M (initList M.tm (σ.map M.inputAlphabet.invFun)) [] [] [] = roundCfg M σ := by
  show (⟨loc M (some M.tm.main), (M.tm.initialState, none),
    pack M (initList M.tm (σ.map M.inputAlphabet.invFun)).stk [] [] []⟩ : OC M) = _
  rw [initList_stk]
  rfl

lemma lift_halt (u : List Bool) :
    liftCfg M (haltList M.tm (u.map M.outputAlphabet.invFun)) [] [] [] =
      mk M (.inr .mark) (M.tm.initialState, none) (pack M (H M u) [] [] []) := by
  show (⟨loc M none, (M.tm.initialState, none),
    pack M (haltList M.tm (u.map M.outputAlphabet.invFun)).stk [] [] []⟩ : OC M) = _
  rw [haltList_stk]
  rfl

lemma loop_halt_stk (out : List Bool) :
    (haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)).stk =
      pack M (H M out) [] [] [] := by
  funext i
  rcases i with i | a
  · by_cases h : i = M.tm.k₁
    · subst h; simp [haltList, pack, H]
    · simp [haltList, pack, H, h]
  · cases a <;> simp [haltList, pack]

lemma loop_init_stk (inp : List Bool) :
    (initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm)).stk =
      pack M (I M inp) [] [] [] := by
  funext i
  rcases i with i | a
  · by_cases h : i = M.tm.k₀
    · subst h; simp [initList, pack, I]
    · simp [initList, pack, I, h]
  · cases a <;> simp [initList, pack]

theorem round (σ q st : List Bool) (n : ℕ)
    (hrun : (flip Option.bind M.tm.step)^[n] (some (initList M.tm (σ.map M.inputAlphabet.invFun))) =
      some (haltList M.tm ((false :: fr q st).map M.outputAlphabet.invFun)))
    (hG : G q) :
    Reach M O G (roundCfg M σ) (roundCfg M (fr st (O q)))
      ((n+1) + (2 * q.length + (1 + ((q.length + 1) + (1 + ((st.length + 1) + (((O q).length + 1) +
        (((O q).length + 1) + (st.length + 1))))))))) := by
  have h0 := sim M O G [] [] [] n _ _ hrun (Or.inl ⟨M.tm.main, rfl⟩)
  rw [lift_init, lift_halt] at h0
  have h0' := Reach.trans M O h0 (markMore M O G M.tm.initialState (fr q st))
  have h1 := U_loop M O G M.tm.initialState q (false :: st) [] [] []
  have h2 := U_one M O G M.tm.initialState st [] (q.reverse ++ []) []
  have h3 := V_loop M O G M.tm.initialState (H M st) [] (q.reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
  have h4 := ask_step M O G (H M st) q [] [] (M.tm.initialState, none) hG
  have h5 := R_loop M O G M.tm.initialState (O q) [] st []
  simp only [List.append_nil] at h1 h5
  rw [H_nil, ← I_nil] at h5
  have h6 := R2_loop M O G M.tm.initialState (I M []) st.reverse (O q) []
  have h7 := R3_loop M O G M.tm.initialState [] st.reverse ((O q).reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h6 h7
  have h8 := R4_loop M O G M.tm.initialState [] [] st.reverse (false :: O q)
  simp only [List.reverse_reverse, List.length_reverse] at h8
  exact Reach.trans M O h0' (Reach.trans M O h1 (Reach.trans M O h2 (Reach.trans M O h3
    (Reach.trans M O h4 (Reach.trans M O h5 (Reach.trans M O h6 (Reach.trans M O h7 h8)))))))

theorem lastRound (σ out : List Bool) (n : ℕ)
    (hrun : (flip Option.bind M.tm.step)^[n] (some (initList M.tm (σ.map M.inputAlphabet.invFun))) =
      some (haltList M.tm ((true :: out).map M.outputAlphabet.invFun))) :
    Reach M O G (roundCfg M σ)
      (haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)) (n + 1) := by
  have h0 := sim M O G [] [] [] n _ _ hrun (Or.inl ⟨M.tm.main, rfl⟩)
  rw [lift_init, lift_halt] at h0
  have h1 := markDone M O G M.tm.initialState out
  have hfin : (⟨none, (M.tm.initialState, none), pack M (H M out) [] [] []⟩ : OC M) =
      haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm) := by
    show (⟨none, (M.tm.initialState, none), pack M (H M out) [] [] []⟩ : OC M) =
      ⟨none, (M.tm.initialState, none),
        (haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)).stk⟩
    rw [loop_halt_stk]
  rw [hfin] at h1
  exact Reach.trans M O h0 h1

theorem startStep (inp : List Bool) :
    Reach M O G (initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm))
      (roundCfg M (false :: inp)) 1 := by
  have hinit : initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm) =
      mk M (.inr .start) (M.tm.initialState, none) (pack M (I M inp) [] [] []) := by
    show (⟨some (.inr .start), (M.tm.initialState, none),
      (initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm)).stk⟩ : OC M) = _
    rw [loop_init_stk]
  rw [hinit]
  apply Reach.lab M O (.inr .start) (by simp)
  simp only [prog, TM2.stepAux, pack, upd_inl, I_k0]
  rw [show M.inputAlphabet.symm false :: List.map (⇑M.inputAlphabet.symm) inp =
    (false :: inp).map M.inputAlphabet.symm from rfl, I_upd]
  rfl

end PackingBooleanDialog

open Turing HMBinPacking Function PackingBooleanDialog

theorem PackingCallTrace.compile (M : Turing.TM2ComputableAux Bool Bool) :
    let frame := fun (x y : List Bool) => x.flatMap (fun b => [true,b]) ++ false::y
    ∃ OM : HMBinPacking.OracleMachine,
      ∀ (O : List Bool → List Bool) (inp out : List Bool) (R T Q S : ℕ) (allowed : List Bool → Prop)
        (σ q st : ℕ → List Bool), σ 0 = false::inp →
        (∀ i < R, HMBinPacking.OutputsWithin M (σ i) (false::frame (q i) (st i)) T ∧
          (q i).length ≤ Q ∧ (st i).length ≤ S ∧ (O (q i)).length ≤ S ∧ allowed (q i) ∧
          σ (i+1) = frame (st i) (O (q i))) →
        HMBinPacking.OutputsWithin M (σ R) (true::out) T →
        ∃ steps ≤ (R+1)*(T+3*Q+4*S+12)+1,
          oRun OM O inp steps=some (haltList OM.M.tm (out.map OM.M.outputAlphabet.symm)) ∧
          ∀ j<steps, ∀ cfg : OCfg OM, oRun OM O inp j=some cfg → cfg.l=some OM.ask →
            (cfg.stk OM.qs).length≤Q ∧ allowed ((cfg.stk OM.qs).map OM.qsAlphabet) := by
  intro frame
  refine ⟨loopOM M,?_⟩
  intro O inp out R T Q S allowed σ q st hstart rounds last
  let G := fun w : List Bool=>w.length≤Q ∧ allowed w
  let B := T+3*Q+4*S+12
  have run (x y : List Bool) (h : OutputsWithin M x y T) :
      ∃ n ≤ T, (flip Option.bind M.tm.step)^[n] (some (initList M.tm (x.map M.inputAlphabet.invFun))) =
        some (haltList M.tm (y.map M.outputAlphabet.invFun)) := by
    obtain ⟨w⟩:=h; exact ⟨w.steps,w.steps_le_m,w.evals_in_steps⟩
  have roundsReach (i : ℕ) (hi : i≤R) : ∃ n ≤ i*B, Reach M O G (roundCfg M (σ 0)) (roundCfg M (σ i)) n := by
    induction i with
    | zero => exact ⟨0,by simp,Reach.refl M O G _⟩
    | succ i ih =>
      obtain ⟨nn,hN,hp⟩:= ih (by omega)
      obtain ⟨hw,hq,hs,ha,hallowed,hnext⟩:=rounds i (by omega)
      obtain ⟨j,hj,hr⟩ := run _ _ hw
      have rr := round M O G (σ i) (q i) (st i) j hr ⟨hq,hallowed⟩
      change σ (i+1)=fr (st i) (O (q i)) at hnext
      rw [←hnext] at rr
      refine ⟨_,?_,Reach.trans M O hp rr⟩
      rw [show (i+1)*B=i*B+B by ring]; dsimp only [B] at *; omega
  obtain ⟨n,hn,hp⟩:=roundsReach R le_rfl
  obtain ⟨j,hj,hr⟩:=run _ _ last
  have finish:=lastRound M O G (σ R) out j hr
  have start:=startStep M O G inp
  rw [←hstart] at start
  have h:= Reach.trans M O start (Reach.trans M O hp finish)
  refine ⟨_,?_,h.1,?_⟩
  rotate_left
  · intro j hj cfg hr hl
    have hq:=h.2 j hj cfg hr hl
    have hmap (w : List Bool) : allowed w → allowed (w.map id) := by simp
    exact ⟨hq.1,hmap _ hq.2⟩
  change 1+(n+(j+1)) ≤ (R+1)*B+1
  rw [show (R+1)*B=R*B+B by ring]; dsimp only [B] at *; omega

end

theorem solution (C S : Turing.TM2ComputableAux Bool Bool) :
    let frame := fun (x y : List Bool) => x.flatMap (fun b => [true,b]) ++ false::y
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ),
      ∀ (O : List Bool → List Bool) (inp out : List Bool) (R T Q L N : ℕ)
        (σ q st : ℕ → List Bool), σ 0 = false::inp →
        (∀ i < R, HMBinPacking.OutputsWithin C (σ i) (false::frame (q i) (st i)) T ∧
          (q i).length ≤ Q ∧ (st i).length ≤ L ∧ (O (q i)).length ≤ L ∧
          HMBinPacking.OutputsWithin S (q i) (O (q i)) N ∧ σ (i+1) = frame (st i) (O (q i))) →
        HMBinPacking.OutputsWithin C (σ R) (true::out) T →
        HMBinPacking.OutputsWithin M inp out (a*((R+1)*(T+3*Q+4*L+12)+2)*(N+Q+1)) := by
  intro frame
  obtain ⟨OM,hOM⟩:=PackingCallTrace.compile C
  obtain ⟨M,a,hm⟩:=PackingCallTrace.inline OM S
  refine ⟨M,a,?_⟩
  intro O inp out R T Q L N σ q st hz hs hf
  exact hm O inp out _ Q N (hOM O inp out R T Q L (fun z=>HMBinPacking.OutputsWithin S z (O z) N) σ q st hz hs hf)
