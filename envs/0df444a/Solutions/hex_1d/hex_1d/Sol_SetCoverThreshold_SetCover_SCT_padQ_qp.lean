-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.padQ_qp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:00.998024+00:00
-- url     : https://prove2.me/submissions/2f7ad5ad-ca29-4545-85e0-0ada14fbe459

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_2a.hex_98.Def_CookPvsNP_StackMacros
import Theorems.hex_73.hex_c0.Thm_CookPvsNP_stack_setup
import Theorems.hex_24.hex_55.Thm_CookPvsNP_stack_run
import Theorems.hex_9d.hex_81.Thm_CookPvsNP_stack_cleanup
import Theorems.hex_89.hex_bd.Thm_CookPvsNP_stack_output
import Theorems.hex_53.hex_14.Thm_CookPvsNP_tm_run_eq_of_halting
import Theorems.hex_ca.hex_86.Thm_CookPvsNP_stack_program_correct
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_PAD

open CookPvsNP

private theorem initial_rep {K A Q : Type} [DecidableEq K]
    (P : StackMachine K A Q) (ki : K) (w : List A) :
    StackRep (w.map (stackInitialCol ki) ++ [stackZero]) (P.init ki w).store := by
  intro k
  by_cases hk : k = ki
  · simp [StackMachine.init, hk, stackPad, stackInitialCol, stackZero,
      List.map_map, Function.comp_def]
  · simp [StackMachine.init, hk, stackPad, stackInitialCol, stackZero,
      List.map_map, Function.comp_def, List.replicate_succ']

/-- General-time compilation of a stack machine to a Cook machine. -/
theorem stack_time {K A Q : Type} [Fintype K] [Fintype A] [Fintype Q]
    [DecidableEq K] [DecidableEq A] [DecidableEq Q]
    (P : StackMachine K A Q) (ki ko : K) (w : List A) (m : ℕ)
    (hd : P.done ((P.step^[m]) (P.init ki w)).state = true) (T : ℕ)
    (hT : 6 * (w.length + m + 2) ^ 2 ≤ T) :
    (stackTM P ki ko).HaltsWithin T (w.map stackInput) ∧
    (stackTM P ki ko).output ((stackTM P ki ko).run T ((stackTM P ki ko).init (w.map stackInput))) =
      (((P.step^[m]) (P.init ki w)).store ko).map (some ∘ stackOutput) := by
  classical
  let M := stackTM P ki ko
  let r := w.map (stackInitialCol ki) ++ [stackZero]
  have hlen : r.length = w.length + 1 := by simp [r]
  let c := (P.step^[m]) (P.init ki w)
  obtain ⟨t, r', ht, hn, hpos, hrep, hr⟩ :=
    stack_run P ki ko m (P.init ki w) r (by simp [r]) (initial_rep P ki w)
  have hs := stack_setup P ki ko w
  cases r' with
  | nil => simp at hpos
  | cons x xs =>
    have hc := stack_cleanup P ki ko c.state x xs hd
    let out := (x :: xs).map (fun v => (v ko).map (StackSym.output (K := K))) ++ [none]
    let final : Cfg (StackSym K A) (StackQ K A Q) :=
      ⟨.accept, [some .origin], out.headD none, out.tail⟩
    let N := (2 * (x :: xs).length + 2) + (t + (2 * w.length + 4))
    have hall : M.run N (M.init (w.map stackInput)) = final := by
      have h1 := (congrArg (M.run t) hs).trans hr
      have h2 := (congrArg (M.run (2 * (x :: xs).length + 2)) h1).trans hc
      unfold TM.run at h2 ⊢
      dsimp only [M, stackTM] at h2 ⊢
      dsimp only [N]
      rw [Function.iterate_add_apply _ (2 * (x :: xs).length + 2) (t + (2 * w.length + 4)),
        Function.iterate_add_apply _ t (2 * w.length + 4)]
      exact h2
    have hN : N ≤ T := by
      apply le_trans _ hT
      rw [hlen] at hn ht
      unfold stackTime at ht
      dsimp only [N]
      nlinarith
    have hf : M.IsHalting final := by simp [TM.IsHalting, M, stackTM, final]
    have hlong : M.run T (M.init (w.map stackInput)) = final := by
      rw [show T = (T - N) + N by omega]
      unfold TM.run at hall ⊢
      dsimp only [M, stackTM] at hall ⊢
      rw [Function.iterate_add_apply, hall]
      exact tm_run_eq_of_halting M final hf _
    constructor
    · change M.IsHalting (M.run _ _)
      rw [hlong]
      exact hf
    · change M.output (M.run _ _) = _
      rw [hlong]
      exact stack_output P ki ko (x :: xs) c.store hrep

/-- General-time compilation of a structured stack program. -/
theorem prog_time {K A : Type} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (p : StackProg K A) (ki ko : K) (w : List A) (t : K → List A) (m : ℕ)
    (h : p.Exec (fun j => if j = ki then w else []) t m) (T : ℕ)
    (hT : 6 * (w.length + m + 2) ^ 2 ≤ T) :
    (stackTM p.machine ki ko).HaltsWithin T (w.map stackInput) ∧
    (stackTM p.machine ki ko).output
        ((stackTM p.machine ki ko).run T ((stackTM p.machine ki ko).init (w.map stackInput))) =
      (t ko).map (some ∘ stackOutput) := by
  obtain ⟨l, hl, he⟩ := stack_program_correct h
  have hinit : p.machine.init ki w = ⟨p.entry, fun j => if j = ki then w else []⟩ := rfl
  have hst : (p.machine.step^[m]) (p.machine.init ki w) = ⟨l, t⟩ := by rw [hinit, he]
  have hd : p.machine.done ((p.machine.step^[m]) (p.machine.init ki w)).state = true := by
    rw [hst]; exact hl
  have := stack_time p.machine ki ko w m hd T hT
  rw [hst] at this
  exact this


/-! ### Generic stack programs -/

section generic
variable {K A : Type} [DecidableEq K]

theorem seq_ex {p q : StackProg K A} {s t u : K → List A} {a b : ℕ}
    (h1 : ∃ n ≤ a, p.Exec s t n) (h2 : ∃ m ≤ b, q.Exec t u m) :
    ∃ k ≤ a + 1 + b, (StackProg.seq p q).Exec s u k := by
  obtain ⟨n, hn, e1⟩ := h1
  obtain ⟨m, hm, e2⟩ := h2
  exact ⟨n + 1 + m, by omega, StackProg.Exec.seq e1 e2⟩

theorem exec_congr {p : StackProg K A} {s t t' : K → List A} {n : ℕ}
    (h : p.Exec s t n) (e : t = t') : p.Exec s t' n := e ▸ h

def mapAct (src : K) (g : K → A → Option A) (h : K → Option A) (k : K) : StackAct A :=
  if k = src then .pop else
    match h src with
    | some a => (match g k a with | some b => .push b | none => .keep)
    | none => .keep

def mapProg (src : K) (g : K → A → Option A) : StackProg K A :=
  .loop (fun h => (h src).isSome) (.act (mapAct src g))

def mapStore (src : K) (g : K → A → Option A) (s : K → List A) (k : K) : List A :=
  if k = src then [] else ((s src).filterMap (g k)).reverse ++ s k

theorem map_exec (src : K) (g : K → A → Option A) :
    ∀ (l : List A) (s : K → List A), s src = l →
      (mapProg src g).Exec s (mapStore src g s) (3 * l.length + 1) := by
  intro l
  induction l with
  | nil =>
    intro s hs
    have : mapStore src g s = s := by
      funext k; by_cases hk : k = src
      · subst hk; simp [mapStore, hs]
      · simp [mapStore, hk, hs]
    rw [this]
    exact StackProg.Exec.loopFalse (by simp [hs])
  | cons a l ih =>
    intro s hs
    let s1 := StackProg.applyAct (mapAct src g) s
    have h1 : s1 src = l := by simp [s1, StackProg.applyAct, mapAct, hs, StackAct.apply]
    have e := ih s1 h1
    have hst : mapStore src g s1 = mapStore src g s := by
      funext k
      by_cases hk : k = src
      · simp [mapStore, hk]
      · simp only [mapStore, hk, if_false, h1, hs]
        simp only [s1, StackProg.applyAct, mapAct, hk, if_false, hs, List.head?_cons]
        cases hg : g k a <;> simp [hg, StackAct.apply]
    have := StackProg.Exec.loopTrue (test := fun h => (h src).isSome) (p := .act (mapAct src g))
      (by simp [hs]) (StackProg.Exec.act (mapAct src g) s) (hst ▸ e)
    rw [show 3 * (a :: l).length + 1 = 1 + 1 + 1 + (3 * l.length + 1) by simp; ring]
    exact this

def skipProg : StackProg K A := .act (fun _ _ => .keep)

theorem skip_exec (s : K → List A) : (skipProg : StackProg K A).Exec s s 1 := by
  have := StackProg.Exec.act (fun (_ : K → Option A) (_ : K) => (StackAct.keep : StackAct A)) s
  exact exec_congr this (by funext k; simp [StackProg.applyAct, StackAct.apply])

theorem pop_exec (src : K) (s : K → List A) :
    (popProg src : StackProg K A).Exec s (Function.update s src (s src).tail) 1 := by
  have := StackProg.Exec.act (fun (_ : K → Option A) (k : K) =>
    if k = src then (StackAct.pop : StackAct A) else .keep) s
  refine exec_congr this ?_
  funext k; by_cases hk : k = src
  · subst hk; simp [StackProg.applyAct, StackAct.apply]
  · simp [StackProg.applyAct, StackAct.apply, hk]

theorem push_exec (dst : K) (z : A) (s : K → List A) :
    (pushProg dst z : StackProg K A).Exec s (Function.update s dst (z :: s dst)) 1 := by
  have := StackProg.Exec.act (fun (_ : K → Option A) (k : K) =>
    if k = dst then (StackAct.push z : StackAct A) else .keep) s
  refine exec_congr this ?_
  funext k; by_cases hk : k = dst
  · subst hk; simp [StackProg.applyAct, StackAct.apply]
  · simp [StackProg.applyAct, StackAct.apply, hk]

/-- One halving round: `B` receives `⌊|A|/2⌋` copies of `z`, `A` is emptied. -/
def halfProg (Ak Bk : K) (z : A) : StackProg K A :=
  .loop (fun h => (h Ak).isSome)
    (.seq (popProg Ak) (.branch (fun h => (h Ak).isSome) (.seq (popProg Ak) (pushProg Bk z)) skipProg))

theorem half_exec (Ak Bk : K) (z : A) (hAB : Ak ≠ Bk) :
    ∀ n (s : K → List A), (s Ak).length = n →
      ∃ t ≤ 8 * n + 1, (halfProg Ak Bk z).Exec s
        (Function.update (Function.update s Ak []) Bk (List.replicate (n / 2) z ++ s Bk)) t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs
  match hl : s Ak, hs with
  | [], hs =>
    simp at hs; subst hs
    refine ⟨1, by omega, exec_congr (StackProg.Exec.loopFalse (by simp [hl])) ?_⟩
    funext k
    by_cases h1 : k = Bk
    · subst h1; simp
    · by_cases h2 : k = Ak
      · subst h2; simp [h1, hl]
      · simp [h1, h2]
  | [a], hs =>
    simp at hs; subst hs
    let s1 := Function.update s Ak []
    have e1 : (popProg Ak : StackProg K A).Exec s s1 1 := by
      have := pop_exec Ak s; rw [hl] at this; exact this
    have e2 : (StackProg.branch (fun h => (h Ak).isSome) (.seq (popProg Ak) (pushProg Bk z))
        skipProg : StackProg K A).Exec s1 s1 (1 + 1) :=
      StackProg.Exec.branchFalse (by simp [s1]) (skip_exec s1)
    have e3 : (halfProg Ak Bk z).Exec s1 s1 1 := StackProg.Exec.loopFalse (by simp [s1])
    refine ⟨1 + (1 + 1 + (1 + 1)) + 1 + 1, by omega,
      exec_congr (StackProg.Exec.loopTrue (by simp [hl]) (StackProg.Exec.seq e1 e2) e3) ?_⟩
    funext k
    by_cases h1 : k = Bk
    · subst h1; simp [s1, hAB.symm]
    · simp [s1, h1]
  | a :: b :: l, hs =>
    simp at hs
    let s1 := Function.update s Ak (b :: l)
    let s2 := Function.update s1 Ak l
    let s3 := Function.update s2 Bk (z :: s2 Bk)
    have e1 : (popProg Ak : StackProg K A).Exec s s1 1 := by
      have := pop_exec Ak s; rw [hl] at this; exact this
    have e2a : (popProg Ak : StackProg K A).Exec s1 s2 1 := by
      have := pop_exec Ak s1; simp only [s1, Function.update_self] at this; exact this
    have e2 : (StackProg.branch (fun h => (h Ak).isSome) (.seq (popProg Ak) (pushProg Bk z))
        skipProg : StackProg K A).Exec s1 s3 (1 + (1 + 1 + 1)) :=
      StackProg.Exec.branchTrue (by simp [s1]) (StackProg.Exec.seq e2a (push_exec Bk z s2))
    have hl3 : (s3 Ak).length = l.length := by simp [s3, s2, s1, hAB]
    obtain ⟨t, ht, e3⟩ := ih l.length (by omega) s3 hl3
    refine ⟨1 + (1 + 1 + (1 + (1 + 1 + 1))) + 1 + t, by omega,
      exec_congr (StackProg.Exec.loopTrue (by simp [hl]) (StackProg.Exec.seq e1 e2) e3) ?_⟩
    funext k
    have hn : n / 2 = l.length / 2 + 1 := by omega
    by_cases h1 : k = Bk
    · subst h1
      simp [s3, s2, s1, hAB.symm, hn, List.replicate_succ']
    · by_cases h2 : k = Ak
      · subst h2; simp [s3, s2, s1, h1]
      · simp [s3, s2, s1, h1, h2]


theorem log_step (b : ℕ) (hb : 0 < b) : Nat.log 2 (2 * b) = Nat.log 2 (2 * (b / 2)) + 1 := by
  have h1 : Nat.log 2 (2 * b) = Nat.log 2 b + 1 := by
    rw [mul_comm]; exact Nat.log_mul_base (by norm_num) (by omega)
  rw [h1]
  rcases Nat.lt_or_ge b 2 with h | h
  · have : b = 1 := by omega
    subst this; simp
  · have h2 : Nat.log 2 (2 * (b / 2)) = Nat.log 2 (b / 2) + 1 := by
      rw [mul_comm]; exact Nat.log_mul_base (by norm_num) (by omega)
    have h3 : Nat.log 2 (b / 2) = Nat.log 2 b - 1 := Nat.log_div_base 2 b
    have h4 : 0 < Nat.log 2 b := Nat.log_pos (by norm_num) h
    omega

/-- Logarithm loop: while `B` is nonempty, push a mark on `L` and halve `B` (via `A`). -/
def logLoop (Bk Ak Lk : K) (z : A) : StackProg K A :=
  .loop (fun h => (h Bk).isSome)
    (.seq (pushProg Lk z) (.seq (mapProg Bk (fun k _ => if k = Ak then some z else none))
      (halfProg Ak Bk z)))

theorem log_exec (Bk Ak Lk : K) (z : A) (hAB : Ak ≠ Bk) (hAL : Ak ≠ Lk) (hBL : Bk ≠ Lk) :
    ∀ b (s : K → List A), (s Bk).length = b → s Ak = [] →
      ∃ t ≤ 20 * (b + 1) ^ 2, (logLoop Bk Ak Lk z).Exec s
        (Function.update (Function.update s Bk []) Lk
          (List.replicate (Nat.log 2 (2 * b)) z ++ s Lk)) t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro s hs hA
  rcases Nat.eq_zero_or_pos b with h0 | hb
  · subst h0
    have hB : s Bk = [] := List.eq_nil_of_length_eq_zero hs
    refine ⟨1, by nlinarith, exec_congr (StackProg.Exec.loopFalse (by simp [hB])) ?_⟩
    funext k
    by_cases h1 : k = Lk
    · subst h1; simp
    · by_cases h2 : k = Bk
      · subst h2; simp [h1, hB]
      · simp [h1, h2]
  · let g : K → A → Option A := fun k _ => if k = Ak then some z else none
    let s1 := Function.update s Lk (z :: s Lk)
    let s2 := mapStore Bk g s1
    have e1 := push_exec Lk z s
    have hs1 : s1 Bk = s Bk := by simp [s1, hBL]
    have e2 := map_exec Bk g (s Bk) s1 hs1
    have hs2A : (s2 Ak).length = b := by
      simp [s2, mapStore, hAB, g, s1, hAL, hA, hBL, hs]
    obtain ⟨t3, ht3, e3⟩ := half_exec Ak Bk z hAB b s2 hs2A
    let s3 := Function.update (Function.update s2 Ak []) Bk (List.replicate (b / 2) z ++ s2 Bk)
    have hs3B : (s3 Bk).length = b / 2 := by simp [s3, s2, mapStore]
    have hs3A : s3 Ak = [] := by simp [s3, hAB]
    obtain ⟨t4, ht4, e4⟩ := ih (b / 2) (by omega) s3 hs3B hs3A
    have hloop := StackProg.Exec.loopTrue (test := fun h => (h Bk).isSome)
      (by simp [← List.length_pos_iff, hs, hb] : (fun h => (h Bk).isSome) (fun j => (s j).head?) = true)
      (StackProg.Exec.seq e1 (StackProg.Exec.seq e2 e3)) e4
    refine ⟨_, ?_, exec_congr hloop ?_⟩
    · rw [hs] at *
      have hq : 2 * (b / 2) ≤ b := Nat.mul_div_le b 2
      nlinarith
    · have hl := log_step b hb
      funext k
      by_cases h1 : k = Lk
      · subst h1
        simp [s3, s2, s1, mapStore, hAL.symm, hBL.symm, g, hl, List.replicate_succ']
      · by_cases h2 : k = Bk
        · subst h2; simp [s3, h1]
        · by_cases h3 : k = Ak
          · subst h3; simp [s3, h1, h2, hA]
          · simp [s3, s2, s1, mapStore, h1, h2, h3, g]

/-- `n`-fold repetition. -/
def repP : ℕ → StackProg K A → StackProg K A
  | 0, _ => skipProg
  | n + 1, p => .seq p (repP n p)

theorem rep_exec (p : StackProg K A) (a : ℕ) :
    ∀ n (f : ℕ → K → List A), (∀ i < n, ∃ t ≤ a, p.Exec (f i) (f (i + 1)) t) →
      ∃ t ≤ n * (a + 1) + 1, (repP n p).Exec (f 0) (f n) t := by
  intro n
  induction n with
  | zero => intro f _; exact ⟨1, by omega, skip_exec _⟩
  | succ n ih =>
    intro f hf
    obtain ⟨t1, ht1, e1⟩ := hf 0 (by omega)
    obtain ⟨t2, ht2, e2⟩ := ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))
    refine ⟨t1 + 1 + t2, ?_, StackProg.Exec.seq e1 e2⟩
    rw [Nat.succ_mul]; omega

theorem loop_exec (test : (K → Option A) → Bool) (p : StackProg K A) (a : ℕ) :
    ∀ n (f : ℕ → K → List A), (∀ i < n, ∃ t ≤ a, p.Exec (f i) (f (i + 1)) t) →
      (∀ i < n, test (fun j => (f i j).head?) = true) →
      test (fun j => (f n j).head?) = false →
      ∃ t ≤ n * (a + 2) + 1, (StackProg.loop test p).Exec (f 0) (f n) t := by
  intro n
  induction n with
  | zero => intro f _ _ hn; exact ⟨1, by omega, StackProg.Exec.loopFalse hn⟩
  | succ n ih =>
    intro f hf ht hn
    obtain ⟨t1, ht1, e1⟩ := hf 0 (by omega)
    obtain ⟨t2, ht2, e2⟩ := ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))
      (fun i hi => ht (i + 1) (by omega)) hn
    refine ⟨1 + t1 + 1 + t2, ?_, StackProg.Exec.loopTrue (ht 0 (by omega)) e1 e2⟩
    rw [Nat.succ_mul]; omega

end generic


theorem exec_congr2 {K A : Type} {p : StackProg K A} {s s' t t' : K → List A} {n : ℕ}
    (h : p.Exec s t n) (e1 : s = s') (e2 : t = t') : p.Exec s' t' n := e1 ▸ e2 ▸ h

theorem filterMap_const_some {α β : Type} (l : List α) (b : β) :
    l.filterMap (fun _ => some b) = List.replicate l.length b := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.replicate_succ]

theorem filterMap_const_none {α β : Type} (l : List α) :
    l.filterMap (fun _ => (none : Option β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem filterMap_some' {α : Type} (l : List α) : l.filterMap (fun a => some a) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]


/-! ### The padding program -/

section pad
variable {S : Type}

abbrev Sto (S : Type) := Fin 11 → List (Option S)

def mk (T N B A L1 L2 E R O : List (Option S)) : Sto S := ![[], T, N, B, A, L1, L2, E, R, O, []]

abbrev RR (S : Type) (k : ℕ) : List (Option S) := List.replicate k none

def gIn (k : Fin 11) (a : Option S) : Option (Option S) :=
  if k = 1 then some a else if k = 2 then some none else none

def gAll (t k : Fin 11) (_ : Option S) : Option (Option S) := if k = t then some none else none

def gOut (k : Fin 11) (a : Option S) : Option (Option S) := if k = 9 then some a else none

def mulProg : StackProg (Fin 11) (Option S) :=
  .loop (fun h => (h 8).isSome) (.seq (popProg 8) (copyProg 2 4 10))

theorem mul_exec (n r : ℕ) (T L1 L2 E O : List (Option S)) :
    ∃ t ≤ r * (6 * n + 7) + 1, (mulProg (S := S)).Exec (mk T (RR S n) [] [] L1 L2 E (RR S r) O)
      (mk T (RR S n) [] (RR S (r * n)) L1 L2 E [] O) t := by
  let f : ℕ → Sto S := fun j => mk T (RR S n) [] (RR S (j * n)) L1 L2 E (RR S (r - j)) O
  have hb : ∀ i < r, ∃ t ≤ 6 * n + 5,
      (StackProg.seq (popProg 8) (copyProg 2 4 10) : StackProg (Fin 11) (Option S)).Exec
        (f i) (f (i + 1)) t := by
    intro i hi
    have e1 := pop_exec (8 : Fin 11) (f i)
    have e2 := stack_copy (2 : Fin 11) 4 10 (by decide) (by decide) (by decide)
      (Function.update (f i) 8 (f i 8).tail) (by simp [f, mk])
    refine ⟨_, ?_, exec_congr (StackProg.Exec.seq e1 e2) ?_⟩
    · simp [f, mk]; omega
    · funext k
      have h1 : (i + 1) * n = n + i * n := by ring
      have h2 : r - (i + 1) = r - i - 1 := by omega
      fin_cases k <;> simp [f, mk, h1, h2, List.tail_replicate]
  have ht : ∀ i < r, (fun h => (h (8 : Fin 11)).isSome) (fun j => (f i j).head?) = true := by
    intro i hi; simp [f, mk]; omega
  have hf : (fun h => (h (8 : Fin 11)).isSome) (fun j => (f r j).head?) = false := by simp [f, mk]
  obtain ⟨t, htt, e⟩ := loop_exec (fun h => (h (8 : Fin 11)).isSome) _ _ r f hb ht hf
  refine ⟨t, htt, exec_congr2 e ?_ ?_⟩
  · funext k; fin_cases k <;> simp [f, mk]
  · funext k; fin_cases k <;> simp [f, mk]


def powBody : StackProg (Fin 11) (Option S) :=
  .seq (popProg 7) (.seq mulProg (mapProg 4 (gAll 8)))

def powLoop : StackProg (Fin 11) (Option S) := .loop (fun h => (h 7).isSome) powBody

theorem pow_exec (n e : ℕ) (T L1 L2 O : List (Option S)) :
    ∃ t ≤ e * ((n + 1) ^ e * (9 * n + 7) + 7) + 1,
      (powLoop (S := S)).Exec (mk T (RR S n) [] [] L1 L2 (RR S e) (RR S 1) O)
        (mk T (RR S n) [] [] L1 L2 [] (RR S (n ^ e)) O) t := by
  let f : ℕ → Sto S := fun i => mk T (RR S n) [] [] L1 L2 (RR S (e - i)) (RR S (n ^ i)) O
  have hb : ∀ i < e, ∃ t ≤ (n + 1) ^ e * (9 * n + 7) + 5,
      (powBody (S := S)).Exec (f i) (f (i + 1)) t := by
    intro i hi
    have e1 := pop_exec (7 : Fin 11) (f i)
    have e1' : (popProg 7 : StackProg (Fin 11) (Option S)).Exec (f i)
        (mk T (RR S n) [] [] L1 L2 (RR S (e - i - 1)) (RR S (n ^ i)) O) 1 := by
      refine exec_congr e1 ?_
      funext k; fin_cases k <;> simp [f, mk, List.tail_replicate]
    obtain ⟨t2, ht2, e2⟩ := mul_exec n (n ^ i) T L1 L2 (RR S (e - i - 1)) O
    have e3 := map_exec (4 : Fin 11) (gAll 8) (RR S (n ^ i * n))
      (mk T (RR S n) [] (RR S (n ^ i * n)) L1 L2 (RR S (e - i - 1)) [] O) (by simp [mk])
    refine ⟨_, ?_, exec_congr (StackProg.Exec.seq e1' (StackProg.Exec.seq e2 e3)) ?_⟩
    · have hP : n ^ i ≤ (n + 1) ^ e :=
        le_trans (Nat.pow_le_pow_left (by omega) i) (Nat.pow_le_pow_right (by omega) hi.le)
      simp only [List.length_replicate]
      nlinarith
    · funext k
      have h2 : e - (i + 1) = e - i - 1 := by omega
      fin_cases k <;> simp [f, mk, mapStore, gAll, h2, filterMap_const_some, filterMap_const_none,
        pow_succ]
  have ht : ∀ i < e, (fun h => (h (7 : Fin 11)).isSome) (fun j => (f i j).head?) = true := by
    intro i hi; simp [f, mk]; omega
  have hf : (fun h => (h (7 : Fin 11)).isSome) (fun j => (f e j).head?) = false := by simp [f, mk]
  obtain ⟨t, htt, e'⟩ := loop_exec (fun h => (h (7 : Fin 11)).isSome) _ _ e f hb ht hf
  refine ⟨t, le_trans htt (by nlinarith), exec_congr2 e' ?_ ?_⟩
  · funext k; fin_cases k <;> simp [f, mk]
  · funext k; fin_cases k <;> simp [f, mk]


theorem log_tail (m : ℕ) : Nat.log 2 (2 * m) - 1 = Nat.log 2 m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]; omega

def padProg (c : ℕ) : StackProg (Fin 11) (Option S) :=
  .seq (mapProg 0 gIn) <| .seq (copyProg 2 3 10) <| .seq (logLoop 3 4 5 none) <|
  .seq (popProg 5) <| .seq (copyProg 5 3 10) <| .seq (logLoop 3 4 6 none) <|
  .seq (popProg 6) <| .seq (pushProg 6 none) <| .seq (repP c (copyProg 6 7 10)) <|
  .seq (pushProg 8 none) <| .seq powLoop <| .seq (repP c (pushProg 8 none)) <|
  .seq (mapProg 8 (gAll 9)) (mapProg 1 gOut)

theorem pow_arith (c lam n e P Q : ℕ) (he : e = c * lam) (hlam : lam ≤ n + 1) (hQ : Q ≤ P)
    (hP : 1 ≤ P) : e * (Q * (9 * n + 7) + 7) + 1 ≤ 20 * (c + 1) * ((n + 2) ^ 2 * P) := by
  have h1 : e ≤ c * (n + 1) := by rw [he]; exact Nat.mul_le_mul_left c hlam
  have h2 : e * (Q * (9 * n + 7) + 7) ≤ c * (n + 1) * (P * (9 * n + 7) + 7) :=
    Nat.mul_le_mul h1 (by nlinarith)
  have h3 : c * (n + 1) * (P * (9 * n + 7) + 7) + 1 ≤ 20 * (c + 1) * ((n + 2) ^ 2 * P) := by
    have : c * (n + 1) * (P * (9 * n + 7)) ≤ c * (P * (9 * (n + 2) ^ 2)) := by
      rw [show c * (n + 1) * (P * (9 * n + 7)) = c * (P * ((n + 1) * (9 * n + 7))) by ring]
      exact Nat.mul_le_mul_left c (Nat.mul_le_mul_left P (by nlinarith))
    have h4 : c * (n + 1) * 7 + 1 ≤ 8 * (c + 1) * ((n + 2) ^ 2 * P) := by
      have : (n + 2) ^ 2 ≤ (n + 2) ^ 2 * P := Nat.le_mul_of_pos_right _ hP
      nlinarith
    nlinarith
  omega

theorem st1 (X : List (Option S)) : ∃ t ≤ 3 * X.length + 1,
    (mapProg (0 : Fin 11) gIn).Exec (fun j => if j = 0 then X else [])
      (mk X.reverse (RR S X.length) [] [] [] [] [] [] []) t := by
  refine ⟨_, le_refl _, exec_congr (map_exec (0 : Fin 11) gIn X _ (by simp)) ?_⟩
  have hg1 : (gIn (S := S) 1) = fun a => some a := by funext a; simp [gIn]
  have hg2 : (gIn (S := S) 2) = fun _ => some none := by funext a; simp [gIn]
  have hg3 : ∀ k : Fin 11, k ≠ 1 → k ≠ 2 → (gIn (S := S) k) = fun _ => none := by
    intro k h1 h2; funext a; simp [gIn, h1, h2]
  funext k
  fin_cases k <;> simp [mk, mapStore, hg1, hg2, filterMap_const_some, filterMap_some'] <;>
    (intro a _; simp [gIn])

theorem st2 (Xr : List (Option S)) (n : ℕ) : ∃ t ≤ 6 * n + 3,
    (copyProg (2 : Fin 11) 3 10).Exec (mk Xr (RR S n) [] [] [] [] [] [] [])
      (mk Xr (RR S n) (RR S n) [] [] [] [] [] []) t := by
  refine ⟨_, ?_, exec_congr (stack_copy (2 : Fin 11) 3 10 (by decide) (by decide) (by decide) _
    (by simp [mk])) ?_⟩
  · simp [mk]
  · funext k; fin_cases k <;> simp [mk]

theorem st3 (Xr : List (Option S)) (n : ℕ) : ∃ t ≤ 20 * (n + 1) ^ 2,
    (logLoop (3 : Fin 11) 4 5 none).Exec (mk Xr (RR S n) (RR S n) [] [] [] [] [] [])
      (mk Xr (RR S n) [] [] (RR S (Nat.log 2 (2 * n))) [] [] [] []) t := by
  obtain ⟨t, ht, e⟩ := log_exec (3 : Fin 11) 4 5 (none : Option S) (by decide) (by decide)
    (by decide) n (mk Xr (RR S n) (RR S n) [] [] [] [] [] []) (by simp [mk]) (by simp [mk])
  refine ⟨t, ht, exec_congr e ?_⟩
  funext k; fin_cases k <;> simp [mk]

theorem st4 (Xr : List (Option S)) (n : ℕ) : ∃ t ≤ 1,
    (popProg (5 : Fin 11)).Exec (mk Xr (RR S n) [] [] (RR S (Nat.log 2 (2 * n))) [] [] [] [])
      (mk Xr (RR S n) [] [] (RR S (Nat.log 2 n)) [] [] [] []) t := by
  refine ⟨1, le_refl _, exec_congr (pop_exec (5 : Fin 11) _) ?_⟩
  funext k; fin_cases k <;> simp [mk, List.tail_replicate, log_tail]

theorem st5 (Xr : List (Option S)) (n l0 : ℕ) : ∃ t ≤ 6 * l0 + 3,
    (copyProg (5 : Fin 11) 3 10).Exec (mk Xr (RR S n) [] [] (RR S l0) [] [] [] [])
      (mk Xr (RR S n) (RR S l0) [] (RR S l0) [] [] [] []) t := by
  refine ⟨_, ?_, exec_congr (stack_copy (5 : Fin 11) 3 10 (by decide) (by decide) (by decide) _
    (by simp [mk])) ?_⟩
  · simp [mk]
  · funext k; fin_cases k <;> simp [mk]

theorem st6 (Xr : List (Option S)) (n l0 : ℕ) : ∃ t ≤ 20 * (l0 + 1) ^ 2,
    (logLoop (3 : Fin 11) 4 6 none).Exec (mk Xr (RR S n) (RR S l0) [] (RR S l0) [] [] [] [])
      (mk Xr (RR S n) [] [] (RR S l0) (RR S (Nat.log 2 (2 * l0))) [] [] []) t := by
  obtain ⟨t, ht, e⟩ := log_exec (3 : Fin 11) 4 6 (none : Option S) (by decide) (by decide)
    (by decide) l0 (mk Xr (RR S n) (RR S l0) [] (RR S l0) [] [] [] []) (by simp [mk]) (by simp [mk])
  refine ⟨t, ht, exec_congr e ?_⟩
  funext k; fin_cases k <;> simp [mk]

theorem st7 (Xr : List (Option S)) (n l0 : ℕ) : ∃ t ≤ 1,
    (popProg (6 : Fin 11)).Exec (mk Xr (RR S n) [] [] (RR S l0) (RR S (Nat.log 2 (2 * l0))) [] [] [])
      (mk Xr (RR S n) [] [] (RR S l0) (RR S (Nat.log 2 l0)) [] [] []) t := by
  refine ⟨1, le_refl _, exec_congr (pop_exec (6 : Fin 11) _) ?_⟩
  funext k; fin_cases k <;> simp [mk, List.tail_replicate, log_tail]

theorem st8 (Xr : List (Option S)) (n l0 : ℕ) : ∃ t ≤ 1,
    (pushProg (6 : Fin 11) none).Exec (mk Xr (RR S n) [] [] (RR S l0) (RR S (Nat.log 2 l0)) [] [] [])
      (mk Xr (RR S n) [] [] (RR S l0) (RR S (Nat.log 2 l0 + 1)) [] [] []) t := by
  refine ⟨1, le_refl _, exec_congr (push_exec (6 : Fin 11) none _) ?_⟩
  funext k; fin_cases k <;> simp [mk, List.replicate_succ]

theorem st9 (Xr : List (Option S)) (n l0 lam c : ℕ) : ∃ t ≤ c * (6 * lam + 3 + 1) + 1,
    (repP c (copyProg (6 : Fin 11) 7 10)).Exec (mk Xr (RR S n) [] [] (RR S l0) (RR S lam) [] [] [])
      (mk Xr (RR S n) [] [] (RR S l0) (RR S lam) (RR S (c * lam)) [] []) t := by
  let f : ℕ → Sto S := fun i => mk Xr (RR S n) [] [] (RR S l0) (RR S lam) (RR S (i * lam)) [] []
  have hb : ∀ i < c, ∃ t ≤ 6 * lam + 3,
      (copyProg (6 : Fin 11) 7 10 : StackProg (Fin 11) (Option S)).Exec (f i) (f (i + 1)) t := by
    intro i hi
    refine ⟨_, ?_, exec_congr (stack_copy (6 : Fin 11) 7 10 (by decide) (by decide) (by decide) _
      (by simp [f, mk])) ?_⟩
    · simp [f, mk]
    · have h1 : (i + 1) * lam = lam + i * lam := by ring
      funext k; fin_cases k <;> simp [f, mk, h1]
  obtain ⟨t, ht, e⟩ := rep_exec _ _ c f hb
  refine ⟨t, ht, exec_congr2 e ?_ rfl⟩
  funext k; fin_cases k <;> simp [f, mk]

theorem st10 (Xr : List (Option S)) (n l0 lam E : ℕ) : ∃ t ≤ 1,
    (pushProg (8 : Fin 11) none).Exec (mk Xr (RR S n) [] [] (RR S l0) (RR S lam) (RR S E) [] [])
      (mk Xr (RR S n) [] [] (RR S l0) (RR S lam) (RR S E) (RR S 1) []) t := by
  refine ⟨1, le_refl _, exec_congr (push_exec (8 : Fin 11) none _) ?_⟩
  funext k; fin_cases k <;> simp [mk]

theorem st12 (Xr : List (Option S)) (n l0 lam N c : ℕ) : ∃ t ≤ c * 2 + 1,
    (repP c (pushProg (8 : Fin 11) none)).Exec
      (mk Xr (RR S n) [] [] (RR S l0) (RR S lam) [] (RR S N) [])
      (mk Xr (RR S n) [] [] (RR S l0) (RR S lam) [] (RR S (N + c)) []) t := by
  let f : ℕ → Sto S := fun i => mk Xr (RR S n) [] [] (RR S l0) (RR S lam) [] (RR S (N + i)) []
  have hb : ∀ i < c, ∃ t ≤ 1,
      (pushProg (8 : Fin 11) none : StackProg (Fin 11) (Option S)).Exec (f i) (f (i + 1)) t := by
    intro i hi
    refine ⟨1, le_refl _, exec_congr (push_exec (8 : Fin 11) none _) ?_⟩
    funext k; fin_cases k <;> simp [f, mk, ← add_assoc, List.replicate_succ]
  obtain ⟨t, ht, e⟩ := rep_exec _ _ c f hb
  refine ⟨t, ht, exec_congr2 e ?_ rfl⟩
  funext k; fin_cases k <;> simp [f, mk]

theorem st13 (Xr : List (Option S)) (n l0 lam M : ℕ) : ∃ t ≤ 3 * M + 1,
    (mapProg (8 : Fin 11) (gAll 9)).Exec
      (mk Xr (RR S n) [] [] (RR S l0) (RR S lam) [] (RR S M) [])
      (mk Xr (RR S n) [] [] (RR S l0) (RR S lam) [] [] (RR S M)) t := by
  refine ⟨_, ?_, exec_congr (map_exec (8 : Fin 11) (gAll 9) (RR S M) _ (by simp [mk])) ?_⟩
  · simp
  · funext k; fin_cases k <;> simp [mk, mapStore, gAll, filterMap_const_some]

theorem st14 (Xr : List (Option S)) (n l0 lam M : ℕ) : ∃ t ≤ 3 * Xr.length + 1,
    (mapProg (1 : Fin 11) gOut).Exec
      (mk Xr (RR S n) [] [] (RR S l0) (RR S lam) [] [] (RR S M))
      (mk [] (RR S n) [] [] (RR S l0) (RR S lam) [] [] (Xr.reverse ++ RR S M)) t := by
  refine ⟨_, le_refl _, exec_congr (map_exec (1 : Fin 11) gOut _ _ (by simp [mk])) ?_⟩
  have hg1 : (gOut (S := S) 9) = fun a => some a := by funext a; simp [gOut]
  have hg3 : ∀ k : Fin 11, k ≠ 9 → (gOut (S := S) k) = fun _ => none := by
    intro k h1; funext a; simp [gOut, h1]
  funext k
  fin_cases k <;> simp [mk, mapStore, hg1, filterMap_some'] <;>
    (intro a _; simp [gOut])

theorem pad_cost (c n l0 lam : ℕ) (hl0 : l0 ≤ n) (hlam : lam ≤ n + 1) :
    let P := (n + 2) ^ (c * lam)
    let U := 20 * (c + 1) * ((n + 2) ^ 2 * P)
    3 * n + 1 ≤ U ∧ 6 * n + 3 ≤ U ∧ 20 * (n + 1) ^ 2 ≤ U ∧ 1 ≤ U ∧ 6 * l0 + 3 ≤ U ∧
      20 * (l0 + 1) ^ 2 ≤ U ∧ c * (6 * lam + 3 + 1) + 1 ≤ U ∧
      c * lam * ((n + 1) ^ (c * lam) * (9 * n + 7) + 7) + 1 ≤ U ∧ c * 2 + 1 ≤ U ∧
      3 * (n ^ (c * lam) + c) + 1 ≤ U ∧ 80 ≤ U := by
  intro P U
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hV : (n + 2) ^ 2 ≤ (n + 2) ^ 2 * P := Nat.le_mul_of_pos_right _ hP
  have hUc : 20 * (c + 1) * (n + 2) ^ 2 ≤ U := Nat.mul_le_mul_left _ hV
  have hU1 : 20 * (n + 2) ^ 2 ≤ U := le_trans (by nlinarith) hUc
  have hc1 : c * (6 * lam + 3 + 1) + 1 ≤ U := by
    have h1 : 6 * lam + 4 ≤ 20 * (n + 2) ^ 2 := by nlinarith
    have h2 : c * (6 * lam + 3 + 1) ≤ c * (20 * (n + 2) ^ 2) := Nat.mul_le_mul_left c h1
    have h3 : 20 * (c + 1) * (n + 2) ^ 2 = c * (20 * (n + 2) ^ 2) + 20 * (n + 2) ^ 2 := by ring
    nlinarith
  have hpow := pow_arith c lam n (c * lam) P ((n + 1) ^ (c * lam)) rfl hlam
    (Nat.pow_le_pow_left (by omega) _) hP
  have hNP : n ^ (c * lam) ≤ P := Nat.pow_le_pow_left (by omega) _
  have hlast : 3 * (n ^ (c * lam) + c) + 1 ≤ U := by
    have h3 : P ≤ (n + 2) ^ 2 * P := Nat.le_mul_of_pos_left P (by positivity)
    have h4 : U = 20 * ((n + 2) ^ 2 * P) + 20 * (c * ((n + 2) ^ 2 * P)) := by
      simp only [U]; ring
    have h5 : c ≤ c * ((n + 2) ^ 2 * P) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, hc1,
    hpow, by nlinarith, hlast, by nlinarith⟩

theorem pad_exec (c : ℕ) (x : List S) :
    ∃ m ≤ 15 * (20 * (c + 1) * ((x.length + 2) ^ 2 *
        (x.length + 2) ^ (c * (Nat.log 2 (Nat.log 2 x.length) + 1)))),
      (padProg (S := S) c).Exec (fun j => if j = 0 then x.map some else [])
        (mk [] (RR S x.length) [] [] (RR S (Nat.log 2 x.length))
          (RR S (Nat.log 2 (Nat.log 2 x.length) + 1)) [] [] (padQ c x)) m := by
  have hl0 : Nat.log 2 x.length ≤ x.length := Nat.log_le_self 2 _
  have hlam : Nat.log 2 (Nat.log 2 x.length) + 1 ≤ x.length + 1 := by
    have := Nat.log_le_self 2 (Nat.log 2 x.length); omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c9, c11, c12, c13, c80⟩ := pad_cost c x.length _ _ hl0 hlam
  have hXl : (x.map (some : S → Option S)).length = x.length := by simp
  obtain ⟨t1, h1, e1⟩ := st1 (x.map (some : S → Option S))
  rw [hXl] at h1 e1
  obtain ⟨t2, h2, e2⟩ := st2 (x.map (some : S → Option S)).reverse x.length
  obtain ⟨t3, h3, e3⟩ := st3 (x.map (some : S → Option S)).reverse x.length
  obtain ⟨t4, h4, e4⟩ := st4 (x.map (some : S → Option S)).reverse x.length
  obtain ⟨t5, h5, e5⟩ := st5 (x.map (some : S → Option S)).reverse x.length (Nat.log 2 x.length)
  obtain ⟨t6, h6, e6⟩ := st6 (x.map (some : S → Option S)).reverse x.length (Nat.log 2 x.length)
  obtain ⟨t7, h7, e7⟩ := st7 (x.map (some : S → Option S)).reverse x.length (Nat.log 2 x.length)
  obtain ⟨t8, h8, e8⟩ := st8 (x.map (some : S → Option S)).reverse x.length (Nat.log 2 x.length)
  obtain ⟨t9, h9, e9⟩ := st9 (x.map (some : S → Option S)).reverse x.length (Nat.log 2 x.length)
    (Nat.log 2 (Nat.log 2 x.length) + 1) c
  obtain ⟨t10, h10, e10⟩ := st10 (x.map (some : S → Option S)).reverse x.length (Nat.log 2 x.length)
    (Nat.log 2 (Nat.log 2 x.length) + 1) (c * (Nat.log 2 (Nat.log 2 x.length) + 1))
  obtain ⟨t11, h11, e11⟩ := pow_exec (S := S) x.length (c * (Nat.log 2 (Nat.log 2 x.length) + 1))
    (x.map (some : S → Option S)).reverse (RR S (Nat.log 2 x.length))
    (RR S (Nat.log 2 (Nat.log 2 x.length) + 1)) []
  obtain ⟨t12, h12, e12⟩ := st12 (x.map (some : S → Option S)).reverse x.length (Nat.log 2 x.length)
    (Nat.log 2 (Nat.log 2 x.length) + 1) (x.length ^ (c * (Nat.log 2 (Nat.log 2 x.length) + 1))) c
  obtain ⟨t13, h13, e13⟩ := st13 (x.map (some : S → Option S)).reverse x.length (Nat.log 2 x.length)
    (Nat.log 2 (Nat.log 2 x.length) + 1) (x.length ^ (c * (Nat.log 2 (Nat.log 2 x.length) + 1)) + c)
  obtain ⟨t14, h14, e14⟩ := st14 (x.map (some : S → Option S)).reverse x.length (Nat.log 2 x.length)
    (Nat.log 2 (Nat.log 2 x.length) + 1) (x.length ^ (c * (Nat.log 2 (Nat.log 2 x.length) + 1)) + c)
  rw [List.length_reverse, hXl] at h14
  rw [List.reverse_reverse] at e14
  have e := StackProg.Exec.seq e1 <| StackProg.Exec.seq e2 <| StackProg.Exec.seq e3 <|
    StackProg.Exec.seq e4 <| StackProg.Exec.seq e5 <| StackProg.Exec.seq e6 <|
    StackProg.Exec.seq e7 <| StackProg.Exec.seq e8 <| StackProg.Exec.seq e9 <|
    StackProg.Exec.seq e10 <| StackProg.Exec.seq e11 <| StackProg.Exec.seq e12 <|
    StackProg.Exec.seq e13 e14
  refine ⟨_, ?_, e⟩
  omega

end pad


/-- The time constant. -/
def cc (c : ℕ) : ℕ := 614400 * (c + 1) ^ 2 + 8 + 4 * c + 614400 * (c + 1) ^ 2 * 81 * 9 ^ c

theorem final_bound (c n m : ℕ)
    (hm : m ≤ 15 * (20 * (c + 1) * ((n + 2) ^ 2 * (n + 2) ^ (c * (Nat.log 2 (Nat.log 2 n) + 1))))) :
    6 * (n + m + 2) ^ 2 ≤ qbound (cc c) n := by
  unfold qbound
  generalize hlam : Nat.log 2 (Nat.log 2 n) + 1 = lam at hm ⊢
  generalize hV : (n + 2) ^ 2 * (n + 2) ^ (c * lam) = V at hm
  have hV1 : (n + 2) ^ 2 ≤ V := by rw [← hV]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hsq : 6 * (n + m + 2) ^ 2 ≤ 614400 * (c + 1) ^ 2 * V ^ 2 := by
    have h1 : n + m + 2 ≤ 16 * (20 * (c + 1) * V) := by nlinarith
    calc 6 * (n + m + 2) ^ 2 ≤ 6 * (16 * (20 * (c + 1) * V)) ^ 2 := by gcongr
      _ = 614400 * (c + 1) ^ 2 * V ^ 2 := by ring
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hl : Nat.log 2 n = 0 := Nat.log_of_lt hn
    have hlam1 : lam = 1 := by rw [← hlam, hl]; simp
    have hVb : V ≤ 9 * 3 ^ c := by
      rw [← hV, hlam1, mul_one]
      have h1 : (n + 2) ^ 2 ≤ 9 := by nlinarith
      have h2 : (n + 2) ^ c ≤ 3 ^ c := Nat.pow_le_pow_left (by omega) c
      exact Nat.mul_le_mul h1 h2
    have hV2 : V ^ 2 ≤ 81 * 9 ^ c := by
      calc V ^ 2 ≤ (9 * 3 ^ c) ^ 2 := by gcongr
        _ = 81 * 9 ^ c := by
          rw [mul_pow, ← pow_mul, mul_comm c 2, pow_mul]; norm_num
    have h3 : 614400 * (c + 1) ^ 2 * V ^ 2 ≤ 614400 * (c + 1) ^ 2 * 81 * 9 ^ c := by
      rw [mul_assoc (614400 * (c + 1) ^ 2) 81]; exact Nat.mul_le_mul_left _ hV2
    unfold cc
    omega
  · have hn2 : n + 2 ≤ n ^ 2 := by nlinarith
    have hA : (n + 2) ^ 2 ≤ n ^ 4 := by
      calc (n + 2) ^ 2 ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left hn2 2
        _ = n ^ 4 := by rw [← pow_mul]
    have hB : (n + 2) ^ (c * lam) ≤ n ^ (2 * (c * lam)) := by
      calc (n + 2) ^ (c * lam) ≤ (n ^ 2) ^ (c * lam) := Nat.pow_le_pow_left hn2 _
        _ = n ^ (2 * (c * lam)) := by rw [← pow_mul]
    have hVn : V ≤ n ^ (4 + 2 * (c * lam)) := by
      rw [← hV, pow_add]; exact Nat.mul_le_mul hA hB
    have hV2 : V ^ 2 ≤ n ^ (8 + 4 * (c * lam)) := by
      calc V ^ 2 ≤ (n ^ (4 + 2 * (c * lam))) ^ 2 := Nat.pow_le_pow_left hVn 2
        _ = n ^ (8 + 4 * (c * lam)) := by rw [← pow_mul]; congr 1; ring
    have hK : 614400 * (c + 1) ^ 2 ≤ n ^ (614400 * (c + 1) ^ 2) :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hn _)
    have hlam1 : 1 ≤ lam := by omega
    have hexp : 614400 * (c + 1) ^ 2 + (8 + 4 * (c * lam)) ≤ cc c * lam := by
      unfold cc
      have h1 := Nat.mul_le_mul_left (614400 * (c + 1) ^ 2 + 8) hlam1
      have h2 : (614400 * (c + 1) ^ 2 + 8 + 4 * c + 614400 * (c + 1) ^ 2 * 81 * 9 ^ c) * lam =
          (614400 * (c + 1) ^ 2 + 8) * lam + 4 * (c * lam) +
            614400 * (c + 1) ^ 2 * 81 * 9 ^ c * lam := by ring
      omega
    calc 6 * (n + m + 2) ^ 2 ≤ 614400 * (c + 1) ^ 2 * V ^ 2 := hsq
      _ ≤ n ^ (614400 * (c + 1) ^ 2) * n ^ (8 + 4 * (c * lam)) := Nat.mul_le_mul hK hV2
      _ = n ^ (614400 * (c + 1) ^ 2 + (8 + 4 * (c * lam))) := by rw [← pow_add]
      _ ≤ n ^ (cc c * lam) := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ n ^ (cc c * lam) + cc c := Nat.le_add_right _ _

end SetCoverThreshold.SetCover.SCT.P_PAD

namespace SetCoverThreshold.SetCover.SCT
open CookPvsNP P_PAD

theorem padQ_qp_pf {S : Type} [Fintype S] [DecidableEq S] (c : ℕ) :
    QPComputable (padQ (S := S) c) := by
  refine ⟨StackSym (Fin 11) (Option S), inferInstance, Function.Embedding.some.trans stackInput,
    stackOutput, stackTM (padProg (S := S) c).machine 0 9, cc c, fun x => ?_⟩
  obtain ⟨m, hm, e⟩ := pad_exec (S := S) c x
  have hT := final_bound c x.length m hm
  have hw : x.map (Function.Embedding.some.trans (stackInput : Option S ↪ StackSym (Fin 11) (Option S))) =
      (x.map some).map stackInput := by
    simp [List.map_map, Function.comp_def]
  have h := prog_time (padProg (S := S) c) 0 9 (x.map some) _ m e (qbound (cc c) x.length)
    (by simpa using hT)
  rw [hw]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp [mk]


end SetCoverThreshold.SetCover.SCT

open CookPvsNP SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution {S : Type} [Fintype S] [DecidableEq S] (c : ℕ) :
    QPComputable (padQ (S := S) c) := by
  apply SetCoverThreshold.SetCover.SCT.padQ_qp_pf <;> assumption
