-- Prove2me | solution 1 for BitDFT.fourier_output_scaler
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-18T08:00:40.094873+00:00
-- url     : https://prove2.me/submissions/a2aacc29-23fb-4922-9765-c23f10fc7897

import Definitions.hex_d9.hex_99.Def_BitDFT_Numerics
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Classical
noncomputable section

namespace FOS
open IntMul

inductive St (Q : Type) (k : ℕ) where
  | start | a1 | a2 (f : Fin 4) | c1 | c2 | dec | ret
  | x1 | x2 | x3 | x4 | x5 | x6 | u
  | f0 | f1 (s : Bool) | nx (s : Bool) | cp (s : Bool) | rwX (s : Bool) | rwQ (s : Bool)
  | sim (s : Bool) (q : Q)
  | bd1 (s : Bool) | bd2 (s : Bool) | bd3 (s : Bool)
  | ex0 (s : Bool) | ex1 (s : Bool) | ex2 (s : Bool) | ex3 | ex4 | ex5
  | clR (j : Fin k) | clL (j : Fin k) | fin | halt
  deriving DecidableEq, Fintype

section Machine
variable (M : MultitapeTM)

abbrev Sy := Fin 6 ⊕ M.Sym
abbrev KK := 8 + M.k

def st : Sy M := .inl 0
def bl : Sy M := .inl 1
def z0 : Sy M := .inl 2
def z1 : Sy M := .inl 3
def sp : Sy M := .inl 4
def mk : Sy M := .inl 5
def m (s : M.Sym) : Sy M := .inr s
def bitS (b : Bool) : Sy M := if b then z1 M else z0 M
def mb (b : Bool) : Sy M := m M (M.bitSym b)

def dd : Sy M → M.Sym
  | .inl 0 => M.startSym
  | .inr s => if s = M.startSym then M.blank else s
  | _ => M.blank

def ee (s : M.Sym) : Sy M := if s = M.startSym then st M else m M s

def tI : Fin (KK M) := ⟨0, by unfold KK; omega⟩
def tO : Fin (KK M) := ⟨1, by unfold KK; omega⟩
def tSA : Fin (KK M) := ⟨2, by unfold KK; omega⟩
def tNB : Fin (KK M) := ⟨3, by unfold KK; omega⟩
def tSC : Fin (KK M) := ⟨4, by unfold KK; omega⟩
def tQB : Fin (KK M) := ⟨5, by unfold KK; omega⟩
def tQR : Fin (KK M) := ⟨6, by unfold KK; omega⟩
def tDL : Fin (KK M) := ⟨7, by unfold KK; omega⟩
def ι (i : Fin M.k) : Fin (KK M) := ⟨8 + i.val, by unfold KK; omega⟩
def j1 : Fin M.k := ⟨1, by have := M.two_le_k; omega⟩
def tX : Fin (KK M) := ι M ⟨0, by have := M.two_le_k; omega⟩
def tP : Fin (KK M) := ι M (j1 M)

def keep (a : Fin (KK M) → Sy M) : Fin (KK M) → Sy M × Move := fun i => (a i, .stay)
def A1 (a : Fin (KK M) → Sy M) (j : Fin (KK M)) (s : Sy M) (mv : Move) :
    Fin (KK M) → Sy M × Move := Function.update (keep M a) j (s, mv)

/-- flag automaton for detecting `n = 2^(a-1)` with `a ≥ 2` -/
def gf : Fin 4 → Bool → Fin 4
  | 0, _ => 1
  | 1, b => if b then 3 else 2
  | 2, b => if b then 3 else 2
  | _, _ => 3

def simAct (r : M.K × (Fin M.k → M.Sym × Move)) (a : Fin (KK M) → Sy M) :
    Fin (KK M) → Sy M × Move := fun l =>
  if h : 8 ≤ l.val then
    (ee M (r.2 ⟨l.val - 8, by have := l.isLt; unfold KK at this; omega⟩).1,
     (r.2 ⟨l.val - 8, by have := l.isLt; unfold KK at this; omega⟩).2)
  else (a l, .stay)

def raw (q : St M.K M.k) (a : Fin (KK M) → Sy M) : St M.K M.k × (Fin (KK M) → Sy M × Move) :=
  match q with
  | .start => (.a1, fun i => (a i, if i.val ≤ 7 then .right else .stay))
  | .a1 => if a (tI M) = z1 M then (.a1, Function.update (A1 M a (tI M) (a (tI M)) .right) (tSA M) (mk M, .right))
      else (.a2 0, Function.update (A1 M a (tI M) (a (tI M)) .right) (tSA M) (a (tSA M), .left))
  | .a2 f => if a (tSA M) = mk M then
        (.a2 (gf f (decide (a (tI M) = z1 M))),
          Function.update (Function.update (A1 M a (tI M) (a (tI M)) .right) (tNB M)
            (bitS M (decide (a (tI M) = z1 M)), .right)) (tSA M) (a (tSA M), .left))
      else (.c1, A1 M a (tDL M) (if f = 2 then z1 M else z0 M) .stay)
  | .c1 => if a (tI M) = z1 M then (.c1, Function.update (A1 M a (tI M) (a (tI M)) .right) (tSC M) (mk M, .right))
      else (.c2, Function.update (A1 M a (tI M) (a (tI M)) .right) (tSC M) (a (tSC M), .left))
  | .c2 => if a (tSC M) = mk M then
        (.c2, Function.update (Function.update (A1 M a (tI M) (a (tI M)) .right) (tQB M)
            (bitS M (decide (a (tI M) = z1 M)), .right)) (tSC M) (a (tSC M), .left))
      else (.dec, A1 M a (tQB M) (a (tQB M)) .left)
  | .dec => if a (tQB M) = z0 M then (.dec, A1 M a (tQB M) (z1 M) .left)
      else if a (tQB M) = z1 M then
        (.ret, Function.update (A1 M a (tQB M) (z0 M) .right) (tQR M) (mk M, .right))
      else (.x1, keep M a)
  | .ret => if a (tQB M) = bl M then (.dec, A1 M a (tQB M) (a (tQB M)) .left)
      else (.ret, A1 M a (tQB M) (a (tQB M)) .right)
  | .x1 => if a (tQR M) = st M then (.x2, keep M a)
      else (.x1, Function.update (A1 M a (tQR M) (a (tQR M)) .left) (tX M) (a (tX M), .right))
  | .x2 => (.x3, Function.update (A1 M a (tX M) (a (tX M)) .left) (tNB M) (a (tNB M), .left))
  | .x3 => if a (tNB M) = st M then (.x4, keep M a)
      else (.x3, Function.update (A1 M a (tX M) (mb M (decide (a (tNB M) = z1 M))) .left)
              (tNB M) (a (tNB M), .left))
  | .x4 => if a (tX M) = st M then (.x5, keep M a) else (.x4, A1 M a (tX M) (mb M false) .left)
  | .x5 => if a (tX M) = bl M then (.x6, A1 M a (tX M) (m M M.sep) .stay)
      else (.x5, A1 M a (tX M) (a (tX M)) .right)
  | .x6 => if a (tX M) = st M then (.u, keep M a) else (.x6, A1 M a (tX M) (a (tX M)) .left)
  | .u => if a (tI M) = sp M then (.f0, A1 M a (tI M) (a (tI M)) .right)
      else (.u, A1 M a (tI M) (a (tI M)) .right)
  | .f0 => if a (tI M) = bl M then (.halt, keep M a)
      else (.f1 (decide (a (tI M) = z1 M)),
        Function.update (A1 M a (tI M) (a (tI M)) .right) (tQR M) (a (tQR M), .right))
  | .f1 s => if a (tI M) = z1 M then (.bd1 s, A1 M a (tI M) (a (tI M)) .right)
      else (.nx s, A1 M a (tI M) (a (tI M)) .right)
  | .nx s => if a (tX M) = m M M.sep then (.cp s, A1 M a (tX M) (a (tX M)) .right)
      else (.nx s, A1 M a (tX M) (a (tX M)) .right)
  | .cp s => if a (tQR M) = mk M then
        (.cp s, Function.update (Function.update (A1 M a (tI M) (a (tI M)) .right) (tX M)
            (mb M (decide (a (tI M) = z1 M)), .right)) (tQR M) (a (tQR M), .right))
      else (.rwX s, keep M a)
  | .rwX s => if a (tX M) = st M then (.rwQ s, keep M a) else (.rwX s, A1 M a (tX M) (a (tX M)) .left)
  | .rwQ s => if a (tQR M) = st M then (.sim s M.qStart, keep M a)
      else (.rwQ s, A1 M a (tQR M) (a (tQR M)) .left)
  | .sim s q => if q = M.qHalt then (.ex0 s, keep M a) else
      let r := M.δ q (fun i => dd M (a (ι M i)))
      (.sim s r.1, simAct M r a)
  | .bd1 s => if a (tX M) = m M M.sep then (.bd2 s, keep M a)
      else (.bd1 s, Function.update (A1 M a (tX M) (a (tX M)) .right) (tP M) (a (tX M), .right))
  | .bd2 s => if a (tQR M) = mk M then
        (.bd2 s, Function.update (Function.update (A1 M a (tI M) (a (tI M)) .right) (tP M)
            (mb M false, .right)) (tQR M) (a (tQR M), .right))
      else (.bd3 s, keep M a)
  | .bd3 s => if a (tQR M) = st M then (.ex0 s, keep M a) else (.bd3 s, A1 M a (tQR M) (a (tQR M)) .left)
  | .ex0 s => if a (tX M) = st M then (.ex1 s, keep M a) else (.ex0 s, A1 M a (tX M) (a (tX M)) .left)
  | .ex1 s => if a (tP M) = st M then (.ex2 s, keep M a) else (.ex1 s, A1 M a (tP M) (a (tP M)) .left)
  | .ex2 s => (.ex3, Function.update (Function.update (A1 M a (tO M) (bitS M s) .right) (tX M)
            (a (tX M), .right)) (tP M) (a (tP M), .right))
  | .ex3 => if a (tX M) = mb M false then
        (.ex3, Function.update (A1 M a (tX M) (a (tX M)) .right) (tP M) (a (tP M), .right))
      else (.ex4, keep M a)
  | .ex4 => if a (tDL M) = z1 M then (.ex5, keep M a) else (.ex5, A1 M a (tP M) (a (tP M)) .left)
  | .ex5 => if a (tP M) = mb M false ∨ a (tP M) = mb M true then
        (.ex5, Function.update (A1 M a (tO M) (bitS M (decide (a (tP M) = mb M true))) .right) (tP M)
            (a (tP M), .right))
      else (.clR (j1 M), keep M a)
  | .clR j => if a (ι M j) = bl M then (.clL j, keep M a) else (.clR j, A1 M a (ι M j) (a (ι M j)) .right)
  | .clL j => if a (ι M j) = st M then
        (if h : j.val + 1 < M.k then .clR ⟨j.val + 1, h⟩ else .fin, keep M a)
      else (.clL j, A1 M a (ι M j) (bl M) .left)
  | .fin => if a (tX M) = st M then (.f0, keep M a) else (.fin, A1 M a (tX M) (a (tX M)) .left)
  | .halt => (.halt, keep M a)

def fix (i : Fin (KK M)) (a : Sy M) (act : Sy M × Move) : Sy M × Move :=
  if a = st M then (st M, if act.2 = .left then .stay else act.2)
  else (if i.val = 0 then a else if act.1 = st M then a else act.1, act.2)

def δ (q : St M.K M.k) (a : Fin (KK M) → Sy M) : St M.K M.k × (Fin (KK M) → Sy M × Move) :=
  if q = .halt then (.halt, fun i => (a i, .stay))
  else ((raw M q a).1, fun i => fix M i (a i) ((raw M q a).2 i))

theorem distinct6 : [bl M, st M, z0 M, z1 M, sp M].Nodup := by
  simp [bl, st, z0, z1, sp]

@[reducible] def S : MultitapeTM where
  Sym := Sy M
  blank := bl M
  startSym := st M
  zero := z0 M
  one := z1 M
  sep := sp M
  syms_distinct := distinct6 M
  K := St M.K M.k
  qStart := .start
  qHalt := .halt
  start_ne_halt := by simp
  k := KK M
  two_le_k := by unfold KK; omega
  δ := δ M
  start_preserved := by
    intro q a i hi
    unfold δ
    split_ifs
    · simp [hi]
    · simp only [fix, hi, if_true]; refine ⟨trivial, ?_⟩
      split_ifs <;> simp_all
  start_only_at_start := by
    intro q a i hi
    unfold δ
    split_ifs
    · simpa using hi
    · simp only [fix, hi, if_false]
      split_ifs with h1 h2 <;> simp_all
  halt_fixed := by intro a; simp [δ]
  input_readonly := by
    intro q a
    unfold δ
    split_ifs
    · simp
    · simp only [fix]; split_ifs with h1 <;> simp_all

end Machine
end FOS

namespace FOS
open IntMul

section Generic
variable {M : MultitapeTM}

def rd (c : (S M).Cfg) : Fin (KK M) → Sy M := fun i => c.cells i (c.head i)

def mvh (h : ℕ) : Move → ℕ
  | .left => h - 1
  | .stay => h
  | .right => h + 1

theorem step_eq (c : (S M).Cfg) :
    (S M).step c = ⟨((S M).δ c.state (rd c)).1,
      fun i => Function.update (c.cells i) (c.head i) ((((S M).δ c.state (rd c)).2 i).1),
      fun i => mvh (c.head i) ((((S M).δ c.state (rd c)).2 i).2)⟩ := by
  simp only [MultitapeTM.step, rd]
  congr 1

def Fine (i : Fin (KK M)) (r : Sy M) (act : Sy M × Move) : Prop :=
  (r = st M → act.1 = st M ∧ act.2 ≠ .left) ∧ (r ≠ st M → (i.val = 0 → act.1 = r) ∧ act.1 ≠ st M)

theorem fix_fine (i : Fin (KK M)) (r : Sy M) (act : Sy M × Move) (h : Fine i r act) :
    fix M i r act = act := by
  obtain ⟨h1, h2⟩ := h
  unfold fix
  by_cases hr : r = st M
  · obtain ⟨a, b⟩ := h1 hr
    rw [if_pos hr]
    obtain ⟨x, y⟩ := act
    simp only at a b
    cases y <;> simp_all
  · obtain ⟨a, b⟩ := h2 hr
    rw [if_neg hr]
    obtain ⟨x, y⟩ := act
    simp only at a b ⊢
    by_cases h0 : i.val = 0
    · rw [if_pos h0, a h0]
    · rw [if_neg h0, if_neg b]

theorem step_raw (c : (S M).Cfg) (s' : St M.K M.k) (act : Fin (KK M) → Sy M × Move)
    (hq : c.state ≠ .halt) (hr : raw M c.state (rd c) = (s', act))
    (hf : ∀ i, Fine i (rd c i) (act i)) :
    (S M).step c = ⟨s', fun i => Function.update (c.cells i) (c.head i) (act i).1,
      fun i => mvh (c.head i) (act i).2⟩ := by
  rw [step_eq]
  have hd : (S M).δ c.state (rd c) = (s', act) := by
    show δ M c.state (rd c) = (s', act)
    unfold δ
    rw [if_neg hq, hr]
    simp only
    congr 1
    funext i
    exact fix_fine i _ _ (hf i)
  rw [hd]

theorem fine_keep (i : Fin (KK M)) (r : Sy M) : Fine i r (r, .stay) := by
  refine ⟨fun h => ⟨h, by simp⟩, fun h => ⟨fun _ => rfl, h⟩⟩

theorem step_keep (c : (S M).Cfg) (s' : St M.K M.k)
    (hq : c.state ≠ .halt) (hr : raw M c.state (rd c) = (s', keep M (rd c))) :
    (S M).step c = { c with state := s' } := by
  rw [step_raw c s' _ hq hr (fun i => fine_keep i _)]
  simp only [keep, rd, Function.update_eq_self]
  rfl

/-- position after `i` lockstep moves -/
def posn (h : ℕ) : Move → ℕ → ℕ
  | .left, i => h - i
  | .stay, _ => h
  | .right, i => h + i

theorem mvh_posn (h : ℕ) (mv : Move) (i : ℕ) : mvh (posn h mv i) mv = posn h mv (i + 1) := by
  cases mv <;> simp [mvh, posn] <;> omega

/-- cells after `i` lockstep writes -/
def newCells (f : ℕ → Sy M) (h : ℕ) (mv : Move) (w : ℕ → Sy M) (i : ℕ) : ℕ → Sy M := fun p =>
  match mv with
  | .right => if h ≤ p ∧ p < h + i then w (p - h) else f p
  | .left => if p ≤ h ∧ h < p + i then w (h - p) else f p
  | .stay => f p

theorem lockstep (c : (S M).Cfg) (σ : ℕ → St M.K M.k) (hs : ∀ i, σ i ≠ .halt) (hcs : c.state = σ 0)
    (mvs : Fin (KK M) → Move) (wf : Fin (KK M) → (Fin (KK M) → Sy M) → Sy M) (N : ℕ)
    (R : ℕ → Fin (KK M) → Sy M)
    (hR : ∀ i l, R i l = c.cells l (posn (c.head l) (mvs l) i))
    (hraw : ∀ i < N, raw M (σ i) (R i) = (σ (i + 1), fun l => (wf l (R i), mvs l)))
    (hfine : ∀ i < N, ∀ l, Fine l (R i l) (wf l (R i), mvs l))
    (hstay : ∀ l, mvs l = .stay → ∀ i < N, wf l (R i) = R i l)
    (hleft : ∀ l, mvs l = .left → N ≤ c.head l) :
    (S M).step^[N] c = ⟨σ N, fun l => newCells (c.cells l) (c.head l) (mvs l)
        (fun j => wf l (R j)) N,
      fun l => posn (c.head l) (mvs l) N⟩ := by
  induction N with
  | zero =>
    obtain ⟨q, ce, he⟩ := c
    simp only at hcs
    subst hcs
    simp only [Function.iterate_zero, id]
    congr 1
    · funext l p
      cases hm : mvs l <;> simp [newCells]
    · funext l
      cases mvs l <;> simp [posn]
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => hraw i (by omega))
      (fun i hi => hfine i (by omega)) (fun l hl i hi => hstay l hl i (by omega))
      (fun l hl => by have := hleft l hl; omega)]
    have hrd : rd (M := M) ⟨σ N, fun l => newCells (c.cells l) (c.head l) (mvs l)
        (fun j => wf l (R j)) N, fun l => posn (c.head l) (mvs l) N⟩ = R N := by
      funext l
      simp only [rd]
      rw [hR]
      cases hm : mvs l with
      | left =>
        have := hleft l hm
        simp only [newCells, posn]
        have hn : ¬ (c.head l - N ≤ c.head l ∧ c.head l < c.head l - N + N) := by omega
        simp only [hn, if_false]
      | stay => simp [newCells, posn]
      | right =>
        simp only [newCells, posn]
        have hn : ¬ (c.head l ≤ c.head l + N ∧ c.head l + N < c.head l + N) := by omega
        simp only [hn, if_false]
    rw [step_raw _ (σ (N+1)) _ (hs N) (by rw [hrd]; exact hraw N (by omega)) (by rw [hrd]; exact hfine N (by omega))]
    congr 1
    · funext l p
      cases hm : mvs l with
      | left =>
        have := hleft l hm
        simp only [newCells, posn, Function.update_apply, hm]
        by_cases hp : p = c.head l - N
        · subst hp
          have h2 : c.head l - N ≤ c.head l ∧ c.head l < c.head l - N + (N + 1) := by omega
          have h3 : c.head l - (c.head l - N) = N := by omega
          simp only [if_true, h2, h3, and_self]
        · simp only [hp, if_false]
          by_cases h1 : p ≤ c.head l ∧ c.head l < p + N
          · have h2 : p ≤ c.head l ∧ c.head l < p + (N + 1) := by omega
            simp only [h1, h2, if_true, and_self]
          · have h2 : ¬ (p ≤ c.head l ∧ c.head l < p + (N + 1)) := by omega
            simp only [h1, h2, if_false]
      | stay =>
        simp only [newCells, posn, Function.update_apply, hm]
        by_cases hp : p = c.head l
        · subst hp; simp only [if_true]; rw [hstay l hm N (by omega), hR]; simp [posn, hm]
        · simp only [hp, if_false]
      | right =>
        simp only [newCells, posn, Function.update_apply, hm]
        by_cases hp : p = c.head l + N
        · subst hp
          have h2 : c.head l ≤ c.head l + N ∧ c.head l + N < c.head l + (N + 1) := by omega
          have h3 : c.head l + N - c.head l = N := by omega
          simp only [if_true, h2, h3, and_self]
        · simp only [hp, if_false]
          by_cases h1 : c.head l ≤ p ∧ p < c.head l + N
          · have h2 : c.head l ≤ p ∧ p < c.head l + (N + 1) := by omega
            simp only [h1, h2, if_true, and_self]
          · have h2 : ¬ (c.head l ≤ p ∧ p < c.head l + (N + 1)) := by omega
            simp only [h1, h2, if_false]
    · funext l
      exact mvh_posn _ _ _

end Generic
end FOS

namespace FOS
open IntMul
section Generic2
variable {M : MultitapeTM}

def U3 (a : Fin (KK M) → Sy M) (j1 j2 j3 : Fin (KK M)) (x1 x2 x3 : Sy M × Move) :
    Fin (KK M) → Sy M × Move :=
  Function.update (Function.update (Function.update (keep M a) j1 x1) j2 x2) j3 x3

theorem U3_apply (a : Fin (KK M) → Sy M) (j1 j2 j3 : Fin (KK M)) (x1 x2 x3 : Sy M × Move)
    (l : Fin (KK M)) : U3 a j1 j2 j3 x1 x2 x3 l =
      if l = j3 then x3 else if l = j2 then x2 else if l = j1 then x1 else (a l, .stay) := by
  simp only [U3, Function.update_apply, keep]

theorem pad2 (a : Fin (KK M) → Sy M) (j1 j2 j3 : Fin (KK M)) (x1 x2 : Sy M × Move)
    (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) :
    Function.update (Function.update (keep M a) j1 x1) j2 x2 = U3 a j1 j2 j3 x1 x2 (a j3, .stay) := by
  funext l
  rw [U3_apply]
  simp only [Function.update_apply, keep]
  by_cases h : l = j3
  · subst h; simp [Ne.symm h13, Ne.symm h23]
  · simp [h]

theorem pad1 (a : Fin (KK M) → Sy M) (j1 j2 j3 : Fin (KK M)) (w : Sy M) (mv : Move)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) :
    A1 M a j1 w mv = U3 a j1 j2 j3 (w, mv) (a j2, .stay) (a j3, .stay) := by
  rw [← pad2 a j1 j2 j3 _ _ h13 h23]
  funext l
  simp only [A1, Function.update_apply, keep]
  by_cases h : l = j2
  · subst h; simp [Ne.symm h12]
  · simp [h]

theorem step3 (c : (S M).Cfg) (s' : St M.K M.k) (j1 j2 j3 : Fin (KK M))
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) (x1 x2 x3 : Sy M × Move)
    (hq : c.state ≠ .halt) (hr : raw M c.state (rd c) = (s', U3 (rd c) j1 j2 j3 x1 x2 x3))
    (f1 : Fine j1 (rd c j1) x1) (f2 : Fine j2 (rd c j2) x2) (f3 : Fine j3 (rd c j3) x3) :
    (S M).step c = ⟨s',
      Function.update (Function.update (Function.update c.cells
        j1 (Function.update (c.cells j1) (c.head j1) x1.1))
        j2 (Function.update (c.cells j2) (c.head j2) x2.1))
        j3 (Function.update (c.cells j3) (c.head j3) x3.1),
      Function.update (Function.update (Function.update c.head
        j1 (mvh (c.head j1) x1.2)) j2 (mvh (c.head j2) x2.2)) j3 (mvh (c.head j3) x3.2)⟩ := by
  rw [step_raw c s' _ hq hr (fun i => by
    rw [U3_apply]
    by_cases i3 : i = j3
    · subst i3; simpa using f3
    by_cases i2 : i = j2
    · subst i2; simpa [i3] using f2
    by_cases i1 : i = j1
    · subst i1; simpa [i3, i2] using f1
    simp only [i3, i2, i1, if_false]; exact fine_keep _ _)]
  congr 1
  · funext l
    rw [U3_apply]
    by_cases i3 : l = j3
    · subst i3; simp
    by_cases i2 : l = j2
    · subst i2; simp [i3]
    by_cases i1 : l = j1
    · subst i1; simp [i3, i2]
    simp [i3, i2, i1, rd]
  · funext l
    rw [U3_apply]
    by_cases i3 : l = j3
    · subst i3; simp
    by_cases i2 : l = j2
    · subst i2; simp [i3]
    by_cases i1 : l = j1
    · subst i1; simp [i3, i2]
    simp [i3, i2, i1, mvh]

/-- moves of a 3-tape lockstep loop -/
def mv3 (j1 j2 j3 : Fin (KK M)) (m1 m2 m3 : Move) (l : Fin (KK M)) : Move :=
  if l = j3 then m3 else if l = j2 then m2 else if l = j1 then m1 else .stay

def rd3 (c : (S M).Cfg) (j1 j2 j3 : Fin (KK M)) (m1 m2 m3 : Move) (i : ℕ) : Fin (KK M) → Sy M :=
  fun l => c.cells l (posn (c.head l) (mv3 j1 j2 j3 m1 m2 m3 l) i)

theorem lock3 (c : (S M).Cfg) (σ : ℕ → St M.K M.k) (hs : ∀ i, σ i ≠ .halt) (hcs : c.state = σ 0)
    (j1 j2 j3 : Fin (KK M)) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (m1 m2 m3 : Move) (w1 w2 w3 : (Fin (KK M) → Sy M) → Sy M) (N : ℕ)
    (hraw : ∀ i < N, raw M (σ i) (rd3 c j1 j2 j3 m1 m2 m3 i) =
      (σ (i + 1), U3 (rd3 c j1 j2 j3 m1 m2 m3 i) j1 j2 j3 (w1 (rd3 c j1 j2 j3 m1 m2 m3 i), m1)
        (w2 (rd3 c j1 j2 j3 m1 m2 m3 i), m2) (w3 (rd3 c j1 j2 j3 m1 m2 m3 i), m3)))
    (f1 : ∀ i < N, Fine j1 (rd3 c j1 j2 j3 m1 m2 m3 i j1) (w1 (rd3 c j1 j2 j3 m1 m2 m3 i), m1))
    (f2 : ∀ i < N, Fine j2 (rd3 c j1 j2 j3 m1 m2 m3 i j2) (w2 (rd3 c j1 j2 j3 m1 m2 m3 i), m2))
    (f3 : ∀ i < N, Fine j3 (rd3 c j1 j2 j3 m1 m2 m3 i j3) (w3 (rd3 c j1 j2 j3 m1 m2 m3 i), m3))
    (s1 : m1 = .stay → ∀ i < N, w1 (rd3 c j1 j2 j3 m1 m2 m3 i) = rd3 c j1 j2 j3 m1 m2 m3 i j1)
    (s2 : m2 = .stay → ∀ i < N, w2 (rd3 c j1 j2 j3 m1 m2 m3 i) = rd3 c j1 j2 j3 m1 m2 m3 i j2)
    (s3 : m3 = .stay → ∀ i < N, w3 (rd3 c j1 j2 j3 m1 m2 m3 i) = rd3 c j1 j2 j3 m1 m2 m3 i j3)
    (l1 : m1 = .left → N ≤ c.head j1) (l2 : m2 = .left → N ≤ c.head j2)
    (l3 : m3 = .left → N ≤ c.head j3) :
    (S M).step^[N] c = ⟨σ N,
      Function.update (Function.update (Function.update c.cells
        j1 (newCells (c.cells j1) (c.head j1) m1 (fun i => w1 (rd3 c j1 j2 j3 m1 m2 m3 i)) N))
        j2 (newCells (c.cells j2) (c.head j2) m2 (fun i => w2 (rd3 c j1 j2 j3 m1 m2 m3 i)) N))
        j3 (newCells (c.cells j3) (c.head j3) m3 (fun i => w3 (rd3 c j1 j2 j3 m1 m2 m3 i)) N),
      Function.update (Function.update (Function.update c.head
        j1 (posn (c.head j1) m1 N)) j2 (posn (c.head j2) m2 N)) j3 (posn (c.head j3) m3 N)⟩ := by
  have hm1 : mv3 j1 j2 j3 m1 m2 m3 j1 = m1 := by simp [mv3, h12, h13]
  have hm2 : mv3 j1 j2 j3 m1 m2 m3 j2 = m2 := by simp [mv3, h23]
  have hm3 : mv3 j1 j2 j3 m1 m2 m3 j3 = m3 := by simp [mv3]
  let wf : Fin (KK M) → (Fin (KK M) → Sy M) → Sy M := fun l a =>
    if l = j3 then w3 a else if l = j2 then w2 a else if l = j1 then w1 a else a l
  have key := lockstep c σ hs hcs (mv3 j1 j2 j3 m1 m2 m3) wf N (rd3 c j1 j2 j3 m1 m2 m3)
    (fun i l => rfl)
    (by
      intro i hi
      rw [hraw i hi]
      congr 1
      funext l
      rw [U3_apply]
      simp only [wf, mv3]
      split_ifs <;> rfl)
    (by
      intro i hi l
      simp only [wf]
      by_cases i3 : l = j3
      · subst i3; simpa [hm3] using f3 i hi
      by_cases i2 : l = j2
      · subst i2; simpa [i3, hm2] using f2 i hi
      by_cases i1 : l = j1
      · subst i1; simpa [i3, i2, hm1] using f1 i hi
      simp only [i3, i2, i1, if_false, mv3]; exact fine_keep _ _)
    (by
      intro l hl i hi
      simp only [wf]
      by_cases i3 : l = j3
      · subst i3; rw [hm3] at hl; simpa using s3 hl i hi
      by_cases i2 : l = j2
      · subst i2; rw [hm2] at hl; simpa [i3] using s2 hl i hi
      by_cases i1 : l = j1
      · subst i1; rw [hm1] at hl; simpa [i3, i2] using s1 hl i hi
      simp [i3, i2, i1])
    (by
      intro l hl
      by_cases i3 : l = j3
      · subst i3; rw [hm3] at hl; exact l3 hl
      by_cases i2 : l = j2
      · subst i2; rw [hm2] at hl; exact l2 hl
      by_cases i1 : l = j1
      · subst i1; rw [hm1] at hl; exact l1 hl
      simp [mv3, i3, i2, i1] at hl)
  rw [key]
  congr 1
  · funext l
    simp only [Function.update_apply, wf]
    by_cases i3 : l = j3
    · subst i3; simp [hm3]
    by_cases i2 : l = j2
    · subst i2; simp [i3, hm2]
    by_cases i1 : l = j1
    · subst i1; simp [i3, i2, hm1]
    simp only [i3, i2, i1, mv3, if_false]
    funext p; simp [newCells]
  · funext l
    simp only [Function.update_apply]
    by_cases i3 : l = j3
    · subst i3; simp [hm3]
    by_cases i2 : l = j2
    · subst i2; simp [i3, hm2]
    by_cases i1 : l = j1
    · subst i1; simp [i3, i2, hm1]
    simp [i3, i2, i1, mv3, posn]

end Generic2
end FOS

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Classical
noncomputable section

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem sy_ne : st M ≠ bl M ∧ st M ≠ z0 M ∧ st M ≠ z1 M ∧ st M ≠ sp M ∧ st M ≠ mk M ∧
    bl M ≠ z0 M ∧ bl M ≠ z1 M ∧ bl M ≠ sp M ∧ bl M ≠ mk M ∧ z0 M ≠ z1 M ∧ z0 M ≠ sp M ∧
    z0 M ≠ mk M ∧ z1 M ≠ sp M ∧ z1 M ≠ mk M ∧ sp M ≠ mk M := by
  simp [st, bl, z0, z1, sp, mk]

@[simp] theorem m_ne_st (s : M.Sym) : m M s ≠ st M := by simp [m, st]
@[simp] theorem m_ne_bl (s : M.Sym) : m M s ≠ bl M := by simp [m, bl]
@[simp] theorem st_ne_m (s : M.Sym) : st M ≠ m M s := by simp [m, st]
@[simp] theorem bl_ne_m (s : M.Sym) : bl M ≠ m M s := by simp [m, bl]
@[simp] theorem m_inj (s s' : M.Sym) : m M s = m M s' ↔ s = s' := by simp [m]
@[simp] theorem bitS_ne_st (b : Bool) : bitS M b ≠ st M := by cases b <;> simp [bitS, st, z0, z1]
@[simp] theorem bitS_ne_bl (b : Bool) : bitS M b ≠ bl M := by cases b <;> simp [bitS, bl, z0, z1]
@[simp] theorem bitS_ne_sp (b : Bool) : bitS M b ≠ sp M := by cases b <;> simp [bitS, sp, z0, z1]
@[simp] theorem bitS_ne_m (b : Bool) (s : M.Sym) : bitS M b ≠ m M s := by cases b <;> simp [bitS, m, z0, z1]
@[simp] theorem bitS_eq_z1 (b : Bool) : bitS M b = z1 M ↔ b = true := by cases b <;> simp [bitS, z0, z1]
@[simp] theorem mb_ne_st (b : Bool) : mb M b ≠ st M := by simp [mb]
@[simp] theorem mb_ne_bl (b : Bool) : mb M b ≠ bl M := by simp [mb]

@[simp] theorem newCells_stay (f : ℕ → Sy M) (h : ℕ) (w : ℕ → Sy M) (i : ℕ) :
    newCells f h .stay w i = f := by funext p; rfl

theorem bitS_dec (b : Bool) : decide (bitS M b = z1 M) = b := by cases b <;> simp [bitS, z0, z1]

theorem fine_rd (j : Fin (KK M)) (r : Sy M) (mv : Move) (h : r = st M → mv ≠ .left) :
    Fine j r (r, mv) := ⟨fun hr => ⟨hr, h hr⟩, fun hr => ⟨fun _ => rfl, hr⟩⟩

theorem fine_w (j : Fin (KK M)) (r w : Sy M) (mv : Move) (hj : j.val ≠ 0) (hr : r ≠ st M)
    (hw : w ≠ st M) : Fine j r (w, mv) := ⟨fun h => absurd h hr, fun _ => ⟨fun h => absurd h hj, hw⟩⟩

theorem fine_st (j : Fin (KK M)) (mv : Move) (h : mv ≠ .left) : Fine j (st M) (st M, mv) :=
  ⟨fun _ => ⟨rfl, h⟩, fun h' => absurd rfl h'⟩

/-- frame: tapes outside `J` untouched -/
def Frame (c c' : (S M).Cfg) (J : List (Fin (KK M))) : Prop :=
  ∀ l, l ∉ J → c'.cells l = c.cells l ∧ c'.head l = c.head l

theorem Frame.trans {c c' c'' : (S M).Cfg} {J J' : List (Fin (KK M))} (h1 : Frame c c' J)
    (h2 : Frame c' c'' J') : Frame c c'' (J ++ J') := by
  intro l hl
  simp only [List.mem_append, not_or] at hl
  obtain ⟨a, b⟩ := h2 l hl.2
  obtain ⟨a', b'⟩ := h1 l hl.1
  exact ⟨a.trans a', b.trans b'⟩

theorem Frame.mono {c c' : (S M).Cfg} {J J' : List (Fin (KK M))} (h : Frame c c' J)
    (hJ : ∀ l ∈ J, l ∈ J') : Frame c c' J' := fun l hl => h l (fun h' => hl (hJ l h'))

theorem Frame.refl (c : (S M).Cfg) (J : List (Fin (KK M))) : Frame c c J := fun _ _ => ⟨rfl, rfl⟩

theorem ichain {a b : ℕ} {c c' c'' : (S M).Cfg} (h1 : (S M).step^[a] c = c') (h2 : (S M).step^[b] c' = c'') :
    (S M).step^[a + b] c = c'' := by rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

theorem ione {c c' : (S M).Cfg} (h : (S M).step c = c') : (S M).step^[1] c = c' := h

theorem iter_add (a b : ℕ) (c : (S M).Cfg) : (S M).step^[a + b] c = (S M).step^[b] ((S M).step^[a] c) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

 theorem ne_tI {j : Fin (KK M)} (h : j ≠ tI M) : j.val ≠ 0 := by
  intro h'; apply h; ext; simp [tI, h']


/-- unary scan: copies a run of `1`s on the input as marks on tape `j` -/
theorem ph_unary (c : (S M).Cfg) (s s' : St M.K M.k) (j : Fin (KK M)) (hjI : j ≠ tI M) (hjO : j ≠ tO M)
    (hs : s ≠ .halt)
    (hraw : ∀ a : Fin (KK M) → Sy M, raw M s a = if a (tI M) = z1 M then
      (s, Function.update (A1 M a (tI M) (a (tI M)) .right) j (mk M, .right))
      else (s', Function.update (A1 M a (tI M) (a (tI M)) .right) j (a j, .left)))
    (hst : c.state = s) (A : ℕ)
    (hI : ∀ i < A, c.cells (tI M) (c.head (tI M) + i) = z1 M)
    (hI' : c.cells (tI M) (c.head (tI M) + A) = z0 M)
    (hS : ∀ i ≤ A, c.cells j (c.head j + i) = bl M) :
    ∃ c', (S M).step^[A + 1] c = c' ∧ c'.state = s' ∧
      c'.head (tI M) = c.head (tI M) + A + 1 ∧ c'.head j = c.head j + A - 1 ∧
      (∀ r, c'.cells j r = if c.head j ≤ r ∧ r < c.head j + A then mk M else c.cells j r) ∧
      Frame c c' [tI M, j] := by
  have hIj : tI M ≠ j := Ne.symm hjI
  have hIO : tI M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have hjO' : j ≠ tO M := hjO
  have hmI : mv3 (tI M) j (tO M) .right .right .stay (tI M) = .right := by simp [mv3, hIj, hIO]
  have hmj : mv3 (tI M) j (tO M) .right .right .stay j = .right := by simp [mv3, hjO']
  have hmO : mv3 (tI M) j (tO M) .right .right .stay (tO M) = .stay := by simp [mv3]
  have key := lock3 c (fun _ => s) (fun _ => hs) hst (tI M) j (tO M) hIj hIO hjO' .right .right .stay
    (fun a => a (tI M)) (fun _ => mk M) (fun a => a (tO M)) A
    (by
      intro i hi
      have h1 : rd3 c (tI M) j (tO M) .right .right .stay i (tI M) = z1 M := by
        simp only [rd3, hmI, posn]; exact hI i hi
      rw [hraw, if_pos h1]; simp only [A1]; rw [pad2 _ _ _ (tO M) _ _ hIO hjO'])
    (fun i hi => fine_rd _ _ _ (by simp))
    (fun i hi => fine_w _ _ _ _ (ne_tI hjI) (by simp only [rd3, hmj, posn]; rw [hS i (by omega)]; exact sy_ne.1.symm) (by simp [mk, st]))
    (fun i hi => fine_rd _ _ _ (by simp))
    (by simp) (by simp) (fun _ _ _ => rfl) (by simp) (by simp) (by simp)
  have hjI' : j ≠ tI M := hjI
  have hOI : tO M ≠ tI M := Ne.symm hIO
  have hOj : tO M ≠ j := Ne.symm hjO'
  have r1 : rd ((S M).step^[A] c) (tI M) = z0 M := by
    rw [key]; simp only [rd, Function.update_apply, if_neg hIj, if_neg hIO, if_true, newCells, posn]
    simpa using hI'
  have r2 : rd ((S M).step^[A] c) j = bl M := by
    rw [key]; simp only [rd, Function.update_apply, if_neg hjO', if_true, newCells, posn]
    simpa using hS A le_rfl
  have hr : raw M ((S M).step^[A] c).state (rd ((S M).step^[A] c)) =
      (s', U3 (rd ((S M).step^[A] c)) (tI M) j (tO M) (z0 M, .right) (bl M, .left)
        (rd ((S M).step^[A] c) (tO M), .stay)) := by
    rw [key, hraw]; simp only []; rw [← key, r1, if_neg sy_ne.2.2.2.2.2.2.2.2.2.1]
    simp only [A1]; rw [pad2 _ _ _ (tO M) _ _ hIO hjO', r2]
  have e := step3 _ s' (tI M) j (tO M) hIj hIO hjO' _ _ _ (by rw [key]; exact hs) hr
    (by rw [r1]; exact fine_rd (tI M) (z0 M) .right (by simp [z0, st]))
    (by rw [r2]; exact fine_w j (bl M) (bl M) .left (ne_tI hjI) (by simp [bl, st]) (by simp [bl, st]))
    (fine_rd _ _ _ (by simp))
  refine ⟨_, by rw [Function.iterate_succ_apply', e], rfl, ?_, ?_, ?_, ?_⟩
  · simp [key, Function.update_apply, hIj, hIO, posn, mvh]
  · simp [key, Function.update_apply, hjO', posn, mvh]
  · intro r
    simp only [Function.update_apply, if_neg hjO', if_true]
    rw [key]
    simp only [Function.update_apply, if_neg hjO', if_true, newCells, posn]
    by_cases hr' : r = c.head j + A
    · subst hr'; simp [hS A le_rfl]
    · simp [hr']
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    obtain ⟨h1, h2⟩ := hl
    by_cases h3 : l = tO M
    · subst h3
      simp only [Function.update_apply, if_true, key, newCells_stay, rd, if_neg hOj, if_neg hOI]
      simp [mvh, posn]
    · simp [Function.update_apply, h1, h2, h3, key]

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem step1 (c : (S M).Cfg) (s' : St M.K M.k) (j : Fin (KK M)) (x : Sy M × Move)
    (hq : c.state ≠ .halt) (hr : raw M c.state (rd c) = (s', Function.update (keep M (rd c)) j x))
    (f : Fine j (rd c j) x) :
    (S M).step c = ⟨s', Function.update c.cells j (Function.update (c.cells j) (c.head j) x.1),
      Function.update c.head j (mvh (c.head j) x.2)⟩ := by
  rw [step_raw c s' _ hq hr (fun i => by
    simp only [Function.update_apply, keep]
    by_cases i1 : i = j
    · subst i1; simpa using f
    simp only [i1, if_false]; exact fine_keep _ _)]
  congr 1
  · funext l
    simp only [Function.update_apply, keep]
    by_cases i1 : l = j
    · subst i1; simp
    simp [i1, rd]
  · funext l
    simp only [Function.update_apply, keep]
    by_cases i1 : l = j
    · subst i1; simp
    simp [i1, mvh]

theorem step2 (c : (S M).Cfg) (s' : St M.K M.k) (j j' : Fin (KK M)) (hjj : j ≠ j') (x x' : Sy M × Move)
    (hq : c.state ≠ .halt)
    (hr : raw M c.state (rd c) = (s', Function.update (Function.update (keep M (rd c)) j x) j' x'))
    (f : Fine j (rd c j) x) (f' : Fine j' (rd c j') x') :
    (S M).step c = ⟨s', Function.update (Function.update c.cells j (Function.update (c.cells j) (c.head j) x.1))
      j' (Function.update (c.cells j') (c.head j') x'.1),
      Function.update (Function.update c.head j (mvh (c.head j) x.2)) j' (mvh (c.head j') x'.2)⟩ := by
  rw [step_raw c s' _ hq hr (fun i => by
    simp only [Function.update_apply, keep]
    by_cases i2 : i = j'
    · subst i2; simpa using f'
    by_cases i1 : i = j
    · subst i1; simpa [i2] using f
    simp only [i1, i2, if_false]; exact fine_keep _ _)]
  congr 1
  · funext l
    simp only [Function.update_apply, keep]
    by_cases i2 : l = j'
    · subst i2; simp
    by_cases i1 : l = j
    · subst i1; simp [i2]
    simp [i1, i2, rd]
  · funext l
    simp only [Function.update_apply, keep]
    by_cases i2 : l = j'
    · subst i2; simp
    by_cases i1 : l = j
    · subst i1; simp [i2]
    simp [i1, i2, mvh]

theorem frame3 (c : (S M).Cfg) (s : St M.K M.k) (j1 j2 j3 : Fin (KK M)) (X1 X2 X3 : ℕ → Sy M)
    (y1 y2 y3 : ℕ) :
    Frame c ⟨s, Function.update (Function.update (Function.update c.cells j1 X1) j2 X2) j3 X3,
      Function.update (Function.update (Function.update c.head j1 y1) j2 y2) j3 y3⟩ [j1, j2, j3] := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  simp [Function.update_apply, hl.1, hl.2.1, hl.2.2]

theorem frame2 (c : (S M).Cfg) (s : St M.K M.k) (j1 j2 : Fin (KK M)) (X1 X2 : ℕ → Sy M)
    (y1 y2 : ℕ) :
    Frame c ⟨s, Function.update (Function.update c.cells j1 X1) j2 X2,
      Function.update (Function.update c.head j1 y1) j2 y2⟩ [j1, j2] := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  simp [Function.update_apply, hl.1, hl.2]

theorem frame1 (c : (S M).Cfg) (s : St M.K M.k) (j1 : Fin (KK M)) (X1 : ℕ → Sy M) (y1 : ℕ) :
    Frame c ⟨s, Function.update c.cells j1 X1, Function.update c.head j1 y1⟩ [j1] := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  simp [Function.update_apply, hl]

theorem frame_state (c : (S M).Cfg) (s : St M.K M.k) : Frame c {c with state := s} [] :=
  fun _ _ => ⟨rfl, rfl⟩

/-- input tape never changes -/
theorem step_I (c : (S M).Cfg) : ((S M).step c).cells (tI M) = c.cells (tI M) := by
  simp only [MultitapeTM.step]
  funext p
  simp only [Function.update_apply]
  split_ifs with h
  · subst h
    exact (S M).input_readonly _ _
  · rfl

theorem iter_I (t : ℕ) (c : (S M).Cfg) : ((S M).step^[t] c).cells (tI M) = c.cells (tI M) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, step_I]

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

/-- copy input bits to tape `D`, counting down on tape `Cn` -/
theorem ph_copy (c : (S M).Cfg) (σ : ℕ → St M.K M.k) (hs : ∀ i, σ i ≠ .halt) (hst : c.state = σ 0)
    (D Cn : Fin (KK M)) (hID : tI M ≠ D) (hIC : tI M ≠ Cn) (hDC : D ≠ Cn) (N : ℕ)
    (hraw : ∀ i < N, raw M (σ i) (rd3 c (tI M) D Cn .right .right .left i) =
      (σ (i + 1), Function.update (Function.update (A1 M (rd3 c (tI M) D Cn .right .right .left i) (tI M)
        (c.cells (tI M) (c.head (tI M) + i)) .right) D
        (bitS M (decide (c.cells (tI M) (c.head (tI M) + i) = z1 M)), .right))
        Cn (c.cells Cn (c.head Cn - i), .left)))
    (hI : ∀ i < N, c.cells (tI M) (c.head (tI M) + i) ≠ st M)
    (hD : ∀ i < N, c.cells D (c.head D + i) ≠ st M)
    (hC : ∀ i < N, c.cells Cn (c.head Cn - i) ≠ st M) (hN : N ≤ c.head Cn) :
    ∃ c', (S M).step^[N] c = c' ∧ c'.state = σ N ∧
      c'.head (tI M) = c.head (tI M) + N ∧ c'.head D = c.head D + N ∧ c'.head Cn = c.head Cn - N ∧
      (∀ r, c'.cells D r = if c.head D ≤ r ∧ r < c.head D + N then
        bitS M (decide (c.cells (tI M) (c.head (tI M) + (r - c.head D)) = z1 M)) else c.cells D r) ∧
      c'.cells Cn = c.cells Cn ∧ Frame c c' [tI M, D, Cn] := by
  have hm1 : mv3 (tI M) D Cn .right .right .left (tI M) = .right := by simp [mv3, hID, hIC]
  have hm2 : mv3 (tI M) D Cn .right .right .left D = .right := by simp [mv3, hDC]
  have hm3 : mv3 (tI M) D Cn .right .right .left Cn = .left := by simp [mv3]
  have hDI : D ≠ tI M := Ne.symm hID
  have hCI : Cn ≠ tI M := Ne.symm hIC
  have key := lock3 c σ hs hst (tI M) D Cn hID hIC hDC .right .right .left
    (fun a => a (tI M)) (fun a => bitS M (decide (a (tI M) = z1 M))) (fun a => a Cn) N
    (by
      intro i hi
      rw [hraw i hi]
      simp only [A1]
      congr 3 <;> simp [rd3, hm1, hm3, posn])
    (fun i hi => fine_rd _ _ _ (by simp))
    (fun i hi => fine_w _ _ _ _ (ne_tI hDI) (by simp only [rd3, hm2, posn]; exact hD i hi) (by simp))
    (fun i hi => fine_rd _ _ _ (by simp only [rd3, hm3, posn]; intro h; exact absurd h (hC i hi)))
    (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ => hN)
  refine ⟨_, key, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, hID, hIC, posn]
  · simp [Function.update_apply, hDC, posn]
  · simp [Function.update_apply, posn]
  · intro r
    simp only [Function.update_apply, if_neg hDC, if_true, newCells, rd3, hm1, posn]
  · simp only [Function.update_apply, if_true]
    funext r
    simp only [newCells, rd3, hm3, posn]
    split_ifs with h
    · congr 1; omega
    · rfl
  · exact frame3 _ _ _ _ _ _ _ _ _ _ _

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

/-- flag after reading `i` bits of the `A`-bit binary of `n` -/
def fl (A n : ℕ) : ℕ → Fin 4
  | 0 => 0
  | i + 1 => gf (fl A n i) (n.testBit (A - 1 - i))

theorem step_start (c : (S M).Cfg) (hs : c.state = .start) (hh : ∀ i, c.head i = 0)
    (hc : ∀ i, c.cells i 0 = st M) :
    (S M).step c = ⟨.a1, c.cells, fun i => if i.val ≤ 7 then 1 else 0⟩ := by
  have hr : raw M c.state (rd c) = (.a1, fun i => (rd c i, if i.val ≤ 7 then .right else .stay)) := by
    rw [hs]; rfl
  rw [step_raw c _ _ (by rw [hs]; simp) hr (fun i => fine_rd _ _ _ (by split_ifs <;> simp))]
  congr 1
  · funext i
    simp only [rd, Function.update_eq_self]
  · funext i
    simp only [hh]; split_ifs <;> rfl

theorem ph_header (c : (S M).Cfg) (hs : c.state = .start) (hh : ∀ i, c.head i = 0)
    (hc0 : ∀ i, c.cells i 0 = st M) (hbl : ∀ i, i ≠ tI M → ∀ p, 1 ≤ p → c.cells i p = bl M)
    (A C n q : ℕ) (hA : 1 ≤ A)
    (hI1 : ∀ i < A, c.cells (tI M) (1 + i) = z1 M) (hI2 : c.cells (tI M) (A + 1) = z0 M)
    (hI3 : ∀ i < A, c.cells (tI M) (A + 2 + i) = bitS M (n.testBit (A - 1 - i)))
    (hI4 : ∀ i < C, c.cells (tI M) (2 * A + 2 + i) = z1 M) (hI5 : c.cells (tI M) (2 * A + 2 + C) = z0 M)
    (hI6 : ∀ i < C, c.cells (tI M) (2 * A + 3 + C + i) = bitS M (q.testBit (C - 1 - i))) :
    ∃ c', (S M).step^[2 * A + 2 * C + 5] c = c' ∧ c'.state = .dec ∧
      c'.head (tI M) = 2 * A + 2 * C + 3 ∧
      c'.head (tO M) = 1 ∧ c'.cells (tO M) = c.cells (tO M) ∧
      c'.head (tNB M) = A + 1 ∧ (∀ r, 1 ≤ r → r ≤ A → c'.cells (tNB M) r = bitS M (n.testBit (A - r))) ∧
      c'.cells (tNB M) 0 = st M ∧
      c'.head (tDL M) = 1 ∧ c'.cells (tDL M) 1 = (if fl A n A = 2 then z1 M else z0 M) ∧
      c'.head (tQB M) = C ∧ c'.cells (tQB M) 0 = st M ∧ c'.cells (tQB M) (C + 1) = bl M ∧
      (∀ r, 1 ≤ r → r ≤ C → c'.cells (tQB M) r = bitS M (q.testBit (C - r))) ∧
      c'.head (tQR M) = 1 ∧ c'.cells (tQR M) = c.cells (tQR M) ∧
      Frame c c' [tI M, tO M, tSA M, tNB M, tSC M, tQB M, tQR M, tDL M] := by
  have e1 := step_start c hs hh hc0
  set c1 : (S M).Cfg := ⟨.a1, c.cells, fun i => if i.val ≤ 7 then 1 else 0⟩ with hc1
  -- a1
  obtain ⟨c2, e2, s2, hI2', hS2, cS2, F2⟩ := ph_unary c1 .a1 (.a2 0) (tSA M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by simp)
    (fun a => rfl) rfl A
    (fun i hi => by simpa [c1, tI, Nat.add_comm] using hI1 i hi)
    (by simpa [c1, tI, Nat.add_comm] using hI2)
    (fun i hi => hbl _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) _ (by simp [c1, tSA]))
  have hI_2 : c2.cells (tI M) = c.cells (tI M) := by rw [← e2, iter_I]
  have h2SA : c1.head (tSA M) = 1 := by simp [c1, tSA]
  have h2I : c1.head (tI M) = 1 := by simp [c1, tI]
  -- a2
  obtain ⟨c3, e3, s3, h3I, h3NB, h3SA, cNB3, cSA3, F3⟩ := ph_copy c2 (fun i => .a2 (fl A n i)) (fun i => by simp)
    s2 (tNB M) (tSA M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) A
    (by
      intro i hi
      have hmk : rd3 c2 (tI M) (tNB M) (tSA M) .right .right .left i (tSA M) = mk M := by
        simp only [rd3, mv3, if_true, posn]
        rw [cS2, hS2, h2SA]; simp only [if_pos (show 1 ≤ 1 + A - 1 - i ∧ 1 + A - 1 - i < 1 + A by omega)]
      have hb' : c2.cells (tI M) (c2.head (tI M) + i) = bitS M (n.testBit (A - 1 - i)) := by
        rw [hI_2, hI2', h2I, ← hI3 i hi]; congr 1; omega
      have hb : rd3 c2 (tI M) (tNB M) (tSA M) .right .right .left i (tI M) = bitS M (n.testBit (A - 1 - i)) := by
        rw [← hb']; simp [rd3, mv3, posn, show tI M ≠ tSA M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), show tI M ≠ tNB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])]
      have hsa : c2.cells (tSA M) (c2.head (tSA M) - i) =
          rd3 c2 (tI M) (tNB M) (tSA M) .right .right .left i (tSA M) := by simp [rd3, mv3, posn]
      simp only [raw]
      rw [if_pos hmk, hb, hb', hsa, bitS_dec]
      rfl)
    (fun i hi => by rw [hI_2, hI2', h2I]; rw [show 1 + A + 1 + i = A + 2 + i by omega, hI3 i hi]; simp)
    (fun i hi => by
      rw [(F2 (tNB M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F2 (tNB M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2]
      simp only [c1]; rw [hbl _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) _ (by simp [tNB])]; simp [bl, st])
    (fun i hi => by
      rw [cS2, hS2, h2SA]; simp only [if_pos (show 1 ≤ 1 + A - 1 - i ∧ 1 + A - 1 - i < 1 + A by omega)]
      simp [mk, st])
    (by rw [hS2, h2SA]; omega)
  have hI_3 : c3.cells (tI M) = c.cells (tI M) := by rw [← e3, iter_I, hI_2]
  have h2NB : c2.head (tNB M) = 1 := by rw [(F2 (tNB M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2]; simp [c1, tNB]
  have h2DL : c2.head (tDL M) = 1 := by rw [(F2 (tDL M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2]; simp [c1, tDL]
  have h3DL : c3.head (tDL M) = 1 := by rw [(F3 (tDL M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, h2DL]
  have r3SA : rd c3 (tSA M) = st M := by
    simp only [rd]; rw [cSA3, h3SA, hS2, h2SA, show 1 + A - 1 - A = 0 by omega, cS2, h2SA]
    simp only [show ¬(1 ≤ 0 ∧ 0 < 1 + A) by omega, if_false]; exact hc0 _
  have r3DL : rd c3 (tDL M) = bl M := by
    simp only [rd]; rw [h3DL, (F3 (tDL M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F2 (tDL M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1]
    exact hbl _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) _ le_rfl
  have e4 := step1 c3 .c1 (tDL M) (if fl A n A = 2 then z1 M else z0 M, .stay) (by rw [s3]; simp)
    (by rw [s3]; simp only [raw]; rw [r3SA, if_neg (by simp [st, mk])]; rfl)
    (by rw [r3DL]; exact fine_w _ _ _ _ (by simp [tDL]) (by simp [bl, st]) (by split_ifs <;> simp [z0, z1, st]))
  have F4 : Frame c3 ((S M).step c3) [tDL M] := by rw [e4]; exact frame1 _ _ _ _ _
  have s4 : ((S M).step c3).state = .c1 := by rw [e4]
  have hI_4 : ((S M).step c3).cells (tI M) = c.cells (tI M) := by rw [step_I, hI_3]
  have cDL4 : ((S M).step c3).cells (tDL M) 1 = (if fl A n A = 2 then z1 M else z0 M) := by
    rw [e4]; simp [h3DL]
  have h4DL : ((S M).step c3).head (tDL M) = 1 := by rw [e4]; simp [h3DL, mvh]
  generalize hc4 : (S M).step c3 = c4 at F4 s4 hI_4 cDL4 h4DL
  have h4I : c4.head (tI M) = 2 * A + 2 := by
    rw [(F4 (tI M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, h3I, hI2', h2I]; omega
  have h4SC : c4.head (tSC M) = 1 := by
    rw [(F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F3 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2]; simp [c1, tSC]
  -- c1
  obtain ⟨c5, e5, s5, h5I, h5SC, cSC5, F5⟩ := ph_unary c4 .c1 .c2 (tSC M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by simp)
    (fun a => rfl) s4 C
    (fun i hi => by rw [hI_4, h4I]; exact hI4 i hi)
    (by rw [hI_4, h4I]; exact hI5)
    (fun i hi => by
      rw [h4SC, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F3 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1]
      exact hbl _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) _ (by omega))
  have hI_5 : c5.cells (tI M) = c.cells (tI M) := by rw [← e5, iter_I, hI_4]
  have h5QB : c5.head (tQB M) = 1 := by
    rw [(F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F3 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2]; simp [c1, tQB]
  have cQB5 : ∀ p, c5.cells (tQB M) p = c.cells (tQB M) p := by
    intro p; rw [(F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F3 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1]
  -- c2
  obtain ⟨c6, e6, s6, h6I, h6QB, h6SC, cQB6, cSC6, F6⟩ := ph_copy c5 (fun _ => .c2) (fun i => by simp)
    s5 (tQB M) (tSC M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) C
    (by
      intro i hi
      have hmk : rd3 c5 (tI M) (tQB M) (tSC M) .right .right .left i (tSC M) = mk M := by
        simp only [rd3, mv3, if_true, posn]
        rw [cSC5, h5SC, h4SC]; simp only [if_pos (show 1 ≤ 1 + C - 1 - i ∧ 1 + C - 1 - i < 1 + C by omega)]
      have hb : rd3 c5 (tI M) (tQB M) (tSC M) .right .right .left i (tI M) =
          c5.cells (tI M) (c5.head (tI M) + i) := by
        simp [rd3, mv3, posn, show tI M ≠ tSC M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), show tI M ≠ tQB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])]
      have hsa : c5.cells (tSC M) (c5.head (tSC M) - i) =
          rd3 c5 (tI M) (tQB M) (tSC M) .right .right .left i (tSC M) := by simp [rd3, mv3, posn]
      simp only [raw]
      rw [if_pos hmk, hb, hsa])
    (fun i hi => by
      rw [hI_5, h5I, h4I, show 2 * A + 2 + C + 1 + i = 2 * A + 3 + C + i by omega, hI6 i hi]; simp)
    (fun i hi => by rw [h5QB, cQB5]; rw [hbl _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) _ (by omega)]; simp [bl, st])
    (fun i hi => by
      rw [cSC5, h5SC, h4SC]; simp only [if_pos (show 1 ≤ 1 + C - 1 - i ∧ 1 + C - 1 - i < 1 + C by omega)]
      simp [mk, st])
    (by rw [h5SC, h4SC]; omega)
  have r6SC : rd c6 (tSC M) = st M := by
    simp only [rd]; rw [cSC6, h6SC, h5SC, h4SC, show 1 + C - 1 - C = 0 by omega, cSC5, h4SC]
    simp only [show ¬ (1 ≤ 0 ∧ 0 < 1 + C) by omega, if_false]
    rw [(F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F3 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1]; exact hc0 _
  have r6QB : rd c6 (tQB M) = bl M := by
    simp only [rd]; rw [cQB6, h6QB, h5QB]
    simp only [show ¬ (1 ≤ 1 + C ∧ 1 + C < 1 + C) by omega, if_false]
    rw [cQB5]; exact hbl _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) _ (by omega)
  have e7 := step1 c6 .dec (tQB M) (bl M, .left) (by rw [s6]; simp)
    (by rw [s6]; simp only [raw]; rw [r6SC, if_neg (by simp [st, mk]), r6QB]; rfl)
    (by rw [r6QB]; exact fine_w _ _ _ _ (by simp [tQB]) (by simp [bl, st]) (by simp [bl, st]))
  have F7 : Frame c6 ((S M).step c6) [tQB M] := by rw [e7]; exact frame1 _ _ _ _ _
  have F1 : Frame c c1 [tI M, tO M, tSA M, tNB M, tSC M, tQB M, tQR M, tDL M] := by
    intro l hl
    refine ⟨rfl, ?_⟩
    simp only [c1, hh]
    have : 8 ≤ l.val := by
      by_contra h
      apply hl
      have : l.val < 8 := by omega
      obtain ⟨v, hv⟩ := l
      simp only at this
      interval_cases v <;> simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL]
    simp only [show ¬ l.val ≤ 7 by omega, if_false]
  have hiter : (S M).step^[2 * A + 2 * C + 5] c = (S M).step c6 := by
    rw [show 2 * A + 2 * C + 5 = 1 + (A + 1) + A + 1 + (C + 1) + C + 1 by omega]
    rw [iter_add (1 + (A + 1) + A + 1 + (C + 1) + C) 1, iter_add (1 + (A + 1) + A + 1 + (C + 1)) C,
      iter_add (1 + (A + 1) + A + 1) (C + 1), iter_add (1 + (A + 1) + A) 1, iter_add (1 + (A + 1)) A,
      iter_add 1 (A + 1),
      Function.iterate_one, e1, e2, e3, hc4, e5, e6]
  refine ⟨_, hiter, by rw [e7], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, h6I, h5I, h4I]; omega
  · rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F6 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2,
      (F3 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2]; simp [c1, tO]
  · rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F6 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1,
      (F3 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1]
  · rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F6 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, h3NB, h2NB]
    omega
  · intro r hr1 hr2
    rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F6 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, cNB3, h2NB,
      if_pos (by omega), hI_2, hI2', h2I, show 1 + A + 1 + (r - 1) = A + 2 + (r - 1) by omega,
      hI3 (r - 1) (by omega), bitS_dec, show A - 1 - (r - 1) = A - r by omega]
  · rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F6 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, cNB3, h2NB,
      if_neg (by omega), (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1]; exact hc0 _
  · rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F6 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, h4DL]
  · rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F6 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, cDL4]
  · rw [e7]; simp [h6QB, h5QB, mvh]
  · rw [e7]; simp only [Function.update_apply, if_true, h6QB, h5QB]
    rw [if_neg (by omega), cQB6, h5QB, if_neg (by omega), cQB5]; exact hc0 _
  · rw [e7]; simp only [Function.update_apply, if_true, h6QB, h5QB]
    rw [if_pos (by omega)]
  · intro r hr1 hr2
    rw [e7]; simp only [Function.update_apply, if_true, h6QB, h5QB]
    rw [if_neg (by omega), cQB6, h5QB, if_pos (by omega), hI_5, h5I, h4I,
      show 2 * A + 2 + C + 1 + (r - 1) = 2 * A + 3 + C + (r - 1) by omega,
      hI6 (r - 1) (by omega), bitS_dec, show C - 1 - (r - 1) = C - r by omega]
  · rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F6 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2,
      (F3 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2]; simp [c1, tQR]
  · rw [(F7 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F6 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F5 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F4 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1,
      (F3 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, (F2 _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1]
  · refine Frame.mono ((((((F1.trans F2).trans F3).trans F4).trans F5).trans F6).trans F7) ?_
    intro l hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    tauto

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem lock2 (c : (S M).Cfg) (σ : ℕ → St M.K M.k) (hs : ∀ i, σ i ≠ .halt) (hcs : c.state = σ 0)
    (j1 j2 d : Fin (KK M)) (h12 : j1 ≠ j2) (h1d : j1 ≠ d) (h2d : j2 ≠ d)
    (m1 m2 : Move) (w1 w2 : (Fin (KK M) → Sy M) → Sy M) (N : ℕ)
    (hraw : ∀ i < N, raw M (σ i) (rd3 c j1 j2 d m1 m2 .stay i) =
      (σ (i + 1), Function.update (Function.update (keep M (rd3 c j1 j2 d m1 m2 .stay i)) j1
        (w1 (rd3 c j1 j2 d m1 m2 .stay i), m1)) j2 (w2 (rd3 c j1 j2 d m1 m2 .stay i), m2)))
    (f1 : ∀ i < N, Fine j1 (rd3 c j1 j2 d m1 m2 .stay i j1) (w1 (rd3 c j1 j2 d m1 m2 .stay i), m1))
    (f2 : ∀ i < N, Fine j2 (rd3 c j1 j2 d m1 m2 .stay i j2) (w2 (rd3 c j1 j2 d m1 m2 .stay i), m2))
    (s1 : m1 = .stay → ∀ i < N, w1 (rd3 c j1 j2 d m1 m2 .stay i) = rd3 c j1 j2 d m1 m2 .stay i j1)
    (s2 : m2 = .stay → ∀ i < N, w2 (rd3 c j1 j2 d m1 m2 .stay i) = rd3 c j1 j2 d m1 m2 .stay i j2)
    (l1 : m1 = .left → N ≤ c.head j1) (l2 : m2 = .left → N ≤ c.head j2) :
    (S M).step^[N] c = ⟨σ N,
      Function.update (Function.update c.cells
        j1 (newCells (c.cells j1) (c.head j1) m1 (fun i => w1 (rd3 c j1 j2 d m1 m2 .stay i)) N))
        j2 (newCells (c.cells j2) (c.head j2) m2 (fun i => w2 (rd3 c j1 j2 d m1 m2 .stay i)) N),
      Function.update (Function.update c.head
        j1 (posn (c.head j1) m1 N)) j2 (posn (c.head j2) m2 N)⟩ := by
  have key := lock3 c σ hs hcs j1 j2 d h12 h1d h2d m1 m2 .stay w1 w2 (fun a => a d) N
    (fun i hi => by rw [hraw i hi, pad2 _ _ _ d _ _ h1d h2d])
    f1 f2 (fun i hi => fine_rd _ _ _ (by simp)) s1 s2 (fun _ _ _ => rfl) l1 l2 (by simp)
  rw [key]
  have hd1 : d ≠ j1 := Ne.symm h1d
  have hd2 : d ≠ j2 := Ne.symm h2d
  congr 1
  · funext l
    simp only [Function.update_apply, newCells_stay]
    by_cases h : l = d
    · subst h; simp [hd1, hd2]
    · simp [h]
  · funext l
    simp only [Function.update_apply]
    by_cases h : l = d
    · subst h; simp [hd1, hd2, posn]
    · simp [h]

theorem lock1 (c : (S M).Cfg) (σ : ℕ → St M.K M.k) (hs : ∀ i, σ i ≠ .halt) (hcs : c.state = σ 0)
    (j1 d1 d2 : Fin (KK M)) (h12 : j1 ≠ d1) (h1d : j1 ≠ d2) (h2d : d1 ≠ d2)
    (m1 : Move) (w1 : (Fin (KK M) → Sy M) → Sy M) (N : ℕ)
    (hraw : ∀ i < N, raw M (σ i) (rd3 c j1 d1 d2 m1 .stay .stay i) =
      (σ (i + 1), A1 M (rd3 c j1 d1 d2 m1 .stay .stay i) j1 (w1 (rd3 c j1 d1 d2 m1 .stay .stay i)) m1))
    (f1 : ∀ i < N, Fine j1 (rd3 c j1 d1 d2 m1 .stay .stay i j1) (w1 (rd3 c j1 d1 d2 m1 .stay .stay i), m1))
    (s1 : m1 = .stay → ∀ i < N, w1 (rd3 c j1 d1 d2 m1 .stay .stay i) = rd3 c j1 d1 d2 m1 .stay .stay i j1)
    (l1 : m1 = .left → N ≤ c.head j1) :
    (S M).step^[N] c = ⟨σ N,
      Function.update c.cells j1 (newCells (c.cells j1) (c.head j1) m1
        (fun i => w1 (rd3 c j1 d1 d2 m1 .stay .stay i)) N),
      Function.update c.head j1 (posn (c.head j1) m1 N)⟩ := by
  have key := lock2 c σ hs hcs j1 d1 d2 h12 h1d h2d m1 .stay w1 (fun a => a d1) N
    (fun i hi => by
      rw [hraw i hi]; simp only [A1]
      congr 1; funext l; simp only [Function.update_apply, keep]
      by_cases h : l = d1
      · subst h; simp [Ne.symm h12]
      · simp [h])
    f1 (fun i hi => fine_rd _ _ _ (by simp)) s1 (fun _ _ _ => rfl) l1 (by simp)
  rw [key]
  have hd1 : d1 ≠ j1 := Ne.symm h12
  congr 1
  · funext l
    simp only [Function.update_apply, newCells_stay]
    by_cases h : l = d1
    · subst h; simp [hd1]
    · simp [h]
  · funext l
    simp only [Function.update_apply]
    by_cases h : l = d1
    · subst h; simp [hd1, posn]
    · simp [h]

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem dec_bits (w : ℕ) (hw : 1 ≤ w) : ∃ z, w.testBit z = true ∧ (∀ j < z, w.testBit j = false) ∧
    (w - 1).testBit z = false ∧ (∀ j < z, (w - 1).testBit j = true) ∧
    (∀ j, z < j → (w - 1).testBit j = w.testBit j) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  rcases Nat.mod_two_eq_zero_or_one w with h | h
  · obtain ⟨z, h1, h2, h3, h4, h5⟩ := ih (w / 2) (by omega) (by omega)
    have hd : (w - 1) / 2 = w / 2 - 1 := by omega
    refine ⟨z + 1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.testBit_succ]; exact h1
    · intro j hj
      rcases j with _ | j
      · rw [Nat.testBit_zero]; simp [h]
      · rw [Nat.testBit_succ]; exact h2 j (by omega)
    · rw [Nat.testBit_succ, hd]; exact h3
    · intro j hj
      rcases j with _ | j
      · rw [Nat.testBit_zero]; simp; omega
      · rw [Nat.testBit_succ, hd]; exact h4 j (by omega)
    · intro j hj
      rcases j with _ | j
      · omega
      · rw [Nat.testBit_succ, Nat.testBit_succ, hd]; exact h5 j (by omega)
  · refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.testBit_zero]; simp [h]
    · intro j hj; omega
    · rw [Nat.testBit_zero]; simp; omega
    · intro j hj; omega
    · intro j hj
      rcases j with _ | j
      · omega
      · rw [Nat.testBit_succ, Nat.testBit_succ]; congr 1; omega

/-- walking one tape without writing -/
theorem walk1 (c : (S M).Cfg) (s : St M.K M.k) (hs : s ≠ .halt) (hcs : c.state = s)
    (j d1 d2 : Fin (KK M)) (h12 : j ≠ d1) (h1d : j ≠ d2) (h2d : d1 ≠ d2) (mv : Move) (N : ℕ)
    (hraw : ∀ i < N, raw M s (rd3 c j d1 d2 mv .stay .stay i) =
      (s, A1 M (rd3 c j d1 d2 mv .stay .stay i) j (c.cells j (posn (c.head j) mv i)) mv))
    (hst : ∀ i < N, c.cells j (posn (c.head j) mv i) = st M → mv ≠ .left)
    (hl : mv = .left → N ≤ c.head j) :
    (S M).step^[N] c = ⟨s, c.cells, Function.update c.head j (posn (c.head j) mv N)⟩ := by
  have hm : mv3 j d1 d2 mv .stay .stay j = mv := by simp [mv3, h12, h1d]
  have key := lock1 c (fun _ => s) (fun _ => hs) hcs j d1 d2 h12 h1d h2d mv (fun a => a j) N
    (fun i hi => by
      rw [hraw i hi]; congr 2; simp [rd3, hm])
    (fun i hi => fine_rd _ _ _ (by simp only [rd3, hm]; exact hst i hi))
    (fun _ _ _ => rfl) hl
  rw [key]
  congr 1
  funext l
  simp only [Function.update_apply]
  split_ifs with h
  · subst h
    funext p
    cases mv with
    | left =>
      simp only [newCells, rd3, hm, posn]
      split_ifs with h'
      · congr 1; omega
      · rfl
    | stay => rfl
    | right =>
      simp only [newCells, rd3, hm, posn]
      split_ifs with h'
      · congr 1; omega
      · rfl
  · rfl

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem decrun (c : (S M).Cfg) (hs : c.state = .dec) (z : ℕ) (hz : z ≤ c.head (tQB M))
    (h0 : ∀ i < z, c.cells (tQB M) (c.head (tQB M) - i) = z0 M) :
    (S M).step^[z] c = ⟨.dec, Function.update c.cells (tQB M) (fun r =>
        if r ≤ c.head (tQB M) ∧ c.head (tQB M) < r + z then z1 M else c.cells (tQB M) r),
      Function.update c.head (tQB M) (c.head (tQB M) - z)⟩ := by
  have hm : mv3 (tQB M) (tI M) (tO M) .left .stay .stay (tQB M) = .left := by simp [mv3]; (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have key := lock1 c (fun _ => .dec) (fun _ => by simp) hs (tQB M) (tI M) (tO M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
    .left (fun _ => z1 M) z
    (fun i hi => by
      have : rd3 c (tQB M) (tI M) (tO M) .left .stay .stay i (tQB M) = z0 M := by
        simp only [rd3, hm, posn]; exact h0 i hi
      simp only [raw]; rw [if_pos this])
    (fun i hi => fine_w _ _ _ _ (by simp [tQB]) (by simp only [rd3, hm, posn]; rw [h0 i hi]; simp [z0, st])
      (by simp [z1, st]))
    (by simp) (fun _ => hz)
  rw [key]; rfl

theorem ph_dec (C : ℕ) (v : ℕ) : ∀ (c : (S M).Cfg), c.state = .dec → c.head (tQB M) = C →
    c.cells (tQB M) 0 = st M → c.cells (tQB M) (C + 1) = bl M →
    (∀ r, 1 ≤ r → r ≤ C → c.cells (tQB M) r = bitS M (v.testBit (C - r))) → v < 2 ^ C →
    (∀ i < v, c.cells (tQR M) (c.head (tQR M) + i) = bl M) →
    ∃ t ≤ (v + 1) * (2 * C + 3), ∃ c', (S M).step^[t] c = c' ∧ c'.state = .x1 ∧
      c'.head (tQR M) = c.head (tQR M) + v ∧
      (∀ r, c'.cells (tQR M) r = if c.head (tQR M) ≤ r ∧ r < c.head (tQR M) + v then mk M
        else c.cells (tQR M) r) ∧ Frame c c' [tQB M, tQR M] := by
  induction v with
  | zero =>
    intro c hs hh h0 hC hb hv hR
    have e1 := decrun c hs C (by omega) (fun i hi => by
      rw [hh, hb _ (by omega) (by omega)]; simp [bitS])
    have r0 : rd ((S M).step^[C] c) (tQB M) = st M := by
      rw [e1]; simp only [rd, Function.update_apply, if_true, hh, Nat.sub_self]
      rw [if_neg (by omega), h0]
    have e2 := step_keep ((S M).step^[C] c) .x1 (by rw [e1]; simp)
      (by rw [e1]; simp only [raw]; rw [← e1, r0, if_neg (by simp [st, z0]), if_neg (by simp [st, z1])])
    refine ⟨C + 1, by simp only [zero_add, one_mul]; omega, _, by rw [Function.iterate_succ_apply', e2], rfl, ?_, ?_, ?_⟩
    · rw [e1]; simp [show tQR M ≠ tQB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])]
    · intro r; rw [e1]; simp [show tQR M ≠ tQB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])]
    · rw [e1]; exact frame1 _ _ _ _ _ |>.mono (by simp)
  | succ v ih =>
    intro c hs hh h0 hC hb hv hR
    obtain ⟨z, z1t, z2, z3, z4, z5⟩ := dec_bits (v + 1) (by omega)
    have hzC : z < C := by
      by_contra hc
      have : v + 1 = 0 := Nat.eq_of_testBit_eq (fun j => by
        rw [Nat.zero_testBit]
        by_cases hj : j < C
        · exact z2 j (by omega)
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))))
      omega
    simp only [Nat.add_sub_cancel] at z3 z4 z5
    -- run over the trailing zeros
    have e1 := decrun c hs z (by omega) (fun i hi => by
      rw [hh, hb _ (by omega) (by omega), show C - (C - i) = i by omega, z2 i hi]; rfl)
    obtain ⟨c1, hc1⟩ : ∃ x, (S M).step^[z] c = x := ⟨_, rfl⟩
    rw [hc1] at e1
    have r1Q : rd c1 (tQB M) = z1 M := by
      rw [e1]; simp only [rd, Function.update_apply, if_true, hh]
      rw [if_neg (by omega), hb _ (by omega) (by omega), show C - (C - z) = z by omega, z1t]; rfl
    have r1R : rd c1 (tQR M) = bl M := by
      rw [e1]; simp only [rd, Function.update_apply, if_neg (show tQR M ≠ tQB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))]
      simpa using hR 0 (by omega)
    have e2 := step2 c1 (.ret) (tQB M) (tQR M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (z0 M, .right) (mk M, .right) (by rw [e1]; simp)
      (by rw [e1]; simp only [raw]; rw [← e1, r1Q, if_neg (by simp [z1, z0])]; rfl)
      (by rw [r1Q]; exact fine_w _ _ _ _ (by simp [tQB]) (by simp [z1, st]) (by simp [z0, st]))
      (by rw [r1R]; exact fine_w _ _ _ _ (by simp [tQR]) (by simp [bl, st]) (by simp [mk, st]))
    obtain ⟨c2, hc2⟩ : ∃ x, (S M).step c1 = x := ⟨_, rfl⟩
    rw [hc2] at e2
    have h2Q : c2.head (tQB M) = C - z + 1 := by
      rw [e2]; simp [mvh, e1, hh, show tQB M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])]
    have c2Q : ∀ r, c2.cells (tQB M) r = if r = C - z then z0 M else
        if C - z < r ∧ r ≤ C then z1 M else c.cells (tQB M) r := by
      intro r
      rw [e2]; simp only [Function.update_apply, if_neg (show tQB M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])), if_true]
      rw [e1]; simp only [Function.update_apply, if_true, hh]
      by_cases hr : r = C - z
      · simp [hr]
      · simp only [hr, if_false]
        split_ifs <;> first | rfl | omega
    -- walk back right
    have e3 := walk1 c2 .ret (by simp) (by rw [e2]) (tQB M) (tI M) (tO M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
      .right z (fun i hi => by
        have : rd3 c2 (tQB M) (tI M) (tO M) .right .stay .stay i (tQB M) = z1 M := by
          simp only [rd3, mv3, if_true, show tQB M ≠ tO M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), show tQB M ≠ tI M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), if_false,
            posn]
          rw [c2Q, h2Q, if_neg (by omega), if_pos (by omega)]
        simp only [raw]; rw [if_neg (by rw [this]; simp [z1, bl])]
        congr 3)
      (by simp) (by simp)
    obtain ⟨c3, hc3⟩ : ∃ x, (S M).step^[z] c2 = x := ⟨_, rfl⟩
    rw [hc3] at e3
    have r3Q : rd c3 (tQB M) = bl M := by
      rw [e3]; simp only [rd, Function.update_apply, if_true, posn, h2Q]
      rw [c2Q, if_neg (by omega), if_neg (by omega), show C - z + 1 + z = C + 1 by omega, hC]
    have e4 := step1 c3 .dec (tQB M) (bl M, .left) (by rw [e3]; simp)
      (by rw [e3]; simp only [raw]; rw [← e3, r3Q, if_pos rfl]; rfl)
      (by rw [r3Q]; exact fine_w _ _ _ _ (by simp [tQB]) (by simp [bl, st]) (by simp [bl, st]))
    obtain ⟨c4, hc4⟩ : ∃ x, (S M).step c3 = x := ⟨_, rfl⟩
    rw [hc4] at e4
    have c4Q : ∀ r, c4.cells (tQB M) r = if r = C - z then z0 M else
        if C - z < r ∧ r ≤ C then z1 M else c.cells (tQB M) r := by
      intro r; rw [e4]; simp only [Function.update_apply, if_true]
      rw [e3]; simp only [Function.update_apply, if_true, posn, h2Q]
      by_cases hr : r = C + 1
      · subst hr; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), hC]
      · rw [if_neg (by omega), c2Q]
    have h4Q : c4.head (tQB M) = C := by
      rw [e4]; simp [mvh, e3, posn, h2Q]; omega
    have F4 : Frame c c4 [tQB M, tQR M] := by
      rw [e4, e3, e2, e1]
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
      simp [Function.update_apply, hl.1, hl.2]
    have h4R : c4.head (tQR M) = c.head (tQR M) + 1 := by
      rw [e4]; simp [show tQR M ≠ tQB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), e3, e2, mvh, e1]
    have c4R : ∀ r, c4.cells (tQR M) r = if r = c.head (tQR M) then mk M else c.cells (tQR M) r := by
      intro r
      rw [e4]; simp only [Function.update_apply, if_neg (show tQR M ≠ tQB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))]
      rw [e3, e2]; simp only [Function.update_apply, if_true]
      rw [e1]; simp only [Function.update_apply, if_neg (show tQR M ≠ tQB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))]
    obtain ⟨t', ht', c', e', s', h', cR', F'⟩ := ih c4 (by rw [e4]) h4Q
      (by rw [c4Q, if_neg (by omega), if_neg (by omega)]; exact h0)
      (by rw [c4Q, if_neg (by omega), if_neg (by omega)]; exact hC)
      (by
        intro r hr1 hr2
        rw [c4Q]
        by_cases hr : r = C - z
        · rw [if_pos hr, hr, show C - (C - z) = z by omega, z3]; rfl
        · rw [if_neg hr]
          by_cases hr' : C - z < r ∧ r ≤ C
          · rw [if_pos hr', z4 _ (by omega)]; rfl
          · rw [if_neg hr', hb r hr1 hr2, z5 _ (by omega)])
      (by omega)
      (fun i hi => by rw [h4R, c4R, if_neg (by omega)]; rw [show c.head (tQR M) + 1 + i = c.head (tQR M) + (i + 1) by omega]; exact hR _ (by omega))
    refine ⟨z + 1 + z + 1 + t', ?_, c', ?_, s', ?_, ?_, ?_⟩
    · nlinarith
    · rw [iter_add _ t', iter_add _ 1, iter_add _ z, iter_add z 1, Function.iterate_one]
      rw [hc1, hc2, hc3, hc4, e']
    · rw [h', h4R]; omega
    · intro r
      rw [cR', h4R, c4R]
      by_cases hr : r = c.head (tQR M)
      · subst hr; simp
      · rw [if_neg hr]; split_ifs <;> first | rfl | omega
    · exact Frame.mono (F4.trans F') (by intro l hl; simp at hl ⊢; tauto)

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem ph_x (c : (S M).Cfg) (q A n : ℕ) (hs : c.state = .x1) (hAq : A ≤ q) (hn : n < 2 ^ A)
    (hQh : c.head (tQR M) = q + 1) (hQ0 : c.cells (tQR M) 0 = st M)
    (hQ : ∀ r, 1 ≤ r → r ≤ q + 1 → c.cells (tQR M) r ≠ st M)
    (hXh : c.head (tX M) = 0) (hX0 : c.cells (tX M) 0 = st M) (hX : ∀ r, 1 ≤ r → c.cells (tX M) r = bl M)
    (hNh : c.head (tNB M) = A + 1) (hN0 : c.cells (tNB M) 0 = st M)
    (hN : ∀ r, 1 ≤ r → r ≤ A → c.cells (tNB M) r = bitS M (n.testBit (A - r)))
    (hNA : c.cells (tNB M) (A + 1) ≠ st M) :
    ∃ c', (S M).step^[4 * q + 9] c = c' ∧ c'.state = .u ∧ c'.head (tX M) = 0 ∧
      c'.cells (tX M) 0 = st M ∧
      (∀ r, 1 ≤ r → r ≤ q → c'.cells (tX M) r = mb M (n.testBit (q - r))) ∧
      c'.cells (tX M) (q + 1) = m M M.sep ∧ (∀ r, q + 2 ≤ r → c'.cells (tX M) r = bl M) ∧
      c'.head (tQR M) = 0 ∧ c'.cells (tQR M) = c.cells (tQR M) ∧
      Frame c c' [tQR M, tX M, tNB M] := by
  have dQX : tQR M ≠ tX M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dQI : tQR M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXI : tX M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXN : tX M ≠ tNB M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dNI : tNB M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXO : tX M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dIO : tI M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  -- x1: rewind QR while moving X right
  have m1 : mv3 (tQR M) (tX M) (tI M) .left .right .stay (tQR M) = .left := by simp [mv3, dQX, dQI]
  have m2 : mv3 (tQR M) (tX M) (tI M) .left .right .stay (tX M) = .right := by simp [mv3, dXI]
  have e1 := lock2 c (fun _ => .x1) (fun _ => by simp) hs (tQR M) (tX M) (tI M) dQX dQI dXI .left .right
    (fun a => a (tQR M)) (fun a => a (tX M)) (q + 1)
    (fun i hi => by
      simp only [raw]
      rw [if_neg (by simp only [rd3, m1, posn, hQh]; exact hQ _ (by omega) (by omega))]; rfl)
    (fun i hi => fine_rd _ _ _ (by simp only [rd3, m1, posn, hQh]; intro h; exact absurd h (hQ _ (by omega) (by omega))))
    (fun i hi => fine_rd _ _ _ (by simp))
    (by simp) (by simp) (fun _ => by omega) (by simp)
  obtain ⟨c1, hc1⟩ : ∃ x, (S M).step^[q + 1] c = x := ⟨_, rfl⟩
  rw [hc1] at e1
  have cX1 : c1.cells (tX M) = c.cells (tX M) := by
    rw [e1]; simp only [Function.update_apply, if_true]; funext p
    simp only [newCells, rd3, m2, posn, hXh]; split_ifs <;> first | rfl | (congr 1; omega)
  have cQ1 : c1.cells (tQR M) = c.cells (tQR M) := by
    rw [e1]; simp only [Function.update_apply, if_true, if_neg dQX]; funext p
    simp only [newCells, rd3, m1, posn, hQh]; split_ifs <;> first | rfl | (congr 1; omega)
  have hX1 : c1.head (tX M) = q + 1 := by rw [e1]; simp [posn, hXh]
  have hQ1 : c1.head (tQR M) = 0 := by rw [e1]; simp [posn, hQh, dQX]
  have e2 := step_keep c1 .x2 (by rw [e1]; simp)
    (by rw [e1]; simp only [raw]; rw [← e1, if_pos (by simp only [rd]; rw [cQ1, hQ1, hQ0])])
  obtain ⟨c2, hc2⟩ : ∃ x, (S M).step c1 = x := ⟨_, rfl⟩
  rw [hc2] at e2
  -- x2
  have e3 := step2 c2 .x3 (tX M) (tNB M) dXN (rd c2 (tX M), .left) (rd c2 (tNB M), .left) (by rw [e2]; simp)
    (by rw [e2]; rfl)
    (fine_rd _ _ _ (by rw [e2]; simp only [rd, hX1, cX1]; rw [hX _ (by omega)]; simp [bl, st]))
    (fine_rd _ _ _ (by rw [e2]; simp only [rd]; rw [(show c1.head (tNB M) = A + 1 by rw [e1]; simp [Function.update_apply, show tNB M ≠ tX M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), show tNB M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), hNh]), (show c1.cells (tNB M) = c.cells (tNB M) by rw [e1]; simp [Function.update_apply, show tNB M ≠ tX M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), show tNB M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])])]; intro h; exact absurd h hNA))
  obtain ⟨c3, hc3⟩ : ∃ x, (S M).step c2 = x := ⟨_, rfl⟩
  rw [hc3] at e3
  have hNc2 : c2.cells (tNB M) = c.cells (tNB M) := by
    rw [e2, e1]; simp [Function.update_apply, show tNB M ≠ tX M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), show tNB M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])]
  have hNh2 : c2.head (tNB M) = A + 1 := by
    rw [e2, e1]; simp [Function.update_apply, show tNB M ≠ tX M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), show tNB M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), hNh]
  have hX3 : c3.head (tX M) = q := by rw [e3]; simp [mvh, dXN, e2, hX1]
  have hN3 : c3.head (tNB M) = A := by rw [e3]; simp [mvh, hNh2]
  have cX3 : c3.cells (tX M) = c.cells (tX M) := by
    rw [e3]; simp only [Function.update_apply, dXN, if_false, if_true]; rw [e2]; simp [rd, cX1]
  have cN3 : c3.cells (tNB M) = c.cells (tNB M) := by
    rw [e3]; simp only [Function.update_apply, if_true, rd, Function.update_eq_self, hNc2]
  -- x3: copy NB backwards onto X
  have n1 : mv3 (tX M) (tNB M) (tI M) .left .left .stay (tX M) = .left := by simp [mv3, dXN, dXI]
  have n2 : mv3 (tX M) (tNB M) (tI M) .left .left .stay (tNB M) = .left := by simp [mv3, dNI]
  have rN : ∀ i < A, rd3 c3 (tX M) (tNB M) (tI M) .left .left .stay i (tNB M) = bitS M (n.testBit i) := by
    intro i hi; simp only [rd3, n2, posn, hN3, cN3]; rw [hN _ (by omega) (by omega)]; congr 2; omega
  have e4 := lock2 c3 (fun _ => .x3) (fun _ => by simp) (by rw [e3]) (tX M) (tNB M) (tI M) dXN dXI dNI
    .left .left (fun a => mb M (decide (a (tNB M) = z1 M))) (fun a => a (tNB M)) A
    (fun i hi => by simp only [raw]; rw [if_neg (by rw [rN i hi]; simp)]; rfl)
    (fun i hi => fine_w _ _ _ _ (by simp [tX, ι]) (by simp only [rd3, n1, posn, hX3, cX3]; rw [hX _ (by omega)]; simp [bl, st]) (by simp))
    (fun i hi => fine_rd _ _ _ (by rw [rN i hi]; simp))
    (by simp) (by simp) (fun _ => by omega) (fun _ => by omega)
  obtain ⟨c4, hc4⟩ : ∃ x, (S M).step^[A] c3 = x := ⟨_, rfl⟩
  rw [hc4] at e4
  have hX4 : c4.head (tX M) = q - A := by rw [e4]; simp [posn, hX3, dXN]
  have hN4 : c4.head (tNB M) = 0 := by rw [e4]; simp [posn, hN3]
  have cX4 : ∀ r, c4.cells (tX M) r = if r ≤ q ∧ q < r + A then mb M (n.testBit (q - r)) else c.cells (tX M) r := by
    intro r; rw [e4]; simp only [Function.update_apply, dXN, if_false, if_true, newCells, hX3, cX3]
    split_ifs with h
    · rw [rN _ (by omega), bitS_dec]
    · rfl
  have cN4 : c4.cells (tNB M) = c.cells (tNB M) := by
    rw [e4]; simp only [Function.update_apply, if_true]; funext p
    simp only [newCells, rd3, n2, posn, hN3, cN3]; split_ifs <;> first | rfl | (congr 1; omega)
  have e5 := step_keep c4 .x4 (by rw [e4]; simp)
    (by rw [e4]; simp only [raw]; rw [← e4, if_pos (by simp only [rd]; rw [cN4, hN4, hN0])])
  obtain ⟨c5, hc5⟩ : ∃ x, (S M).step c4 = x := ⟨_, rfl⟩
  rw [hc5] at e5
  -- x4: zero padding
  have p1 : mv3 (tX M) (tI M) (tO M) .left .stay .stay (tX M) = .left := by simp [mv3, dXI, dXO]
  have rX5 : ∀ i < q - A, rd3 c5 (tX M) (tI M) (tO M) .left .stay .stay i (tX M) = bl M := by
    intro i hi; simp only [rd3, p1, posn]; rw [e5]; simp only [hX4, cX4]
    rw [if_neg (by omega), hX _ (by omega)]
  have e6 := lock1 c5 (fun _ => .x4) (fun _ => by simp) (by rw [e5]) (tX M) (tI M) (tO M) dXI dXO dIO
    .left (fun _ => mb M false) (q - A)
    (fun i hi => by simp only [raw]; rw [if_neg (by rw [rX5 i hi]; simp [bl, st])])
    (fun i hi => fine_w _ _ _ _ (by simp [tX, ι]) (by rw [rX5 i hi]; simp [bl, st]) (by simp))
    (by simp) (fun _ => by rw [e5]; simp [hX4])
  obtain ⟨c6, hc6⟩ : ∃ x, (S M).step^[q - A] c5 = x := ⟨_, rfl⟩
  rw [hc6] at e6
  have hX6 : c6.head (tX M) = 0 := by rw [e6, e5]; simp [posn, hX4]
  have cX6 : ∀ r, c6.cells (tX M) r = if 1 ≤ r ∧ r ≤ q then mb M (n.testBit (q - r)) else c.cells (tX M) r := by
    intro r; rw [e6]; simp only [Function.update_apply, if_true, newCells]; rw [e5]; simp only [hX4, cX4]
    by_cases h1 : r ≤ q - A ∧ q - A < r + (q - A)
    · rw [if_pos h1, if_pos (by omega)]
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    · rw [if_neg h1]
      split_ifs <;> first | rfl | omega
  have e7 := step_keep c6 .x5 (by rw [e6]; simp)
    (by rw [e6]; simp only [raw]; rw [← e6, if_pos (by simp only [rd]; rw [cX6, hX6, if_neg (by omega), hX0])])
  obtain ⟨c7, hc7⟩ : ∃ x, (S M).step c6 = x := ⟨_, rfl⟩
  rw [hc7] at e7
  -- x5: walk right to the first blank
  have e8 := walk1 c7 .x5 (by simp) (by rw [e7]) (tX M) (tI M) (tO M) dXI dXO dIO .right (q + 1)
    (fun i hi => by
      have h' : rd3 c7 (tX M) (tI M) (tO M) .right .stay .stay i (tX M) = c7.cells (tX M) (posn (c7.head (tX M)) .right i) := by
        simp [rd3, mv3, dXI, dXO]
      simp only [raw]
      rw [if_neg (by rw [h', e7]; simp only [posn, hX6, cX6]; split_ifs <;> simp_all [sy_ne.1]), h'])
    (by simp) (by simp)
  obtain ⟨c8, hc8⟩ : ∃ x, (S M).step^[q + 1] c7 = x := ⟨_, rfl⟩
  rw [hc8] at e8
  have r8 : rd c8 (tX M) = bl M := by
    rw [e8]; simp only [rd, Function.update_apply, if_true, posn]; rw [e7]; simp only [hX6, cX6]
    rw [if_neg (by omega), hX _ (by omega)]
  have e9 := step1 c8 .x6 (tX M) (m M M.sep, .stay) (by rw [e8]; simp)
    (by rw [e8]; simp only [raw]; rw [← e8, if_pos r8]; rfl)
    (by rw [r8]; exact fine_w _ _ _ _ (by simp [tX, ι]) (by simp [bl, st]) (by simp))
  obtain ⟨c9, hc9⟩ : ∃ x, (S M).step c8 = x := ⟨_, rfl⟩
  rw [hc9] at e9
  have hX9 : c9.head (tX M) = q + 1 := by rw [e9, e8]; simp [mvh, posn, e7, hX6]
  have cX9 : ∀ r, c9.cells (tX M) r = if r = q + 1 then m M M.sep else c6.cells (tX M) r := by
    intro r; rw [e9]; simp only [Function.update_apply, if_true]; rw [e8]
    simp only [Function.update_apply, if_true, posn]; rw [e7]; simp only [hX6, zero_add]
  have hX9ne : ∀ r, 1 ≤ r → r ≤ q + 1 → c9.cells (tX M) r ≠ st M := by
    intro r h1 h2; rw [cX9, cX6]; split_ifs <;> first | omega | simp
  -- x6: rewind X
  have e10 := walk1 c9 .x6 (by simp) (by rw [e9]) (tX M) (tI M) (tO M) dXI dXO dIO .left (q + 1)
    (fun i hi => by
      have h' : rd3 c9 (tX M) (tI M) (tO M) .left .stay .stay i (tX M) = c9.cells (tX M) (posn (c9.head (tX M)) .left i) := by
        simp [rd3, mv3, dXI, dXO]
      simp only [raw]
      rw [if_neg (by rw [h']; simp only [posn, hX9]; exact hX9ne _ (by omega) (by omega)), h'])
    (fun i hi => by simp only [posn, hX9]; intro h; exact absurd h (hX9ne _ (by omega) (by omega))) (fun _ => by omega)
  obtain ⟨c10, hc10⟩ : ∃ x, (S M).step^[q + 1] c9 = x := ⟨_, rfl⟩
  rw [hc10] at e10
  have e11 := step_keep c10 .u (by rw [e10]; simp)
    (by rw [e10]; simp only [raw]; rw [← e10, if_pos (by simp only [rd]; rw [e10]; simp [posn, hX9, cX9, cX6, hX0])])
  have H := ichain hc1 (ichain (ione hc2) (ichain (ione hc3) (ichain hc4 (ichain (ione hc5) (ichain hc6
    (ichain (ione hc7) (ichain hc8 (ichain (ione hc9) (ichain hc10 (ione e11))))))))))
  have cX10 : c10.cells (tX M) = c9.cells (tX M) := by rw [e10]
  have hQ10 : c10.head (tQR M) = 0 := by
    rw [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]; simp [Function.update_apply, dQX, dQI,
      show tQR M ≠ tNB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), posn, hQh]
  have cQ10 : c10.cells (tQR M) = c.cells (tQR M) := by
    rw [e10, e9, e8, e7, e6, e5, e4, e3, e2]; simp only [Function.update_apply, dQX, dQI,
      show tQR M ≠ tNB M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), if_false]; exact cQ1
  have H' : (S M).step^[4 * q + 9] c = { c10 with state := .u } := by
    rw [show 4 * q + 9 = q + 1 + (1 + (1 + (A + (1 + (q - A + (1 + (q + 1 + (1 + (q + 1 + 1))))))))) by omega]
    exact H
  refine ⟨_, H', rfl, ?_, ?_, ?_, ?_, ?_, hQ10, cQ10, ?_⟩
  · simp only; rw [e10]; simp [posn, hX9]
  · simp only; rw [cX10, cX9, if_neg (by omega), cX6, if_neg (by omega), hX0]
  · intro r h1 h2; simp only; rw [cX10, cX9, if_neg (by omega), cX6, if_pos ⟨h1, h2⟩]
  · simp only; rw [cX10, cX9, if_pos rfl]
  · intro r hr; simp only; rw [cX10, cX9, if_neg (by omega), cX6, if_neg (by omega), hX _ (by omega)]
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    simp only
    rw [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, h1, h2, h3]

end FOS

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Classical
noncomputable section

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem Mdist (M : MultitapeTM) :
    M.blank ≠ M.startSym ∧ M.blank ≠ M.zero ∧ M.blank ≠ M.one ∧ M.blank ≠ M.sep ∧
    M.startSym ≠ M.zero ∧ M.startSym ≠ M.one ∧ M.startSym ≠ M.sep ∧
    M.zero ≠ M.one ∧ M.zero ≠ M.sep ∧ M.one ≠ M.sep := by
  have h := M.syms_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil] at h
  obtain ⟨⟨h1, h2, h3, h4, -⟩, ⟨h5, h6, h7, -⟩, ⟨h8, h9, -⟩, ⟨h10, -⟩, -, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem dd_ne_start (a : Sy M) (ha : a ≠ st M) : dd M a ≠ M.startSym := by
  have := Mdist M
  rcases a with k | s
  · have : k ≠ 0 := by intro h; apply ha; subst h; rfl
    match k, this with
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [dd]; exact (Mdist M).1
  · simp only [dd]; split_ifs with h
    · exact (Mdist M).1
    · exact h

theorem dd_ee (w : M.Sym) : dd M (ee M w) = w := by
  unfold ee; split_ifs with h
  · subst h; rfl
  · simp [dd, m, h]

theorem ee_ne_st (w : M.Sym) (h : w ≠ M.startSym) : ee M w ≠ st M := by
  simp [ee, h]

theorem ee_ne_bl (w : M.Sym) : ee M w ≠ bl M := by
  unfold ee; split_ifs <;> simp [st, bl, m]

theorem dd_st : dd M (st M) = M.startSym := rfl
theorem dd_bl : dd M (bl M) = M.blank := rfl
theorem dd_mb (b : Bool) : dd M (mb M b) = M.bitSym b := by
  have := Mdist M
  cases b <;> simp [dd, mb, m, MultitapeTM.bitSym, Ne.symm this.2.2.2.2.1, Ne.symm this.2.2.2.2.2.1]
theorem dd_msep : dd M (m M M.sep) = M.sep := by
  simp [dd, m, Ne.symm (Mdist M).2.2.2.2.2.2.1]

theorem dd_eq_bit (a : Sy M) (ha : a ≠ st M) (b : Bool) (h : dd M a = M.bitSym b) : a = mb M b := by
  have D := Mdist M
  rcases a with k | s
  · exfalso
    have : k ≠ 0 := by intro h'; apply ha; subst h'; rfl
    have hb : dd M (.inl k) = M.blank := by
      match k, this with
      | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    rw [hb] at h; cases b <;> simp [MultitapeTM.bitSym] at h <;> simp_all
  · simp only [dd] at h; split_ifs at h with h'
    · cases b <;> simp [MultitapeTM.bitSym] at h <;> simp_all
    · simp [mb, m, h]

theorem dd_eq_sep (a : Sy M) (ha : a ≠ st M) (h : dd M a = M.sep) : a = m M M.sep := by
  have D := Mdist M
  rcases a with k | s
  · exfalso
    have : k ≠ 0 := by intro h'; apply ha; subst h'; rfl
    have hb : dd M (.inl k) = M.blank := by
      match k, this with
      | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    rw [hb] at h; exact D.2.2.2.1 h
  · simp only [dd] at h; split_ifs at h with h'
    · exact absurd h D.2.2.2.1
    · simp [m, h]

theorem dd_blank_not_bit (a : Sy M) (h : dd M a = M.blank) (b : Bool) : a ≠ mb M b := by
  intro h'; subst h'; rw [dd_mb] at h
  have D := Mdist M
  cases b <;> simp [MultitapeTM.bitSym] at h <;> simp_all

/-- the simulation relation between our tapes `ι i` and `M`'s tapes -/
def SimRel (c : (S M).Cfg) (cm : M.Cfg) : Prop :=
  (∀ i p, dd M (c.cells (ι M i) p) = cm.cells i p) ∧ (∀ i p, 1 ≤ p → c.cells (ι M i) p ≠ st M) ∧
    (∀ i, c.head (ι M i) = cm.head i)

def Pre (f : ℕ → Sy M) (R : ℕ) : Prop := (∀ p, 1 ≤ p → p ≤ R → f p ≠ bl M) ∧ (∀ p, R < p → f p = bl M)

theorem ι_val (i : Fin M.k) : (ι M i).val = 8 + i.val := rfl

theorem ι_inj {i i' : Fin M.k} (h : ι M i = ι M i') : i = i' := by
  ext; have := congrArg Fin.val h; simp [ι] at this; exact this

def ιinv (l : Fin (KK M)) (h : 8 ≤ l.val) : Fin M.k := ⟨l.val - 8, by have := l.isLt; unfold KK at this; omega⟩

theorem ι_ιinv (l : Fin (KK M)) (h : 8 ≤ l.val) : ι M (ιinv l h) = l := by
  ext; simp [ι, ιinv]; omega

theorem sim_step (c : (S M).Cfg) (cm : M.Cfg) (s : Bool) (hs : c.state = .sim s cm.state)
    (hq : cm.state ≠ M.qHalt) (hR : SimRel c cm) :
    (S M).step c = ⟨.sim s (M.step cm).state,
      fun l => if h : 8 ≤ l.val then Function.update (c.cells l) (c.head l)
          (ee M ((M.δ cm.state (fun i => cm.cells i (cm.head i))).2 (ιinv l h)).1) else c.cells l,
      fun l => if h : 8 ≤ l.val then mvh (c.head l)
          ((M.δ cm.state (fun i => cm.cells i (cm.head i))).2 (ιinv l h)).2 else c.head l⟩ := by
  obtain ⟨h1, h2, h3⟩ := hR
  have hrd : (fun i => dd M (rd c (ι M i))) = fun i => cm.cells i (cm.head i) := by
    funext i; simp only [rd, h3, h1]
  set r := M.δ cm.state (fun i => cm.cells i (cm.head i)) with hr
  have hraw : raw M c.state (rd c) = (.sim s r.1, simAct M r (rd c)) := by
    rw [hs]; simp only [raw]; rw [if_neg hq, hrd]
  rw [step_raw c _ _ (by rw [hs]; simp) hraw ?_]
  · congr 1
    · funext l
      simp only [simAct]
      split_ifs with h
      · rfl
      · simp [rd]
    · funext l
      simp only [simAct]
      split_ifs with h
      · rfl
      · rfl
  · intro l
    simp only [simAct]
    split_ifs with h
    · set i := ιinv l h
      have hl : l = ι M i := (ι_ιinv l h).symm
      have hread : dd M (rd c l) = cm.cells i (cm.head i) := by rw [hl]; simp only [rd, h3, h1]
      have ihi : (⟨l.val - 8, by have := l.isLt; unfold KK at this; omega⟩ : Fin M.k) = i := rfl
      rw [ihi]
      constructor
      · intro hst
        have hs' : cm.cells i (cm.head i) = M.startSym := by rw [← hread, hst]; rfl
        obtain ⟨a1, a2⟩ := M.start_preserved cm.state (fun i => cm.cells i (cm.head i)) i hs'
        refine ⟨?_, a2⟩
        show ee M (r.2 i).1 = st M
        rw [hr, a1]; simp [ee]
      · intro hst
        refine ⟨fun h0 => absurd h0 (by omega), ?_⟩
        have hs' : cm.cells i (cm.head i) ≠ M.startSym := by rw [← hread]; exact dd_ne_start _ hst
        exact ee_ne_st _ (M.start_only_at_start cm.state _ i hs')
    · exact fine_keep _ _

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem ιinv_ι (i : Fin M.k) (h : 8 ≤ (ι M i).val) : ιinv (ι M i) h = i := by
  ext; simp [ιinv, ι]

theorem Mstep_cells (cm : M.Cfg) (i : Fin M.k) : (M.step cm).cells i =
    Function.update (cm.cells i) (cm.head i) ((M.δ cm.state (fun i => cm.cells i (cm.head i))).2 i).1 := rfl

theorem Mstep_head (cm : M.Cfg) (i : Fin M.k) : (M.step cm).head i =
    mvh (cm.head i) ((M.δ cm.state (fun i => cm.cells i (cm.head i))).2 i).2 := by
  simp only [MultitapeTM.step]
  cases ((M.δ cm.state (fun i => cm.cells i (cm.head i))).2 i).2 <;> rfl

theorem Mstep_state (cm : M.Cfg) : (M.step cm).state = (M.δ cm.state (fun i => cm.cells i (cm.head i))).1 := rfl

theorem sim_step' (c : (S M).Cfg) (cm : M.Cfg) (s : Bool) (hs : c.state = .sim s cm.state)
    (hq : cm.state ≠ M.qHalt) (hR : SimRel c cm) :
    SimRel ((S M).step c) (M.step cm) ∧ ((S M).step c).state = .sim s (M.step cm).state ∧
    (∀ l : Fin (KK M), l.val < 8 → ((S M).step c).cells l = c.cells l ∧ ((S M).step c).head l = c.head l) ∧
    (∀ (j : Fin M.k) (R : ℕ), Pre (c.cells (ι M j)) R → c.head (ι M j) ≤ R + 1 →
      ∃ R', R' ≤ R + 1 ∧ Pre (((S M).step c).cells (ι M j)) R' ∧ ((S M).step c).head (ι M j) ≤ R' + 1) := by
  have e := sim_step c cm s hs hq hR
  obtain ⟨h1, h2, h3⟩ := hR
  set r := M.δ cm.state (fun i => cm.cells i (cm.head i)) with hr
  have hc : ∀ i, ((S M).step c).cells (ι M i) = Function.update (c.cells (ι M i)) (c.head (ι M i)) (ee M (r.2 i).1) := by
    intro i; rw [e]; simp only [dif_pos (show 8 ≤ (ι M i).val by simp [ι]), ιinv_ι]
  have hh : ∀ i, ((S M).step c).head (ι M i) = mvh (c.head (ι M i)) (r.2 i).2 := by
    intro i; rw [e]; simp only [dif_pos (show 8 ≤ (ι M i).val by simp [ι]), ιinv_ι]
  -- written symbols are never `st` off cell 0
  have hw : ∀ i, 1 ≤ c.head (ι M i) → ee M (r.2 i).1 ≠ st M := by
    intro i hi
    apply ee_ne_st
    apply M.start_only_at_start
    rw [← h1, ← h3]
    exact dd_ne_start _ (h2 i _ (by rw [h3] at hi ⊢; exact hi))
  refine ⟨⟨?_, ?_, ?_⟩, by rw [e], ?_, ?_⟩
  · intro i p
    rw [hc, Mstep_cells, ← h3]
    simp only [Function.update_apply]
    split_ifs
    · exact dd_ee _
    · exact h1 i p
  · intro i p hp
    rw [hc]; simp only [Function.update_apply]
    split_ifs with hpe
    · subst hpe; exact hw i hp
    · exact h2 i p hp
  · intro i; rw [hh, Mstep_head, h3]
  · intro l hl; rw [e]; simp [show ¬ 8 ≤ l.val by omega]
  · intro j R ⟨P1, P2⟩ hhd
    have hw' := hw j
    refine ⟨max R (c.head (ι M j)), by omega, ⟨?_, ?_⟩, ?_⟩
    · intro p hp1 hp2
      rw [hc]; simp only [Function.update_apply]
      split_ifs with hpe
      · exact ee_ne_bl _
      · exact P1 p hp1 (by omega)
    · intro p hp
      rw [hc]; simp only [Function.update_apply]
      rw [if_neg (by omega)]; exact P2 p (by omega)
    · rw [hh]; cases (r.2 j).2 <;> simp [mvh] <;> omega

/-- running the simulation for `t` steps while `M` does not halt -/
theorem sim_run (s : Bool) (t : ℕ) : ∀ (c : (S M).Cfg) (cm : M.Cfg), c.state = .sim s cm.state →
    SimRel c cm → (∀ t' < t, (M.step^[t'] cm).state ≠ M.qHalt) →
    (∀ j : Fin M.k, 1 ≤ j.val → ∃ R, Pre (c.cells (ι M j)) R ∧ c.head (ι M j) ≤ R + 1 ∧ R = 0) →
    SimRel ((S M).step^[t] c) (M.step^[t] cm) ∧ ((S M).step^[t] c).state = .sim s (M.step^[t] cm).state ∧
    (∀ l : Fin (KK M), l.val < 8 → ((S M).step^[t] c).cells l = c.cells l ∧ ((S M).step^[t] c).head l = c.head l) ∧
    (∀ j : Fin M.k, 1 ≤ j.val → ∃ R, R ≤ t ∧ Pre (((S M).step^[t] c).cells (ι M j)) R ∧
      ((S M).step^[t] c).head (ι M j) ≤ R + 1) := by
  induction t with
  | zero =>
    intro c cm hs hR _ hP
    refine ⟨hR, hs, fun l _ => ⟨rfl, rfl⟩, fun j hj => ?_⟩
    obtain ⟨R, a, b, rfl⟩ := hP j hj
    exact ⟨0, le_rfl, a, b⟩
  | succ t ih =>
    intro c cm hs hR hH hP
    obtain ⟨A1', A2, A3, A4⟩ := ih c cm hs hR (fun t' ht' => hH t' (by omega)) hP
    have hq := hH t (by omega)
    obtain ⟨B1, B2, B3, B4⟩ := sim_step' _ _ s A2 hq A1'
    simp only [Function.iterate_succ_apply']
    refine ⟨B1, B2, fun l hl => ⟨(B3 l hl).1.trans (A3 l hl).1, (B3 l hl).2.trans (A3 l hl).2⟩, ?_⟩
    intro j hj
    obtain ⟨R, hRt, hPre, hhd⟩ := A4 j hj
    obtain ⟨R', hR', hPre', hhd'⟩ := B4 j R hPre hhd
    exact ⟨R', by omega, hPre', hhd'⟩

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem newCells_read (f : ℕ → Sy M) (h : ℕ) (mv : Move) (N : ℕ) :
    newCells f h mv (fun i => f (posn h mv i)) N = f := by
  funext p
  cases mv <;> simp only [newCells, posn] <;> split_ifs <;> first | rfl | (congr 1; omega)

theorem mb_dec (b : Bool) : decide (mb M b = mb M true) = b := by
  have D := Mdist M
  cases b <;> simp [mb, MultitapeTM.bitSym, D.2.2.2.2.2.2.2.1]

theorem ph_prep (c : (S M).Cfg) (s : Bool) (q n mg : ℕ) (hs : c.state = .nx s) (p : ℕ) (hp : c.head (tI M) = p)
    (hIn : ∀ r, 1 ≤ r → r ≤ q → c.cells (tI M) (p + r - 1) = bitS M (mg.testBit (q - r)))
    (hXh : c.head (tX M) = 0) (hX0 : c.cells (tX M) 0 = st M)
    (hXne : ∀ r, 1 ≤ r → c.cells (tX M) r ≠ st M)
    (hXb : ∀ r, 1 ≤ r → r ≤ q → c.cells (tX M) r = mb M (n.testBit (q - r)))
    (hXs : c.cells (tX M) (q + 1) = m M M.sep)
    (hQh : c.head (tQR M) = 1) (hQ0 : c.cells (tQR M) 0 = st M)
    (hQ : ∀ r, 1 ≤ r → r ≤ q → c.cells (tQR M) r = mk M) (hQq : c.cells (tQR M) (q + 1) = bl M) :
    ∃ c', (S M).step^[5 * q + 8] c = c' ∧ c'.state = .sim s M.qStart ∧
      c'.head (tI M) = p + q ∧ c'.head (tX M) = 0 ∧ c'.head (tQR M) = 0 ∧
      (∀ r, c'.cells (tX M) r = if q + 2 ≤ r ∧ r ≤ 2 * q + 1 then mb M (mg.testBit (2 * q + 1 - r))
        else c.cells (tX M) r) ∧ c'.cells (tQR M) = c.cells (tQR M) ∧
      Frame c c' [tI M, tX M, tQR M] := by
  have dXI : tX M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXO : tX M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dIO : tI M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dIX : tI M ≠ tX M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dIQ : tI M ≠ tQR M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXQ : tX M ≠ tQR M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dQI : tQR M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dQO : tQR M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have hsep : ∀ r, r ≤ q → c.cells (tX M) r ≠ m M M.sep := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; rw [hX0]; simp
    · rw [hXb r h hr]; simp only [mb, ne_eq, m_inj]
      have D := Mdist M
      cases n.testBit (q - r) <;> simp [MultitapeTM.bitSym, D.2.2.2.2.2.2.2.2.1, D.2.2.2.2.2.2.2.2.2]
  -- nx: walk to the separator
  have e1 := walk1 c (.nx s) (by simp) hs (tX M) (tI M) (tO M) dXI dXO dIO .right (q + 1)
    (fun i hi => by
      have h' : rd3 c (tX M) (tI M) (tO M) .right .stay .stay i (tX M) = c.cells (tX M) (posn (c.head (tX M)) .right i) := by
        simp [rd3, mv3, dXI, dXO]
      simp only [raw]; rw [if_neg (by rw [h']; simp only [posn, hXh]; exact hsep _ (by omega)), h'])
    (by simp) (by simp)
  obtain ⟨c1, hc1⟩ : ∃ x, (S M).step^[q + 1] c = x := ⟨_, rfl⟩
  rw [hc1] at e1
  have r1 : rd c1 (tX M) = m M M.sep := by rw [e1]; simp [rd, posn, hXh, hXs]
  have e2 := step1 c1 (.cp s) (tX M) (m M M.sep, .right) (by rw [e1]; simp)
    (by rw [e1]; simp only [raw]; rw [← e1, if_pos r1, r1]; rfl)
    (by rw [r1]; exact fine_rd _ _ _ (by simp))
  obtain ⟨c2, hc2⟩ : ∃ x, (S M).step c1 = x := ⟨_, rfl⟩
  rw [hc2] at e2
  have hX2 : c2.head (tX M) = q + 2 := by rw [e2, e1]; simp [mvh, posn, hXh]
  have cX2 : c2.cells (tX M) = c.cells (tX M) := by
    rw [e2]; simp only [Function.update_apply, if_true]; rw [← r1]; simp only [rd, Function.update_eq_self]
    rw [e1]
  have hI2 : c2.head (tI M) = p := by
    rw [e2, e1]; simp [Function.update_apply, dIX, hp]
  have hQ2 : c2.head (tQR M) = 1 := by rw [e2, e1]; simp [Function.update_apply, dQI, Ne.symm dXQ, hQh]
  have cQ2 : c2.cells (tQR M) = c.cells (tQR M) := by
    rw [e2, e1]; simp [Function.update_apply, Ne.symm dXQ]
  have cI2 : c2.cells (tI M) = c.cells (tI M) := by
    rw [e2, e1]; simp [Function.update_apply, dIX]
  -- cp: copy the magnitude bits
  have q1 : mv3 (tI M) (tX M) (tQR M) .right .right .right (tI M) = .right := by simp [mv3, dIX, dIQ]
  have q2 : mv3 (tI M) (tX M) (tQR M) .right .right .right (tX M) = .right := by simp [mv3, dXQ]
  have q3 : mv3 (tI M) (tX M) (tQR M) .right .right .right (tQR M) = .right := by simp [mv3]
  have rQ : ∀ i < q, rd3 c2 (tI M) (tX M) (tQR M) .right .right .right i (tQR M) = mk M := by
    intro i hi; simp only [rd3, q3, posn, hQ2, cQ2]; rw [hQ _ (by omega) (by omega)]
  have rI : ∀ i < q, rd3 c2 (tI M) (tX M) (tQR M) .right .right .right i (tI M) = bitS M (mg.testBit (q - 1 - i)) := by
    intro i hi; simp only [rd3, q1, posn, hI2, cI2]; rw [show p + i = p + (i + 1) - 1 by omega, hIn _ (by omega) (by omega)]
    congr 2; omega
  have e3 := lock3 c2 (fun _ => .cp s) (fun _ => by simp) (by rw [e2]) (tI M) (tX M) (tQR M) dIX dIQ dXQ
    .right .right .right (fun a => a (tI M)) (fun a => mb M (decide (a (tI M) = z1 M))) (fun a => a (tQR M)) q
    (fun i hi => by simp only [raw]; rw [if_pos (rQ i hi)]; rfl)
    (fun i hi => fine_rd _ _ _ (by simp))
    (fun i hi => fine_w _ _ _ _ (by simp [tX, ι]) (by simp only [rd3, q2, posn, hX2, cX2]; exact hXne _ (by omega)) (by simp))
    (fun i hi => fine_rd _ _ _ (by simp))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨c3, hc3⟩ : ∃ x, (S M).step^[q] c2 = x := ⟨_, rfl⟩
  rw [hc3] at e3
  have hX3 : c3.head (tX M) = 2 * q + 2 := by rw [e3]; simp [Function.update_apply, dXQ, posn, hX2]; omega
  have hQ3 : c3.head (tQR M) = q + 1 := by rw [e3]; simp [posn, hQ2]; omega
  have hI3 : c3.head (tI M) = p + q := by rw [e3]; simp [Function.update_apply, dIX, dIQ, posn, hI2]
  have cQ3 : c3.cells (tQR M) = c.cells (tQR M) := by
    rw [e3]; simp only [Function.update_apply, if_true]; funext r
    simp only [newCells, rd3, q3, posn, hQ2, cQ2]; split_ifs <;> first | rfl | (congr 1; omega)
  have cX3 : ∀ r, c3.cells (tX M) r = if q + 2 ≤ r ∧ r ≤ 2 * q + 1 then mb M (mg.testBit (2 * q + 1 - r))
      else c.cells (tX M) r := by
    intro r; rw [e3]; simp only [Function.update_apply, if_true, dXQ, if_false, newCells, hX2, cX2]
    by_cases h : q + 2 ≤ r ∧ r < q + 2 + q
    · rw [if_pos h, if_pos (by omega), rI _ (by omega), bitS_dec]; congr 2; omega
    · rw [if_neg h, if_neg (by omega)]
  have e4 := step_keep c3 (.rwX s) (by rw [e3]; simp)
    (by rw [e3]; simp only [raw]; rw [← e3, if_neg (by simp only [rd]; rw [cQ3, hQ3, hQq]; simp [bl, mk])])
  obtain ⟨c4, hc4⟩ : ∃ x, (S M).step c3 = x := ⟨_, rfl⟩
  rw [hc4] at e4
  have hXne4 : ∀ r, 1 ≤ r → c4.cells (tX M) r ≠ st M := by
    intro r hr; rw [e4]; simp only; rw [cX3]; split_ifs
    · simp
    · exact hXne r hr
  have hX4 : c4.head (tX M) = 2 * q + 2 := by rw [e4]; exact hX3
  -- rwX
  have e5 := walk1 c4 (.rwX s) (by simp) (by rw [e4]) (tX M) (tI M) (tO M) dXI dXO dIO .left (2 * q + 2)
    (fun i hi => by
      have h' : rd3 c4 (tX M) (tI M) (tO M) .left .stay .stay i (tX M) = c4.cells (tX M) (posn (c4.head (tX M)) .left i) := by
        simp [rd3, mv3, dXI, dXO]
      simp only [raw]; rw [if_neg (by rw [h']; simp only [posn, hX4]; exact hXne4 _ (by omega)), h'])
    (fun i hi => by simp only [posn, hX4]; intro h; exact absurd h (hXne4 _ (by omega)))
    (fun _ => by rw [hX4])
  obtain ⟨c5, hc5⟩ : ∃ x, (S M).step^[2 * q + 2] c4 = x := ⟨_, rfl⟩
  rw [hc5] at e5
  have e6 := step_keep c5 (.rwQ s) (by rw [e5]; simp)
    (by rw [e5]; simp only [raw]; rw [← e5, if_pos (by simp only [rd]; rw [e5]; simp [posn, e4, hX3, cX3, hX0])])
  obtain ⟨c6, hc6⟩ : ∃ x, (S M).step c5 = x := ⟨_, rfl⟩
  rw [hc6] at e6
  -- rwQ
  have hQne : ∀ r, 1 ≤ r → r ≤ q + 1 → c.cells (tQR M) r ≠ st M := by
    intro r h1 h2
    by_cases h : r = q + 1
    · subst h; rw [hQq]; simp [bl, st]
    · rw [hQ r h1 (by omega)]; simp [mk, st]
  have hQ6 : c6.head (tQR M) = q + 1 := by rw [e6, e5, e4]; simp [Function.update_apply, dQI, Ne.symm dXQ, hQ3]
  have cQ6 : c6.cells (tQR M) = c.cells (tQR M) := by rw [e6, e5, e4]; exact cQ3
  have e7 := walk1 c6 (.rwQ s) (by simp) (by rw [e6]) (tQR M) (tI M) (tO M) dQI dQO dIO .left (q + 1)
    (fun i hi => by
      have h' : rd3 c6 (tQR M) (tI M) (tO M) .left .stay .stay i (tQR M) = c6.cells (tQR M) (posn (c6.head (tQR M)) .left i) := by
        simp [rd3, mv3, dQI, dQO]
      simp only [raw]; rw [if_neg (by rw [h']; simp only [posn, hQ6, cQ6]; exact hQne _ (by omega) (by omega)), h'])
    (fun i hi => by simp only [posn, hQ6, cQ6]; intro h; exact absurd h (hQne _ (by omega) (by omega)))
    (fun _ => by rw [hQ6])
  obtain ⟨c7, hc7⟩ : ∃ x, (S M).step^[q + 1] c6 = x := ⟨_, rfl⟩
  rw [hc7] at e7
  have e8 := step_keep c7 (.sim s M.qStart) (by rw [e7]; simp)
    (by rw [e7]; simp only [raw]; rw [← e7, if_pos (by simp only [rd]; rw [e7]; simp [posn, hQ6, cQ6, hQ0])])
  have H := ichain hc1 (ichain (ione hc2) (ichain hc3 (ichain (ione hc4) (ichain hc5 (ichain (ione hc6)
    (ichain hc7 (ione e8)))))))
  have H' : (S M).step^[5 * q + 8] c = { c7 with state := .sim s M.qStart } := by
    rw [show 5 * q + 8 = q + 1 + (1 + (q + (1 + (2 * q + 2 + (1 + (q + 1 + 1)))))) by omega]; exact H
  refine ⟨_, H', rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only; rw [e7, e6, e5, e4]; simp [Function.update_apply, dIQ, dIX, hI3]
  · simp only; rw [e7, e6, e5, e4]; simp [Function.update_apply, dXQ, posn, hX3]
  · simp only; rw [e7]; simp [posn, hQ6]
  · intro r; simp only; rw [e7, e6, e5, e4]; exact cX3 r
  · simp only; rw [e7]; exact cQ6
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    simp only
    rw [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, h1, h2, h3]

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem ph_bd (c : (S M).Cfg) (s : Bool) (q n : ℕ) (hs : c.state = .bd1 s) (p : ℕ) (hp : c.head (tI M) = p)
    (hXh : c.head (tX M) = 0) (hX0 : c.cells (tX M) 0 = st M)
    (hXb : ∀ r, 1 ≤ r → r ≤ q → c.cells (tX M) r = mb M (n.testBit (q - r)))
    (hXs : c.cells (tX M) (q + 1) = m M M.sep)
    (hPh : c.head (tP M) = 0) (hP0 : c.cells (tP M) 0 = st M) (hP : ∀ r, 1 ≤ r → c.cells (tP M) r = bl M)
    (hQh : c.head (tQR M) = 1) (hQ0 : c.cells (tQR M) 0 = st M)
    (hQ : ∀ r, 1 ≤ r → r ≤ q → c.cells (tQR M) r = mk M) (hQq : c.cells (tQR M) (q + 1) = bl M) :
    ∃ c', (S M).step^[3 * q + 5] c = c' ∧ c'.state = .ex0 s ∧
      c'.head (tI M) = p + q ∧ c'.head (tX M) = q + 1 ∧ c'.head (tQR M) = 0 ∧ c'.head (tP M) = 2 * q + 1 ∧
      (∀ r, c'.cells (tP M) r = if 1 ≤ r ∧ r ≤ 2 * q then mb M ((n * 2 ^ q).testBit (2 * q - r))
        else c.cells (tP M) r) ∧ c'.cells (tQR M) = c.cells (tQR M) ∧ c'.cells (tX M) = c.cells (tX M) ∧
      Frame c c' [tI M, tX M, tQR M, tP M] := by
  have dXP : tX M ≠ tP M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXI : tX M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dPI : tP M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dIP : tI M ≠ tP M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dIQ : tI M ≠ tQR M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dPQ : tP M ≠ tQR M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dQI : tQR M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dQO : tQR M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dIO : tI M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have hsep : ∀ r, r ≤ q → c.cells (tX M) r ≠ m M M.sep := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; rw [hX0]; simp
    · rw [hXb r h hr]; simp only [mb, ne_eq, m_inj]
      have D := Mdist M
      cases n.testBit (q - r) <;> simp [MultitapeTM.bitSym, D.2.2.2.2.2.2.2.2.1, D.2.2.2.2.2.2.2.2.2]
  -- bd1: copy bin q n onto P
  have k1 : mv3 (tX M) (tP M) (tI M) .right .right .stay (tX M) = .right := by simp [mv3, dXP, dXI]
  have k2 : mv3 (tX M) (tP M) (tI M) .right .right .stay (tP M) = .right := by simp [mv3, dPI]
  have e1 := lock2 c (fun _ => .bd1 s) (fun _ => by simp) hs (tX M) (tP M) (tI M) dXP dXI dPI .right .right
    (fun a => a (tX M)) (fun a => a (tX M)) (q + 1)
    (fun i hi => by simp only [raw]; rw [if_neg (by simp only [rd3, k1, posn, hXh]; exact hsep _ (by omega))]; rfl)
    (fun i hi => fine_rd _ _ _ (by simp))
    (fun i hi => by
      simp only [rd3, k1, k2, posn, hXh, hPh]
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; rw [hX0, hP0]; exact fine_st _ _ (by simp)
      · rw [hP _ (by omega), hXb _ (by omega) (by omega)]
        exact fine_w _ _ _ _ (by simp [tP, ι]) (by simp [bl, st]) (by simp))
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨c1, hc1⟩ : ∃ x, (S M).step^[q + 1] c = x := ⟨_, rfl⟩
  rw [hc1] at e1
  have cP1 : ∀ r, c1.cells (tP M) r = if r ≤ q then c.cells (tX M) r else c.cells (tP M) r := by
    intro r; rw [e1]; simp only [Function.update_apply, if_true, newCells, rd3, k1, posn, hPh, hXh]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have cX1 : c1.cells (tX M) = c.cells (tX M) := by
    rw [e1]; simp only [Function.update_apply, if_true, dXP, if_false]; funext r
    simp only [newCells, rd3, k1, posn, hXh]; split_ifs <;> first | rfl | (congr 1; omega)
  have hX1 : c1.head (tX M) = q + 1 := by rw [e1]; simp [Function.update_apply, dXP, posn, hXh]
  have hP1 : c1.head (tP M) = q + 1 := by rw [e1]; simp [posn, hPh]
  have e2 := step_keep c1 (.bd2 s) (by rw [e1]; simp)
    (by rw [e1]; simp only [raw]; rw [← e1, if_pos (by simp only [rd]; rw [cX1, hX1, hXs])])
  obtain ⟨c2, hc2⟩ : ∃ x, (S M).step c1 = x := ⟨_, rfl⟩
  rw [hc2] at e2
  have hQ2 : c2.head (tQR M) = 1 := by rw [e2, e1]; simp [Function.update_apply, dQI, show tQR M ≠ tX M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), Ne.symm dPQ, hQh]
  have cQ2 : c2.cells (tQR M) = c.cells (tQR M) := by rw [e2, e1]; simp [Function.update_apply, Ne.symm dPQ, show tQR M ≠ tX M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])]
  have hI2 : c2.head (tI M) = p := by rw [e2, e1]; simp [Function.update_apply, dIP, show tI M ≠ tX M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), hp]
  -- bd2: q zeros onto P, skipping the input zeros
  have k3 : mv3 (tI M) (tP M) (tQR M) .right .right .right (tP M) = .right := by simp [mv3, dPQ]
  have k4 : mv3 (tI M) (tP M) (tQR M) .right .right .right (tQR M) = .right := by simp [mv3]
  have rQ : ∀ i < q, rd3 c2 (tI M) (tP M) (tQR M) .right .right .right i (tQR M) = mk M := by
    intro i hi; simp only [rd3, k4, posn, hQ2, cQ2]; rw [hQ _ (by omega) (by omega)]
  have e3 := lock3 c2 (fun _ => .bd2 s) (fun _ => by simp) (by rw [e2]) (tI M) (tP M) (tQR M) dIP dIQ dPQ
    .right .right .right (fun a => a (tI M)) (fun _ => mb M false) (fun a => a (tQR M)) q
    (fun i hi => by simp only [raw]; rw [if_pos (rQ i hi)]; rfl)
    (fun i hi => fine_rd _ _ _ (by simp))
    (fun i hi => fine_w _ _ _ _ (by simp [tP, ι]) (by
        simp only [rd3, k3, posn]; rw [e2]; simp only [hP1, cP1]; rw [if_neg (by omega), hP _ (by omega)]; simp [bl, st])
      (by simp))
    (fun i hi => fine_rd _ _ _ (by simp))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨c3, hc3⟩ : ∃ x, (S M).step^[q] c2 = x := ⟨_, rfl⟩
  rw [hc3] at e3
  have hQ3 : c3.head (tQR M) = q + 1 := by rw [e3]; simp [posn, hQ2]; omega
  have cQ3 : c3.cells (tQR M) = c.cells (tQR M) := by
    rw [e3]; simp only [Function.update_apply, if_true]; funext r
    simp only [newCells, rd3, k4, posn, hQ2, cQ2]; split_ifs <;> first | rfl | (congr 1; omega)
  have e4 := step_keep c3 (.bd3 s) (by rw [e3]; simp)
    (by rw [e3]; simp only [raw]; rw [← e3, if_neg (by simp only [rd]; rw [cQ3, hQ3, hQq]; simp [bl, mk])])
  obtain ⟨c4, hc4⟩ : ∃ x, (S M).step c3 = x := ⟨_, rfl⟩
  rw [hc4] at e4
  have hQne : ∀ r, 1 ≤ r → r ≤ q + 1 → c.cells (tQR M) r ≠ st M := by
    intro r h1 h2
    by_cases h : r = q + 1
    · subst h; rw [hQq]; simp [bl, st]
    · rw [hQ r h1 (by omega)]; simp [mk, st]
  have hQ4 : c4.head (tQR M) = q + 1 := by rw [e4]; exact hQ3
  have cQ4 : c4.cells (tQR M) = c.cells (tQR M) := by rw [e4]; exact cQ3
  have e5 := walk1 c4 (.bd3 s) (by simp) (by rw [e4]) (tQR M) (tI M) (tO M) dQI dQO dIO .left (q + 1)
    (fun i hi => by
      have h' : rd3 c4 (tQR M) (tI M) (tO M) .left .stay .stay i (tQR M) = c4.cells (tQR M) (posn (c4.head (tQR M)) .left i) := by
        simp [rd3, mv3, dQI, dQO]
      simp only [raw]; rw [if_neg (by rw [h']; simp only [posn, hQ4, cQ4]; exact hQne _ (by omega) (by omega)), h'])
    (fun i hi => by simp only [posn, hQ4, cQ4]; intro h; exact absurd h (hQne _ (by omega) (by omega)))
    (fun _ => by rw [hQ4])
  obtain ⟨c5, hc5⟩ : ∃ x, (S M).step^[q + 1] c4 = x := ⟨_, rfl⟩
  rw [hc5] at e5
  have e6 := step_keep c5 (.ex0 s) (by rw [e5]; simp)
    (by rw [e5]; simp only [raw]; rw [← e5, if_pos (by simp only [rd]; rw [e5]; simp [posn, hQ4, cQ4, hQ0])])
  have H := ichain hc1 (ichain (ione hc2) (ichain hc3 (ichain (ione hc4) (ichain hc5 (ione e6)))))
  have H' : (S M).step^[3 * q + 5] c = { c5 with state := .ex0 s } := by
    rw [show 3 * q + 5 = q + 1 + (1 + (q + (1 + (q + 1 + 1)))) by omega]; exact H
  refine ⟨_, H', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only; rw [e5, e4, e3]; simp [Function.update_apply, dIQ, dIP, posn, hI2]
  · simp only; rw [e5, e4, e3, e2]; simp [Function.update_apply, show tX M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), dXP, dXI, hX1]
  · simp only; rw [e5]; simp [posn, hQ4]
  · simp only; rw [e5, e4, e3]; simp [Function.update_apply, show tP M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), posn, e2, hP1]; omega
  · intro r; simp only; rw [e5, e4, e3]
    simp only [Function.update_apply, show tP M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), if_false, if_true, newCells, e2, hP1, cP1]
    rw [Nat.testBit_mul_two_pow]
    by_cases h1 : r ≤ q
    · rw [if_neg (by omega), if_pos h1]
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp [hX0, hP0]
      · rw [if_pos (by omega), hXb r h h1, decide_eq_true (by omega : q ≤ 2 * q - r), Bool.true_and,
          show 2 * q - r - q = q - r by omega]
    · rw [if_neg h1]
      by_cases h2 : q + 1 ≤ r ∧ r < q + 1 + q
      · rw [if_pos h2, if_pos (by omega), decide_eq_false (by omega : ¬ q ≤ 2 * q - r), Bool.false_and]
      · rw [if_neg h2, if_neg (by omega)]
  · simp only; rw [e5, e4]; exact cQ3
  · simp only; rw [e5, e4, e3]; simp only [Function.update_apply, show tX M ≠ tQR M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), if_false,
      show tX M ≠ tP M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), show tX M ≠ tI M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])]; rw [e2]; exact cX1
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    obtain ⟨h1, h2, h3, h4⟩ := hl
    simp only
    rw [e5, e4, e3, e2, e1]
    simp [Function.update_apply, h1, h2, h3, h4]

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem ph_ex (c : (S M).Cfg) (s δ : Bool) (q n A v : ℕ) (hs : c.state = .ex0 s)
    (hA1 : 1 ≤ A) (hAq : A + 1 ≤ q) (hnA : n.testBit (A - 1) = true) (hn : n < 2 ^ A)
    (hX0 : c.cells (tX M) 0 = st M)
    (hXne : ∀ r, 1 ≤ r → c.cells (tX M) r ≠ st M)
    (hXb : ∀ r, 1 ≤ r → r ≤ q → c.cells (tX M) r = mb M (n.testBit (q - r)))
    (hP0 : c.cells (tP M) 0 = st M) (hPne : ∀ r, 1 ≤ r → c.cells (tP M) r ≠ st M)
    (hPb : ∀ r, 1 ≤ r → r ≤ 2 * q → c.cells (tP M) r = mb M (v.testBit (2 * q - r)))
    (hPe : ∀ b, c.cells (tP M) (2 * q + 1) ≠ mb M b)
    (hDh : c.head (tDL M) = 1) (hD : c.cells (tDL M) 1 = bitS M δ)
    (o : ℕ) (hOh : c.head (tO M) = o) (hO : ∀ r, o ≤ r → c.cells (tO M) r ≠ st M) :
    ∃ c', (S M).step^[c.head (tX M) + c.head (tP M) + 2 * q + 7 - (if δ then 1 else 0)] c = c' ∧
      c'.state = .clR (j1 M) ∧
      c'.head (tO M) = o + 1 + (q + A + 1 - (if δ then 1 else 0)) ∧
      (∀ r, c'.cells (tO M) r = if r = o then bitS M s
        else if o + 1 ≤ r ∧ r < o + 1 + (q + A + 1 - (if δ then 1 else 0)) then
          bitS M (v.testBit (q + A - (if δ then 1 else 0) - (r - o - 1)))
        else c.cells (tO M) r) ∧
      c'.head (tX M) = q - A + 1 ∧ c'.cells (tX M) = c.cells (tX M) ∧
      c'.head (tP M) = 2 * q + 1 ∧ c'.cells (tP M) = c.cells (tP M) ∧
      Frame c c' [tO M, tX M, tP M] := by
  have dXI : tX M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXO : tX M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXP : tX M ≠ tP M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dPI : tP M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dPO : tP M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dIO : tI M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dOP : tO M ≠ tP M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dOI : tO M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  -- ex0: rewind X
  have e1 := walk1 c (.ex0 s) (by simp) hs (tX M) (tI M) (tO M) dXI dXO dIO .left (c.head (tX M))
    (fun i hi => by
      have h' : rd3 c (tX M) (tI M) (tO M) .left .stay .stay i (tX M) = c.cells (tX M) (posn (c.head (tX M)) .left i) := by
        simp [rd3, mv3, dXI, dXO]
      simp only [raw]; rw [if_neg (by rw [h']; simp only [posn]; exact hXne _ (by omega)), h'])
    (fun i hi => by simp only [posn]; intro h; exact absurd h (hXne _ (by omega)))
    (fun _ => le_rfl)
  obtain ⟨c1, hc1⟩ : ∃ x, (S M).step^[c.head (tX M)] c = x := ⟨_, rfl⟩
  rw [hc1] at e1
  have e2 := step_keep c1 (.ex1 s) (by rw [e1]; simp)
    (by rw [e1]; simp only [raw]; rw [← e1, if_pos (by simp only [rd]; rw [e1]; simp [posn, Nat.sub_self, hX0])])
  obtain ⟨c2, hc2⟩ : ∃ x, (S M).step c1 = x := ⟨_, rfl⟩
  rw [hc2] at e2
  have hP2 : c2.head (tP M) = c.head (tP M) := by rw [e2, e1]; simp [Function.update_apply, dPI, Ne.symm dXP]
  have cP2 : c2.cells (tP M) = c.cells (tP M) := by rw [e2, e1]
  -- ex1: rewind P
  have e3 := walk1 c2 (.ex1 s) (by simp) (by rw [e2]) (tP M) (tI M) (tO M) dPI dPO dIO .left (c.head (tP M))
    (fun i hi => by
      have h' : rd3 c2 (tP M) (tI M) (tO M) .left .stay .stay i (tP M) = c2.cells (tP M) (posn (c2.head (tP M)) .left i) := by
        simp [rd3, mv3, dPI, dPO]
      simp only [raw]; rw [if_neg (by rw [h']; simp only [posn, hP2, cP2]; exact hPne _ (by omega)), h'])
    (fun i hi => by simp only [posn, hP2, cP2]; intro h; exact absurd h (hPne _ (by omega)))
    (fun _ => by rw [hP2])
  obtain ⟨c3, hc3⟩ : ∃ x, (S M).step^[c.head (tP M)] c2 = x := ⟨_, rfl⟩
  rw [hc3] at e3
  have e4 := step_keep c3 (.ex2 s) (by rw [e3]; simp)
    (by rw [e3]; simp only [raw]; rw [← e3, if_pos (by simp only [rd]; rw [e3]; simp [posn, hP2, cP2, hP0])])
  obtain ⟨c4, hc4⟩ : ∃ x, (S M).step c3 = x := ⟨_, rfl⟩
  rw [hc4] at e4
  have hX4 : c4.head (tX M) = 0 := by rw [e4, e3, e2, e1]; simp [Function.update_apply, dXP, posn]
  have hP4 : c4.head (tP M) = 0 := by rw [e4, e3]; simp [posn, hP2]
  have hO4 : c4.head (tO M) = o := by rw [e4, e3, e2, e1]; simp [Function.update_apply, dOP, Ne.symm dXO, hOh]
  have cX4 : c4.cells (tX M) = c.cells (tX M) := by rw [e4, e3, e2, e1]
  have cP4 : c4.cells (tP M) = c.cells (tP M) := by rw [e4, e3, e2, e1]
  have cO4 : c4.cells (tO M) = c.cells (tO M) := by rw [e4, e3, e2, e1]
  -- ex2: sign
  have r4X : rd c4 (tX M) = st M := by simp only [rd, hX4, cX4, hX0]
  have r4P : rd c4 (tP M) = st M := by simp only [rd, hP4, cP4, hP0]
  have e5 := step3 c4 .ex3 (tO M) (tX M) (tP M) (Ne.symm dXO) (Ne.symm dPO) dXP (bitS M s, .right)
    (st M, .right) (st M, .right) (by rw [e4]; simp)
    (by rw [e4]; simp only [raw]; rw [← e4, r4X, r4P]; rfl)
    (fine_w _ _ _ _ (by simp [tO]) (by simp only [rd, hO4, cO4]; exact hO o le_rfl) (by simp))
    (by rw [r4X]; exact fine_st _ _ (by simp)) (by rw [r4P]; exact fine_st _ _ (by simp))
  obtain ⟨c5, hc5⟩ : ∃ x, (S M).step c4 = x := ⟨_, rfl⟩
  rw [hc5] at e5
  have hX5 : c5.head (tX M) = 1 := by rw [e5]; simp [Function.update_apply, dXP, mvh, hX4]
  have hP5 : c5.head (tP M) = 1 := by rw [e5]; simp [mvh, hP4]
  have cX5 : c5.cells (tX M) = c.cells (tX M) := by
    rw [e5]; simp only [Function.update_apply, dXP, if_false, if_true, hX4, cX4]
    rw [← hX0]; exact Function.update_eq_self _ _
  have cP5 : c5.cells (tP M) = c.cells (tP M) := by
    rw [e5]; simp only [Function.update_apply, if_true, hP4, cP4]
    rw [← hP0]; exact Function.update_eq_self _ _
  have hO5 : c5.head (tO M) = o + 1 := by rw [e5]; simp [Function.update_apply, dOP, Ne.symm dXO, mvh, hO4]
  have cO5 : ∀ r, c5.cells (tO M) r = if r = o then bitS M s else c.cells (tO M) r := by
    intro r; rw [e5]; simp [Function.update_apply, dOP, Ne.symm dXO, hO4, cO4]
  -- ex3: skip the leading zeros of bin q n
  have hz : ∀ r, 1 ≤ r → r ≤ q - A → c.cells (tX M) r = mb M false := by
    intro r h1 h2; rw [hXb r h1 (by omega), Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have hone : c.cells (tX M) (q - A + 1) = mb M true := by
    rw [hXb _ (by omega) (by omega), show q - (q - A + 1) = A - 1 by omega, hnA]
  have g1 : mv3 (tX M) (tP M) (tI M) .right .right .stay (tX M) = .right := by simp [mv3, dXP, dXI]
  have g2 : mv3 (tX M) (tP M) (tI M) .right .right .stay (tP M) = .right := by simp [mv3, dPI]
  have e6 := lock2 c5 (fun _ => .ex3) (fun _ => by simp) (by rw [e5]) (tX M) (tP M) (tI M) dXP dXI dPI .right .right
    (fun a => a (tX M)) (fun a => a (tP M)) (q - A)
    (fun i hi => by simp only [raw]; rw [if_pos (by simp only [rd3, g1, posn, hX5, cX5]; exact hz _ (by omega) (by omega))]; rfl)
    (fun i hi => fine_rd _ _ _ (by simp only [rd3, g1, posn, hX5, cX5]; intro h; exact absurd h (hXne _ (by omega))))
    (fun i hi => fine_rd _ _ _ (by simp only [rd3, g2, posn, hP5, cP5]; intro h; exact absurd h (hPne _ (by omega))))
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨c6, hc6⟩ : ∃ x, (S M).step^[q - A] c5 = x := ⟨_, rfl⟩
  rw [hc6] at e6
  have hX6 : c6.head (tX M) = q - A + 1 := by rw [e6]; simp [Function.update_apply, dXP, posn, hX5]; omega
  have hP6 : c6.head (tP M) = q - A + 1 := by rw [e6]; simp [posn, hP5]; omega
  have cX6 : c6.cells (tX M) = c.cells (tX M) := by
    rw [e6]; simp only [Function.update_apply, dXP, if_false, if_true]
    have := newCells_read (c5.cells (tX M)) (c5.head (tX M)) .right (q - A)
    simp only [rd3, g1]; rw [this, cX5]
  have cP6 : c6.cells (tP M) = c.cells (tP M) := by
    rw [e6]; simp only [Function.update_apply, if_true]
    have := newCells_read (c5.cells (tP M)) (c5.head (tP M)) .right (q - A)
    simp only [rd3, g2]; rw [this, cP5]
  have hO6 : c6.head (tO M) = o + 1 := by rw [e6]; simp [Function.update_apply, dOP, Ne.symm dXO, hO5]
  have cO6 : c6.cells (tO M) = c5.cells (tO M) := by rw [e6]; simp [Function.update_apply, dOP, Ne.symm dXO]
  have e7 := step_keep c6 .ex4 (by rw [e6]; simp)
    (by rw [e6]; simp only [raw]; rw [← e6, if_neg (by simp only [rd, hX6, cX6]; rw [hone]; simp [mb, MultitapeTM.bitSym, Ne.symm (Mdist M).2.2.2.2.2.2.2.1])])
  obtain ⟨c7, hc7⟩ : ∃ x, (S M).step c6 = x := ⟨_, rfl⟩
  rw [hc7] at e7
  have hD7 : rd c7 (tDL M) = bitS M δ := by
    simp only [rd]; rw [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, show tDL M ≠ tX M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), show tDL M ≠ tP M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]),
      show tDL M ≠ tO M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), hDh, hD]
  -- ex4: alignment
  obtain ⟨c8, hc8, s8, hP8, cP8, hX8, cX8, hO8, cO8⟩ : ∃ c8, (S M).step c7 = c8 ∧ c8.state = .ex5 ∧
      c8.head (tP M) = q - A + (if δ then 1 else 0) ∧ c8.cells (tP M) = c.cells (tP M) ∧
      c8.head (tX M) = q - A + 1 ∧ c8.cells (tX M) = c.cells (tX M) ∧
      c8.head (tO M) = o + 1 ∧ c8.cells (tO M) = c5.cells (tO M) := by
    cases δ with
    | true =>
      have e8 := step_keep c7 .ex5 (by rw [e7]; simp)
        (by rw [e7]; simp only [raw]; rw [← e7, hD7, if_pos (by rfl)])
      refine ⟨_, e8, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> rw [e7]
      · rw [hP6]; simp only [if_true]
      · exact cP6
      · exact hX6
      · exact cX6
      · exact hO6
      · exact cO6
    | false =>
      have r7 : rd c7 (tP M) = mb M (v.testBit (2 * q - (q - A + 1))) := by
        simp only [rd]; rw [e7]; simp only [hP6, cP6]; rw [hPb _ (by omega) (by omega)]
      have e8 := step1 c7 .ex5 (tP M) (rd c7 (tP M), .left) (by rw [e7]; simp)
        (by rw [e7]; simp only [raw]; rw [← e7, hD7, if_neg (by simp [bitS, z0, z1])]; rfl)
        (fine_rd _ _ _ (by rw [r7]; simp))
      refine ⟨_, e8, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only
      · simp [mvh]; rw [e7, hP6]; simp
      · simp only [Function.update_apply, if_true, rd, Function.update_eq_self]; rw [e7]; exact cP6
      · rw [Function.update_apply, if_neg dXP, e7, hX6]
      · rw [Function.update_apply, if_neg dXP, e7, cX6]
      · rw [Function.update_apply, if_neg dOP, e7, hO6]
      · rw [Function.update_apply, if_neg dOP, e7, cO6]
  -- ex5: copy the window of the product
  set d := (if δ then 1 else 0) with hd
  have hd1 : d ≤ 1 := by rw [hd]; split_ifs <;> omega
  have u1 : mv3 (tO M) (tP M) (tI M) .right .right .stay (tO M) = .right := by simp [mv3, dOP, dOI]
  have u2 : mv3 (tO M) (tP M) (tI M) .right .right .stay (tP M) = .right := by simp [mv3, dPI]
  have rP : ∀ i < q + A + 1 - d, rd3 c8 (tO M) (tP M) (tI M) .right .right .stay i (tP M) =
      mb M (v.testBit (q + A - d - i)) := by
    intro i hi; simp only [rd3, u2, posn, hP8, cP8]; rw [hPb _ (by omega) (by omega)]; congr 2; omega
  have e9 := lock2 c8 (fun _ => .ex5) (fun _ => by simp) s8 (tO M) (tP M) (tI M) dOP dOI dPI .right .right
    (fun a => bitS M (decide (a (tP M) = mb M true))) (fun a => a (tP M)) (q + A + 1 - d)
    (fun i hi => by
      simp only [raw]; rw [if_pos (by rw [rP i hi]; cases v.testBit (q + A - d - i) <;> simp)]; rfl)
    (fun i hi => fine_w _ _ _ _ (by simp [tO]) (by simp only [rd3, u1, posn, hO8, cO8, cO5]; rw [if_neg (by omega)]; exact hO _ (by omega)) (by simp))
    (fun i hi => fine_rd _ _ _ (by rw [rP i hi]; simp))
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨c9, hc9⟩ : ∃ x, (S M).step^[q + A + 1 - d] c8 = x := ⟨_, rfl⟩
  rw [hc9] at e9
  have hP9 : c9.head (tP M) = 2 * q + 1 := by rw [e9]; simp [posn, hP8]; omega
  have cP9 : c9.cells (tP M) = c.cells (tP M) := by
    rw [e9]; simp only [Function.update_apply, if_true]
    have := newCells_read (c8.cells (tP M)) (c8.head (tP M)) .right (q + A + 1 - d)
    simp only [rd3, u2]; rw [this, cP8]
  have e10 := step_keep c9 (.clR (j1 M)) (by rw [e9]; simp)
    (by rw [e9]; simp only [raw]; rw [← e9]
        have h1 : rd c9 (tP M) = c.cells (tP M) (2 * q + 1) := by simp only [rd, hP9, cP9]
        rw [h1, if_neg (by intro h; rcases h with h | h <;> exact hPe _ h)])
  have H := ichain hc1 (ichain (ione hc2) (ichain hc3 (ichain (ione hc4) (ichain (ione hc5) (ichain hc6
    (ichain (ione hc7) (ichain (ione hc8) (ichain hc9 (ione e10)))))))))
  have H' : (S M).step^[c.head (tX M) + c.head (tP M) + 2 * q + 7 - d] c = { c9 with state := .clR (j1 M) } := by
    rw [show c.head (tX M) + c.head (tP M) + 2 * q + 7 - d = c.head (tX M) + (1 + (c.head (tP M) + (1 + (1 + (q - A +
      (1 + (1 + (q + A + 1 - d + 1)))))))) by omega]; exact H
  refine ⟨_, H', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only; rw [e9]; simp [Function.update_apply, dOP, posn, hO8]
  · intro r; simp only; rw [e9]
    simp only [Function.update_apply, dOP, if_false, if_true, newCells, hO8, cO8, cO5]
    by_cases h0 : r = o
    · subst h0; rw [if_neg (by omega), if_pos rfl, if_pos rfl]
    · rw [if_neg h0]
      by_cases h1 : o + 1 ≤ r ∧ r < o + 1 + (q + A + 1 - d)
      · rw [if_pos h1, if_pos h1, rP _ (by omega), mb_dec, if_neg h0, show r - (o + 1) = r - o - 1 by omega]
      · rw [if_neg h1, if_neg h1, if_neg h0]
  · simp only; rw [e9]; simp [Function.update_apply, dXP, dXO, hX8]
  · simp only; rw [e9]; simp [Function.update_apply, dXP, dXO, cX8]
  · exact hP9
  · exact cP9
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    have F8 : ∀ l, l ≠ tO M → l ≠ tX M → l ≠ tP M → c8.cells l = c7.cells l ∧ c8.head l = c7.head l := by
      intro l h1 h2 h3
      rw [← hc8]
      cases δ with
      | true => rw [step_keep c7 .ex5 (by rw [e7]; simp) (by rw [e7]; simp only [raw]; rw [← e7, hD7, if_pos (by rfl)])]; exact ⟨rfl, rfl⟩
      | false =>
        rw [step1 c7 .ex5 (tP M) (rd c7 (tP M), .left) (by rw [e7]; simp)
          (by rw [e7]; simp only [raw]; rw [← e7, hD7, if_neg (by simp [bitS, z0, z1])]; rfl)
          (fine_rd _ _ _ (by intro h; simp only [rd] at h; rw [e7] at h; simp only [hP6, cP6] at h; exact absurd h (hPne _ (by omega))))]
        simp [Function.update_apply, h3]
    obtain ⟨a8, b8⟩ := F8 l h1 h2 h3
    simp only
    rw [e9]; simp only [Function.update_apply, h1, h3, if_false]
    rw [a8, b8, e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, h1, h2, h3]

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

def nextCl (j : Fin M.k) : St M.K M.k := if h : j.val + 1 < M.k then .clR ⟨j.val + 1, h⟩ else .fin

theorem clean1 (c : (S M).Cfg) (j : Fin M.k) (hj : 1 ≤ j.val) (hs : c.state = .clR j) (R : ℕ)
    (hPre : Pre (c.cells (ι M j)) R) (hh : c.head (ι M j) ≤ R + 1) (h0 : c.cells (ι M j) 0 = st M)
    (hne : ∀ r, 1 ≤ r → c.cells (ι M j) r ≠ st M) :
    ∃ c', (S M).step^[2 * R + 4 - c.head (ι M j)] c = c' ∧ c'.state = nextCl j ∧
      (∀ r, c'.cells (ι M j) r = if r = 0 then st M else bl M) ∧ c'.head (ι M j) = 0 ∧
      Frame c c' [ι M j] := by
  have dI : ι M j ≠ tI M := by simp [ι, tI, Fin.ext_iff]
  have dO : ι M j ≠ tO M := by simp [ι, tO, Fin.ext_iff]; omega
  have dIO : tI M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  obtain ⟨P1, P2⟩ := hPre
  set h := c.head (ι M j) with hhd
  -- clR: walk right to the first blank
  have e1 := walk1 c (.clR j) (by simp) hs (ι M j) (tI M) (tO M) dI dO dIO .right (R + 1 - h)
    (fun i hi => by
      have h' : rd3 c (ι M j) (tI M) (tO M) .right .stay .stay i (ι M j) = c.cells (ι M j) (posn (c.head (ι M j)) .right i) := by
        simp [rd3, mv3, dI, dO]
      simp only [raw]
      rw [if_neg (by
        rw [h']; simp only [posn]
        rcases Nat.eq_zero_or_pos (h + i) with hz | hz
        · rw [← hhd, hz, h0]; simp [st, bl]
        · rw [← hhd]; exact P1 _ hz (by omega)), h'])
    (by simp) (by simp)
  obtain ⟨c1, hc1⟩ : ∃ x, (S M).step^[R + 1 - h] c = x := ⟨_, rfl⟩
  rw [hc1] at e1
  have e2 := step_keep c1 (.clL j) (by rw [e1]; simp)
    (by rw [e1]; simp only [raw]; rw [← e1, if_pos (by simp only [rd]; rw [e1]; simp only [Function.update_apply, if_true, posn]; rw [← hhd, show h + (R + 1 - h) = R + 1 by omega]; exact P2 _ (by omega))])
  obtain ⟨c2, hc2⟩ : ∃ x, (S M).step c1 = x := ⟨_, rfl⟩
  rw [hc2] at e2
  have hh2 : c2.head (ι M j) = R + 1 := by rw [e2, e1]; simp [posn]; omega
  have cc2 : c2.cells (ι M j) = c.cells (ι M j) := by rw [e2, e1]
  -- clL: erase leftwards
  have w1 : mv3 (ι M j) (tI M) (tO M) .left .stay .stay (ι M j) = .left := by simp [mv3, dI, dO]
  have hne' : ∀ r, 1 ≤ r → r ≤ R + 1 → c.cells (ι M j) r ≠ st M := fun r h1 _ => hne r h1
  have e3 := lock1 c2 (fun _ => .clL j) (fun _ => by simp) (by rw [e2]) (ι M j) (tI M) (tO M) dI dO dIO
    .left (fun _ => bl M) (R + 1)
    (fun i hi => by simp only [raw]; rw [if_neg (by simp only [rd3, w1, posn, hh2, cc2]; exact hne' _ (by omega) (by omega))])
    (fun i hi => fine_w _ _ _ _ (by simp [ι]) (by simp only [rd3, w1, posn, hh2, cc2]; exact hne' _ (by omega) (by omega)) (by simp [bl, st]))
    (by simp) (fun _ => by rw [hh2])
  obtain ⟨c3, hc3⟩ : ∃ x, (S M).step^[R + 1] c2 = x := ⟨_, rfl⟩
  rw [hc3] at e3
  have cc3 : ∀ r, c3.cells (ι M j) r = if r = 0 then st M else bl M := by
    intro r; rw [e3]; simp only [Function.update_apply, if_true, newCells, hh2, cc2]
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · subst h2; exact h0
    · exact P2 _ (by omega)
  have e4 := step_keep c3 (nextCl j) (by rw [e3]; simp)
    (by rw [e3]; simp only [raw]; rw [← e3, if_pos (by simp only [rd]; rw [cc3]; rw [e3]; simp [posn, hh2])]; rfl)
  have H := ichain hc1 (ichain (ione hc2) (ichain hc3 (ione e4)))
  have H' : (S M).step^[2 * R + 4 - h] c = { c3 with state := nextCl j } := by
    rw [show 2 * R + 4 - h = R + 1 - h + (1 + (R + 1 + 1)) by omega]; exact H
  refine ⟨_, H', rfl, cc3, ?_, ?_⟩
  · rw [e3]; simp [posn, hh2]
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rw [e3, e2, e1]; simp [Function.update_apply, hl]

end FOS

namespace FOS
open IntMul
variable {M : MultitapeTM}

def CleanOK (c : (S M).Cfg) (j' : Fin M.k) (B : ℕ) : Prop :=
  ∃ R ≤ B, Pre (c.cells (ι M j')) R ∧ c.head (ι M j') ≤ R + 1 ∧ c.cells (ι M j') 0 = st M ∧
    ∀ r, 1 ≤ r → c.cells (ι M j') r ≠ st M

theorem clean_all (B : ℕ) (d : ℕ) : ∀ (c : (S M).Cfg) (j : Fin M.k), M.k - j.val = d → 1 ≤ j.val →
    c.state = .clR j → (∀ j' : Fin M.k, j.val ≤ j'.val → CleanOK c j' B) →
    ∃ t ≤ d * (2 * B + 4), ∃ c', (S M).step^[t] c = c' ∧ c'.state = .fin ∧
      (∀ j' : Fin M.k, j.val ≤ j'.val → (∀ r, c'.cells (ι M j') r = if r = 0 then st M else bl M) ∧
        c'.head (ι M j') = 0) ∧
      (∀ l : Fin (KK M), (∀ j' : Fin M.k, j.val ≤ j'.val → l ≠ ι M j') →
        c'.cells l = c.cells l ∧ c'.head l = c.head l) := by
  induction d with
  | zero => intro c j hd; have := j.isLt; omega
  | succ d ih =>
    intro c j hd hj hs hOK
    obtain ⟨R, hRB, hPre, hh, h0, hne⟩ := hOK j le_rfl
    obtain ⟨c1, e1, s1, cc1, hh1, F1⟩ := clean1 c j hj hs R hPre hh h0 hne
    have Fr : ∀ l, l ≠ ι M j → c1.cells l = c.cells l ∧ c1.head l = c.head l :=
      fun l hl => F1 l (by simp [hl])
    unfold nextCl at s1
    split_ifs at s1 with hk
    · -- more tapes to clean
      obtain ⟨t', ht', c', e', s', C', F'⟩ := ih c1 ⟨j.val + 1, hk⟩ (by simp only; omega) (by simp only; omega) s1
        (fun j' hj' => by
          have hne' : ι M j' ≠ ι M j := by intro h; have := ι_inj h; subst this; simp at hj'
          obtain ⟨R', a, b, c', d', e'⟩ := hOK j' (by simp at hj'; omega)
          refine ⟨R', a, ?_, ?_, ?_, ?_⟩
          · rw [(Fr _ hne').1]; exact b
          · rw [(Fr _ hne').2]; exact c'
          · rw [(Fr _ hne').1]; exact d'
          · rw [(Fr _ hne').1]; exact e')
      refine ⟨2 * R + 4 - c.head (ι M j) + t', ?_, c', by rw [iter_add, e1, e'], s', ?_, ?_⟩
      · have : 2 * R + 4 - c.head (ι M j) ≤ 2 * B + 4 := by omega
        have := Nat.add_mul d 1 (2 * B + 4); omega
      · intro j' hj'
        by_cases hjj : j' = j
        · subst hjj
          have hne' : ∀ j'' : Fin M.k, j'.val + 1 ≤ j''.val → ι M j' ≠ ι M j'' := by
            intro j'' h1 h2; have := ι_inj h2; subst this; omega
          obtain ⟨a, b⟩ := F' (ι M j') (fun j'' h => hne' j'' (by simpa using h))
          exact ⟨fun r => by rw [a, cc1], by rw [b, hh1]⟩
        · exact C' j' (by simp; have : j'.val ≠ j.val := fun h => hjj (Fin.ext h); omega)
      · intro l hl
        obtain ⟨a, b⟩ := F' l (fun j'' h => hl j'' (by simp at h; omega))
        obtain ⟨a', b'⟩ := Fr l (hl j le_rfl)
        exact ⟨a.trans a', b.trans b'⟩
    · -- last tape
      refine ⟨2 * R + 4 - c.head (ι M j), by have := Nat.add_mul d 1 (2 * B + 4); omega, c1, e1, s1, ?_, ?_⟩
      · intro j' hj'
        have : j' = j := by ext; have := j'.isLt; omega
        subst this
        exact ⟨cc1, hh1⟩
      · intro l hl
        exact Fr l (hl j le_rfl)

end FOS

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Classical
noncomputable section

namespace FOS
open IntMul
variable {M : MultitapeTM}

theorem step_c0 (c : (S M).Cfg) (l : Fin (KK M)) (h : c.cells l 0 = st M) :
    ((S M).step c).cells l 0 = st M := by
  simp only [MultitapeTM.step, Function.update_apply]
  split_ifs with h0
  · exact ((S M).start_preserved _ _ l (by simp only; rw [← h0]; exact h)).1
  · exact h

theorem iter_c0 (l : Fin (KK M)) (t : ℕ) : ∀ (c : (S M).Cfg), c.cells l 0 = st M →
    ((S M).step^[t] c).cells l 0 = st M := by
  induction t with
  | zero => intro c h; exact h
  | succ t ih => intro c h; rw [Function.iterate_succ_apply']; exact step_c0 _ l (ih c h)

theorem step_nst (c : (S M).Cfg) (l : Fin (KK M)) (h : ∀ r, 1 ≤ r → c.cells l r ≠ st M) :
    ∀ r, 1 ≤ r → ((S M).step c).cells l r ≠ st M := by
  intro r hr
  simp only [MultitapeTM.step, Function.update_apply]
  split_ifs with h0
  · exact (S M).start_only_at_start _ _ l (by simp only; rw [← h0]; exact h r hr)
  · exact h r hr

theorem iter_nst (l : Fin (KK M)) (t : ℕ) : ∀ (c : (S M).Cfg), (∀ r, 1 ≤ r → c.cells l r ≠ st M) →
    ∀ r, 1 ≤ r → ((S M).step^[t] c).cells l r ≠ st M := by
  induction t with
  | zero => intro c h; exact h
  | succ t ih => intro c h; rw [Function.iterate_succ_apply']; exact step_nst _ l (ih c h)

/-! ## facts about the multiplier `M` -/

theorem Mhead (t : ℕ) : ∀ (cm : M.Cfg) (i : Fin M.k), (M.step^[t] cm).head i ≤ cm.head i + t := by
  induction t with
  | zero => intro cm i; simp
  | succ t ih =>
    intro cm i
    rw [Function.iterate_succ_apply']
    have := ih cm i
    simp only [MultitapeTM.step]
    split <;> omega

theorem Min (t : ℕ) : ∀ (cm : M.Cfg), (M.step^[t] cm).cells M.inTape = cm.cells M.inTape := by
  induction t with
  | zero => intro cm; rfl
  | succ t ih =>
    intro cm
    rw [Function.iterate_succ_apply', ← ih cm]
    simp only [MultitapeTM.step]
    have := M.input_readonly (M.step^[t] cm).state (fun i => (M.step^[t] cm).cells i ((M.step^[t] cm).head i))
    simp only [MultitapeTM.inTape] at this ⊢
    rw [this, Function.update_eq_self]

theorem Mhalt (cm : M.Cfg) (h : cm.state = M.qHalt) : M.step cm = cm := by
  obtain ⟨s, ce, he⟩ := cm
  simp only at h
  subst h
  simp only [MultitapeTM.step, M.halt_fixed, Function.update_eq_self]

theorem Mfirst (x y : List Bool) (t : ℕ) (w : List Bool) (h : M.HaltsWithOutput x y t w) :
    ∃ t0 ≤ t, (∀ t' < t0, (M.step^[t'] (M.initCfg x y)).state ≠ M.qHalt) ∧
      M.HaltsWithOutput x y t0 w := by
  have ex : ∃ t, (M.step^[t] (M.initCfg x y)).state = M.qHalt := ⟨t, h.1⟩
  refine ⟨Nat.find ex, Nat.find_min' ex h.1, fun t' ht' => Nat.find_min ex ht', ?_⟩
  have hs := Nat.find_spec ex
  have key : M.step^[t] (M.initCfg x y) = M.step^[Nat.find ex] (M.initCfg x y) := by
    rw [show t = (t - Nat.find ex) + Nat.find ex by have := Nat.find_min' ex h.1; omega,
      Function.iterate_add_apply]
    exact Function.iterate_fixed (Mhalt _ hs) _
  refine ⟨hs, ?_⟩
  rw [← key]; exact h.2

/-! ## binary lists -/

theorem bin_getD (k z i : ℕ) (hi : i < k) : (bin k z).getD i false = z.testBit (k - 1 - i) := by
  simp [bin, List.getD_eq_getElem?_getD, hi]

theorem bin_length (k z : ℕ) : (bin k z).length = k := by simp [bin]

theorem val_append (l : List Bool) (b : Bool) : val (l ++ [b]) = 2 * val l + b.toNat := by
  simp [val, List.foldl_append]

theorem val_bin (k : ℕ) : ∀ z, val (bin k z) = z % 2 ^ k := by
  induction k with
  | zero => intro z; simp [bin, val, Nat.mod_one]
  | succ k ih =>
    intro z
    have hb : bin (k + 1) z = bin k (z / 2) ++ [z.testBit 0] := by
      apply List.ext_getElem
      · simp [bin]
      · intro i h1 h2
        simp only [bin, List.length_ofFn] at h1
        rw [List.getElem_append]
        split_ifs with hi
        · simp only [bin, List.getElem_ofFn, Nat.testBit_div_two]
          simp only [bin_length] at hi
          congr 1; omega
        · simp only [bin, List.getElem_ofFn, List.length_ofFn] at hi ⊢
          simp only [List.getElem_singleton]
          congr 1; omega
    rw [hb, val_append, ih, Nat.pow_succ]
    rw [Nat.testBit_zero]
    have h1 : z % (2 ^ k * 2) = 2 * (z / 2 % 2 ^ k) + z % 2 := by
      rw [Nat.mul_comm (2 ^ k) 2, Nat.mod_mul]; omega
    rw [h1]
    rcases Nat.mod_two_eq_zero_or_one z with h | h <;> simp [h]

theorem tape_getD (L : List M.Sym) (r : ℕ) : M.tapeOf L (r + 1) = L.getD r M.blank := rfl

theorem Mtape_in (q n mg r : ℕ) :
    M.tapeOf ((bin q n).map M.bitSym ++ M.sep :: (bin q mg).map M.bitSym) r =
      if r = 0 then M.startSym else if r ≤ q then M.bitSym (n.testBit (q - r))
      else if r = q + 1 then M.sep else if r ≤ 2 * q + 1 then M.bitSym (mg.testBit (2 * q + 1 - r))
      else M.blank := by
  rcases r with _ | r
  · rfl
  rw [tape_getD]
  simp only [List.getD_eq_getElem?_getD, Nat.add_one_ne_zero, if_false]
  by_cases h1 : r < q
  · rw [List.getElem?_append_left (by simp [bin]; omega)]
    simp [bin, h1, show r + 1 ≤ q by omega]; congr 2; omega
  rw [List.getElem?_append_right (by simp [bin]; omega)]
  simp only [List.length_map, bin_length]
  by_cases h2 : r = q
  · subst h2; simp
  obtain ⟨u, hu⟩ : ∃ u, r - q = u + 1 := ⟨r - q - 1, by omega⟩
  rw [hu, List.getElem?_cons_succ]
  by_cases h3 : u < q
  · simp [bin, h3, h2, show ¬ r + 1 ≤ q by omega, show r + 1 ≠ q + 1 by omega, show r + 1 ≤ 2 * q + 1 by omega]
    congr 2; omega
  · simp [bin, h3, h2, show ¬ r + 1 ≤ q by omega, show r + 1 ≠ q + 1 by omega, show ¬ r + 1 ≤ 2 * q + 1 by omega]

theorem Mtape_out (L v r : ℕ) :
    M.tapeOf ((bin L v).map M.bitSym) r =
      if r = 0 then M.startSym else if r ≤ L then M.bitSym (v.testBit (L - r)) else M.blank := by
  rcases r with _ | r
  · rfl
  rw [tape_getD]
  simp only [List.getD_eq_getElem?_getD, Nat.add_one_ne_zero, if_false]
  by_cases h1 : r < L
  · simp [bin, h1, show r + 1 ≤ L by omega]; congr 2; omega
  · simp [bin, h1, show ¬ r + 1 ≤ L by omega]

theorem O_ext (out : List Bool) (s : Bool) (L v : ℕ) (r : ℕ) :
    (S M).tapeOf ((out ++ s :: bin L v).map (bitS M)) r =
      if r = out.length + 1 then bitS M s
      else if out.length + 2 ≤ r ∧ r < out.length + 2 + L then bitS M (v.testBit (L - 1 - (r - out.length - 2)))
      else (S M).tapeOf (out.map (bitS M)) r := by
  rcases r with _ | r
  · simp; rfl
  rw [tape_getD, tape_getD]
  simp only [List.getD_eq_getElem?_getD, List.map_append, List.map_cons]
  by_cases h1 : r < out.length
  · rw [List.getElem?_append_left (by simp; omega)]
    simp [show r + 1 ≠ out.length + 1 by omega, show ¬ out.length + 2 ≤ r + 1 by omega, show r ≠ out.length by omega]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map]
  have hn : (List.map (bitS M) out)[r]? = none := List.getElem?_eq_none (by simp; omega)
  by_cases h2 : r = out.length
  · subst h2; simp
  obtain ⟨u, hu⟩ : ∃ u, r - out.length = u + 1 := ⟨r - out.length - 1, by omega⟩
  rw [hu, List.getElem?_cons_succ, hn]
  by_cases h3 : u < L
  · simp [bin, h3, h2, show r + 1 ≠ out.length + 1 by omega, show out.length + 2 ≤ r + 1 by omega,
      show r + 1 < out.length + 2 + L by omega]
    congr 2; omega
  · simp [bin, h3, h2, show r + 1 ≠ out.length + 1 by omega, show ¬ r + 1 < out.length + 2 + L by omega]

/-- one step moving tapes without writing -/
theorem step_mv1 (c : (S M).Cfg) (s' : St M.K M.k) (j : Fin (KK M)) (mv : Move)
    (hq : c.state ≠ .halt) (hr : raw M c.state (rd c) = (s', A1 M (rd c) j (rd c j) mv))
    (f : rd c j = st M → mv ≠ .left) :
    (S M).step c = ⟨s', c.cells, Function.update c.head j (mvh (c.head j) mv)⟩ := by
  rw [step1 c s' j (rd c j, mv) hq hr (fine_rd _ _ _ f)]
  simp [rd, Function.update_eq_self]

theorem step_mv2 (c : (S M).Cfg) (s' : St M.K M.k) (j j' : Fin (KK M)) (hjj : j ≠ j') (mv mv' : Move)
    (hq : c.state ≠ .halt)
    (hr : raw M c.state (rd c) = (s', Function.update (A1 M (rd c) j (rd c j) mv) j' (rd c j', mv')))
    (f : rd c j = st M → mv ≠ .left) (f' : rd c j' = st M → mv' ≠ .left) :
    (S M).step c = ⟨s', c.cells,
      Function.update (Function.update c.head j (mvh (c.head j) mv)) j' (mvh (c.head j') mv')⟩ := by
  rw [step2 c s' j j' hjj (rd c j, mv) (rd c j', mv') hq hr (fine_rd _ _ _ f) (fine_rd _ _ _ f')]
  simp [rd, Function.update_eq_self]

/-- invariant at the start of each field (state `f0`) -/
structure FInv (q n : ℕ) (δ : Bool) (c : (S M).Cfg) (p : ℕ) (out : List Bool) : Prop where
  sf : c.state = .f0
  Ih : c.head (tI M) = p
  Oh : c.head (tO M) = out.length + 1
  O : c.cells (tO M) = (S M).tapeOf (out.map (bitS M))
  Xh : c.head (tX M) = 0
  X0 : c.cells (tX M) 0 = st M
  Xne : ∀ r, 1 ≤ r → c.cells (tX M) r ≠ st M
  Xb : ∀ r, 1 ≤ r → r ≤ q → c.cells (tX M) r = mb M (n.testBit (q - r))
  Xs : c.cells (tX M) (q + 1) = m M M.sep
  Xd : ∀ r, 2 * q + 2 ≤ r → dd M (c.cells (tX M) r) = M.blank
  Qh : c.head (tQR M) = 0
  Q0 : c.cells (tQR M) 0 = st M
  Q : ∀ r, 1 ≤ r → r ≤ q → c.cells (tQR M) r = mk M
  Qq : c.cells (tQR M) (q + 1) = bl M
  Dh : c.head (tDL M) = 1
  D : c.cells (tDL M) 1 = bitS M δ
  W : ∀ j : Fin M.k, 1 ≤ j.val → (∀ r, c.cells (ι M j) r = if r = 0 then st M else bl M) ∧
    c.head (ι M j) = 0

theorem O_nst (out : List Bool) (r : ℕ) (hr : out.length + 1 ≤ r) :
    (S M).tapeOf (out.map (bitS M)) r = bl M := by
  rcases r with _ | r
  · omega
  rw [tape_getD (M := S M)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem ι_ne_X (j : Fin M.k) (hj : 1 ≤ j.val) : ι M j ≠ tX M := by
  simp [ι, tX, Fin.ext_iff]; omega

theorem tail (c : (S M).Cfg) (s δ : Bool) (q n A v B p : ℕ) (out : List Bool) (hs : c.state = .ex0 s)
    (hA1 : 1 ≤ A) (hAq : A + 1 ≤ q) (hnA : n.testBit (A - 1) = true) (hn : n < 2 ^ A)
    (hIh : c.head (tI M) = p)
    (hOh : c.head (tO M) = out.length + 1) (hO : c.cells (tO M) = (S M).tapeOf (out.map (bitS M)))
    (hX0 : c.cells (tX M) 0 = st M) (hXne : ∀ r, 1 ≤ r → c.cells (tX M) r ≠ st M)
    (hXb : ∀ r, 1 ≤ r → r ≤ q → c.cells (tX M) r = mb M (n.testBit (q - r)))
    (hXs : c.cells (tX M) (q + 1) = m M M.sep) (hXd : ∀ r, 2 * q + 2 ≤ r → dd M (c.cells (tX M) r) = M.blank)
    (hPb : ∀ r, 1 ≤ r → r ≤ 2 * q → c.cells (tP M) r = mb M (v.testBit (2 * q - r)))
    (hPe : ∀ b, c.cells (tP M) (2 * q + 1) ≠ mb M b)
    (hDh : c.head (tDL M) = 1) (hD : c.cells (tDL M) 1 = bitS M δ)
    (hQh : c.head (tQR M) = 0) (hQ0 : c.cells (tQR M) 0 = st M)
    (hQ : ∀ r, 1 ≤ r → r ≤ q → c.cells (tQR M) r = mk M) (hQq : c.cells (tQR M) (q + 1) = bl M)
    (hCl : ∀ j : Fin M.k, 1 ≤ j.val → c.cells (ι M j) 0 = st M ∧ (∀ r, 1 ≤ r → c.cells (ι M j) r ≠ st M) ∧
      ∃ R ≤ B, Pre (c.cells (ι M j)) R ∧ (j ≠ j1 M → c.head (ι M j) ≤ R + 1))
    (hB : 2 * q ≤ B) :
    ∃ t ≤ c.head (tX M) + c.head (tP M) + 2 * q + 7 + (M.k - 1) * (2 * B + 4) + q + 2, ∃ c',
      (S M).step^[t] c = c' ∧ FInv q n δ c' p (out ++ s :: bin (q + A + 1 - (if δ then 1 else 0)) v) := by
  have dXI : tX M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXO : tX M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dIO : tI M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have hj1 : 1 ≤ (j1 M).val := by simp [j1]
  obtain ⟨hP0, hPne, -⟩ := hCl (j1 M) hj1
  obtain ⟨c1, e1, s1, hO1h, hO1, hX1h, hX1, hP1h, hP1, F1⟩ := ph_ex c s δ q n A v hs hA1 hAq hnA hn
    hX0 hXne hXb hP0 hPne hPb hPe hDh hD (out.length + 1) hOh
    (fun r hr => by rw [hO, O_nst out r hr]; simp [bl, st])
  have ne1 : ∀ j : Fin M.k, 1 ≤ j.val → j ≠ j1 M → ι M j ∉ [tO M, tX M, tP M] := by
    intro j hj hj1'
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨by simp [ι, tO, Fin.ext_iff]; omega, ι_ne_X j hj, fun h => hj1' (ι_inj h)⟩
  obtain ⟨t2, ht2, c2, e2, s2, C2, F2⟩ := clean_all B (M.k - 1) c1 (j1 M) (by simp [j1]) hj1 s1
    (fun j' hj' => by
      obtain ⟨a0, ane, R, hRB, hPre, hh⟩ := hCl j' (by have : (j1 M).val = 1 := rfl; omega)
      by_cases hjj : j' = j1 M
      · subst hjj
        have hR : 2 * q ≤ R := by
          by_contra hlt
          exact mb_ne_bl (M := M) _ ((hPb (2 * q) (by omega) le_rfl).symm.trans (hPre.2 _ (by omega)))
        refine ⟨R, hRB, ?_, ?_, ?_, ?_⟩
        · show Pre (c1.cells (tP M)) R; rw [hP1]; exact hPre
        · show c1.head (tP M) ≤ R + 1; rw [hP1h]; omega
        · show c1.cells (tP M) 0 = st M; rw [hP1]; exact a0
        · intro r hr; show c1.cells (tP M) r ≠ st M; rw [hP1]; exact ane r hr
      · have hF := F1 _ (ne1 j' (by have : (j1 M).val = 1 := rfl; omega) hjj)
        refine ⟨R, hRB, ?_, ?_, ?_, ?_⟩
        · rw [hF.1]; exact hPre
        · rw [hF.2]; exact hh hjj
        · rw [hF.1]; exact a0
        · rw [hF.1]; exact ane)
  have nX : ∀ j' : Fin M.k, (j1 M).val ≤ j'.val → tX M ≠ ι M j' := fun j' hj' h =>
    ι_ne_X j' (by have : (j1 M).val = 1 := rfl; omega) h.symm
  obtain ⟨cX2, hX2⟩ := F2 (tX M) nX
  rw [hX1h] at hX2
  have e3 := walk1 c2 .fin (by simp) s2 (tX M) (tI M) (tO M) dXI dXO dIO .left (q - A + 1)
    (fun i hi => by
      have h' : rd3 c2 (tX M) (tI M) (tO M) .left .stay .stay i (tX M) = c2.cells (tX M) (posn (c2.head (tX M)) .left i) := by
        simp [rd3, mv3, dXI, dXO]
      simp only [raw]; rw [if_neg (by rw [h']; simp only [posn, hX2, cX2, hX1]; exact hXne _ (by omega)), h'])
    (fun i hi => by simp only [posn, hX2, cX2, hX1]; intro h; exact absurd h (hXne _ (by omega)))
    (fun _ => by rw [hX2])
  obtain ⟨c3, hc3⟩ : ∃ x, (S M).step^[q - A + 1] c2 = x := ⟨_, rfl⟩
  rw [hc3] at e3
  have e4 := step_keep c3 .f0 (by rw [e3]; simp)
    (by rw [e3]; simp only [raw]; rw [← e3, if_pos (by simp only [rd]; rw [e3]; simp [posn, hX2, cX2, hX1, hX0])])
  obtain ⟨c4, hc4⟩ : ∃ x, (S M).step c3 = x := ⟨_, rfl⟩
  rw [hc4] at e4
  have H := ichain e1 (ichain e2 (ichain hc3 (ione hc4)))
  -- frame facts
  have keep4 : ∀ l, l ≠ tX M → (∀ j' : Fin M.k, (j1 M).val ≤ j'.val → l ≠ ι M j') →
      c4.cells l = c1.cells l ∧ c4.head l = c1.head l := by
    intro l hl1 hl2
    obtain ⟨a, b⟩ := F2 l hl2
    rw [e4, e3]; simp only [Function.update_apply, hl1, if_false]; exact ⟨a, b⟩
  have cells4 : ∀ l, c4.cells l = c2.cells l := by intro l; rw [e4, e3]
  have hd1 : (if δ then 1 else 0) ≤ 1 := by split_ifs <;> omega
  refine ⟨_, ?_, c4, H, ?_⟩
  · have : c.head (tX M) + c.head (tP M) + 2 * q + 7 - (if δ then 1 else 0) ≤
        c.head (tX M) + c.head (tP M) + 2 * q + 7 := by omega
    omega
  have nI : ∀ j' : Fin M.k, (j1 M).val ≤ j'.val → tI M ≠ ι M j' := fun j' _ h => by
    have := congrArg Fin.val h; simp [ι, tI] at this; omega
  have nO : ∀ j' : Fin M.k, (j1 M).val ≤ j'.val → tO M ≠ ι M j' := fun j' _ h => by
    have := congrArg Fin.val h; simp [ι, tO] at this; omega
  have nQ : ∀ j' : Fin M.k, (j1 M).val ≤ j'.val → tQR M ≠ ι M j' := fun j' _ h => by
    have := congrArg Fin.val h; simp [ι, tQR] at this; omega
  have nD : ∀ j' : Fin M.k, (j1 M).val ≤ j'.val → tDL M ≠ ι M j' := fun j' _ h => by
    have := congrArg Fin.val h; simp [ι, tDL] at this; omega
  have fI := F1 (tI M) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨?_, ?_, ?_⟩ <;> (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
  have fQ := F1 (tQR M) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨?_, ?_, ?_⟩ <;> (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
  have fD := F1 (tDL M) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨?_, ?_, ?_⟩ <;> (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
  have kI := keep4 (tI M) (Ne.symm dXI) nI
  have kO := keep4 (tO M) (Ne.symm dXO) nO
  have kQ := keep4 (tQR M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) nQ
  have kD := keep4 (tDL M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) nD
  have cX4 : c4.cells (tX M) = c.cells (tX M) := by rw [cells4, cX2, hX1]
  refine ⟨by rw [e4], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kI.2, fI.2, hIh]
  · rw [kO.2, hO1h]; simp [bin_length]; omega
  · rw [kO.1]; funext r; rw [hO1 r, O_ext]
    simp only [List.length_append, List.length_cons]
    split_ifs <;> first | rfl | omega | skip
    all_goals rw [hO]
  · rw [e4, e3]; simp [posn, hX2]
  · rw [cX4]; exact hX0
  · rw [cX4]; exact hXne
  · rw [cX4]; exact hXb
  · rw [cX4]; exact hXs
  · rw [cX4]; exact hXd
  · rw [kQ.2, fQ.2, hQh]
  · rw [kQ.1, fQ.1, hQ0]
  · rw [kQ.1, fQ.1]; exact hQ
  · rw [kQ.1, fQ.1, hQq]
  · rw [kD.2, fD.2, hDh]
  · rw [kD.1, fD.1, hD]
  · intro j hj
    obtain ⟨a, b⟩ := C2 j (by have : (j1 M).val = 1 := rfl; omega)
    refine ⟨fun r => by rw [cells4, a r], ?_⟩
    rw [e4, e3]; simp only [Function.update_apply, show ι M j ≠ tX M from ι_ne_X j hj, if_false]; exact b

theorem Tq_nonneg (q : ℕ) (Tq : ℝ) (hM : MultipliesAt M q Tq) : 0 ≤ Tq := by
  obtain ⟨t, ht, -⟩ := hM (bin q 0) (bin q 0) (bin_length _ _) (bin_length _ _)
  exact le_trans (Nat.cast_nonneg t) ht

theorem tapeOf_nil (r : ℕ) : M.tapeOf [] r = if r = 0 then M.startSym else M.blank := by
  rcases r with _ | r
  · rfl
  · rfl

theorem dd_clean (r : ℕ) : dd M (if r = 0 then st M else bl M) = M.tapeOf [] r := by
  rw [tapeOf_nil]; split_ifs <;> rfl

theorem pre_clean : Pre (fun r => if r = 0 then st M else bl M) 0 := by
  refine ⟨fun p h1 h2 => by omega, fun p hp => by simp; omega⟩

/-- prefix: the two steps `f0`, `f1` -/
theorem field_pre (c : (S M).Cfg) (q n : ℕ) (δ : Bool) (p : ℕ) (out : List Bool) (hI : FInv q n δ c p out)
    (s b : Bool) (hc0 : c.cells (tI M) p = bitS M s) (hc1 : c.cells (tI M) (p + 1) = bitS M b) :
    ∃ c2, (S M).step^[2] c = c2 ∧ c2.state = (if b then .bd1 s else .nx s) ∧ c2.cells = c.cells ∧
      c2.head (tI M) = p + 2 ∧ c2.head (tQR M) = 1 ∧
      ∀ l, l ≠ tI M → l ≠ tQR M → c2.head l = c.head l := by
  have dIQ : tI M ≠ tQR M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have r0 : rd c (tI M) = bitS M s := by simp only [rd, hI.Ih, hc0]
  have e1 := step_mv2 c (.f1 s) (tI M) (tQR M) dIQ .right .right (by rw [hI.sf]; simp)
    (by rw [hI.sf]; simp only [raw]; rw [if_neg (by rw [r0]; simp), r0, bitS_dec]) (fun _ => by simp) (fun _ => by simp)
  obtain ⟨c1, hc1'⟩ : ∃ x, (S M).step c = x := ⟨_, rfl⟩
  rw [hc1'] at e1
  have h1I : c1.head (tI M) = p + 1 := by rw [e1]; simp [Function.update_apply, dIQ, mvh, hI.Ih]
  have r1 : rd c1 (tI M) = bitS M b := by simp only [rd, h1I]; rw [e1]; exact hc1
  have e2 := step_mv1 c1 (if b then .bd1 s else .nx s) (tI M) .right (by rw [e1]; simp)
    (by rw [e1]; simp only [raw]; rw [← e1, r1]; cases b <;> simp [bitS, z0, z1]) (fun _ => by simp)
  refine ⟨_, ichain (ione hc1') (ione e2), rfl, by rw [e1], ?_, ?_, ?_⟩
  · simp [mvh, h1I]
  · simp only [Function.update_apply, Ne.symm dIQ, if_false]; rw [e1]; simp [mvh, hI.Qh]
  · intro l h1 h2; simp only [Function.update_apply, h1, if_false]; rw [e1]; simp [h1, h2]

theorem ι_ne_small (j : Fin M.k) (l : Fin (KK M)) (hl : l.val < 8) : ι M j ≠ l := by
  intro h; have := congrArg Fin.val h; simp [ι] at this; omega

theorem field_nx (c : (S M).Cfg) (q n A : ℕ) (δ : Bool) (Tq : ℝ) (hM : MultipliesAt M q Tq)
    (hA1 : 1 ≤ A) (hAq : A + 1 ≤ q) (hnA : n.testBit (A - 1) = true) (hn : n < 2 ^ A)
    (p : ℕ) (out : List Bool) (hI : FInv q n δ c p out) (s : Bool) (mag : ℕ) (hmag : mag < 2 ^ q)
    (hc0 : c.cells (tI M) p = bitS M s) (hc1 : c.cells (tI M) (p + 1) = bitS M false)
    (hcr : ∀ r, 1 ≤ r → r ≤ q → c.cells (tI M) (p + 1 + r) = bitS M (mag.testBit (q - r))) :
    ∃ t c', (S M).step^[t] c = c' ∧ (t : ℝ) ≤ ((4 * M.k + 20 : ℕ) : ℝ) * ((q + 1 : ℕ) + Tq) ∧
      FInv q n δ c' (p + q + 2) (out ++ s :: bin (q + A + 1 - (if δ then 1 else 0)) (n * mag)) := by
  have hn' : n < 2 ^ q := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨c2, e2, s2, cc2, hI2, hQ2, hh2⟩ := field_pre c q n δ p out hI s false hc0 hc1
  simp only [Bool.false_eq_true, if_false] at s2
  have dXI : tX M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXQ : tX M ≠ tQR M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  obtain ⟨c3, e3, s3, hI3, hX3h, hQ3h, hX3, hQ3, F3⟩ := ph_prep c2 s q n mag s2 (p + 2) hI2
    (fun r h1 h2 => by rw [cc2, show p + 2 + r - 1 = p + 1 + r by omega]; exact hcr r h1 h2)
    (by rw [hh2 _ dXI dXQ]; exact hI.Xh) (by rw [cc2]; exact hI.X0) (by rw [cc2]; exact hI.Xne)
    (by rw [cc2]; exact hI.Xb) (by rw [cc2]; exact hI.Xs) hQ2 (by rw [cc2]; exact hI.Q0)
    (by rw [cc2]; exact hI.Q) (by rw [cc2]; exact hI.Qq)
  -- unchanged tapes from c to c3
  have k3 : ∀ l, l ∉ [tI M, tX M, tQR M] → c3.cells l = c.cells l ∧ c3.head l = c.head l := by
    intro l hl
    obtain ⟨a, b⟩ := F3 l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    exact ⟨a.trans (by rw [cc2]), b.trans (hh2 l hl.1 hl.2.2)⟩
  have kι : ∀ j : Fin M.k, 1 ≤ j.val → c3.cells (ι M j) = c.cells (ι M j) ∧ c3.head (ι M j) = c.head (ι M j) := by
    intro j hj
    apply k3
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨ι_ne_small j _ (by simp [tI]), ι_ne_X j hj, ι_ne_small j _ (by simp [tQR])⟩
  have cX3 : ∀ r, c3.cells (tX M) r = if q + 2 ≤ r ∧ r ≤ 2 * q + 1 then mb M (mag.testBit (2 * q + 1 - r))
      else c.cells (tX M) r := by intro r; rw [hX3 r, cc2]
  -- the multiplier run
  obtain ⟨tm, htm, hH⟩ := hM (bin q n) (bin q mag) (bin_length _ _) (bin_length _ _)
  obtain ⟨t0, ht0, hnh, hH0⟩ := Mfirst _ _ _ _ hH
  set cm := M.initCfg (bin q n) (bin q mag) with hcm
  have hval : val (bin q n) * val (bin q mag) = n * mag := by
    rw [val_bin, val_bin, Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt hmag]
  have inT : ∀ r, cm.cells M.inTape r = M.tapeOf ((bin q n).map M.bitSym ++ M.sep :: (bin q mag).map M.bitSym) r := by
    intro r; simp [hcm, MultitapeTM.initCfg]
  have hR : SimRel c3 cm := by
    refine ⟨fun i r => ?_, fun i r hr => ?_, fun i => ?_⟩
    · by_cases hi : i = M.inTape
      · subst hi
        show dd M (c3.cells (tX M) r) = _
        rw [inT, Mtape_in, cX3]
        split_ifs <;> first | omega | skip
        · exact dd_mb _
        · rename_i _ h; subst h; rw [hI.X0]; rfl
        · rename_i _ _ h; rw [hI.Xb r (by omega) h, dd_mb]
        · rename_i _ _ _ h; subst h; rw [hI.Xs, dd_msep]
        · exact hI.Xd r (by omega)
      · have hi1 : 1 ≤ i.val := by
          by_contra h0; exact hi (Fin.ext (by simp [MultitapeTM.inTape]; omega))
        rw [(kι i hi1).1, (hI.W i hi1).1 r, dd_clean]
        simp [hcm, MultitapeTM.initCfg, hi]
    · by_cases hi : i.val = 0
      · have : ι M i = tX M := by simp [ι, tX, Fin.ext_iff, hi]
        rw [this, cX3]; split_ifs
        · simp
        · exact hI.Xne r hr
      · rw [(kι i (by omega)).1, (hI.W i (by omega)).1 r, if_neg (by omega)]; simp [bl, st]
    · by_cases hi : i.val = 0
      · have : ι M i = tX M := by simp [ι, tX, Fin.ext_iff, hi]
        rw [this, hX3h]; simp [hcm, MultitapeTM.initCfg]
      · rw [(kι i (by omega)).2, (hI.W i (by omega)).2]; simp [hcm, MultitapeTM.initCfg]
  obtain ⟨R1, R2, R3, R4⟩ := sim_run s t0 c3 cm s3 hR hnh (fun j hj => ⟨0, by
      rw [(kι j hj).1]; have := (hI.W j hj).1; rw [show c.cells (ι M j) = fun r => if r = 0 then st M else bl M from funext this]
      exact pre_clean, by rw [(kι j hj).2, (hI.W j hj).2]; omega, rfl⟩)
  obtain ⟨c4, hc4⟩ : ∃ x, (S M).step^[t0] c3 = x := ⟨_, rfl⟩
  rw [hc4] at R1 R2 R3 R4
  have e5 := step_keep c4 (.ex0 s) (by rw [R2]; simp)
    (by rw [R2]; simp only [raw]; rw [hH0.1, if_pos rfl])
  obtain ⟨c5, hc5⟩ : ∃ x, (S M).step c4 = x := ⟨_, rfl⟩
  rw [hc5] at e5
  have C5 : c5.cells = c4.cells := by rw [e5]
  have H5 : c5.head = c4.head := by rw [e5]
  -- small tapes
  have sm : ∀ l : Fin (KK M), l.val < 8 → l ≠ tI M → l ≠ tQR M →
      c5.cells l = c.cells l ∧ c5.head l = c.head l := by
    intro l hl h1 h2
    rw [C5, H5, (R3 l hl).1, (R3 l hl).2]
    apply k3
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨h1, ?_, h2⟩
    intro h; rw [h] at hl; simp [tX, ι] at hl
  have oT : ∀ r, (M.step^[t0] cm).cells M.inTape r = M.tapeOf ((bin q n).map M.bitSym ++ M.sep :: (bin q mag).map M.bitSym) r := by
    intro r; rw [Min, inT]
  have hXdd : ∀ r, dd M (c5.cells (tX M) r) = M.tapeOf ((bin q n).map M.bitSym ++ M.sep :: (bin q mag).map M.bitSym) r := by
    intro r; rw [C5, ← oT]; exact R1.1 M.inTape r
  have hXne5 : ∀ r, 1 ≤ r → c5.cells (tX M) r ≠ st M := by
    intro r hr; rw [C5]; exact R1.2.1 M.inTape r hr
  have hPdd : ∀ r, dd M (c5.cells (tP M) r) = M.tapeOf ((bin (2 * q) (n * mag)).map M.bitSym) r := by
    intro r; rw [C5, ← hval, ← hH0.2]; exact R1.1 (j1 M) r
  have hPne5 : ∀ r, 1 ≤ r → c5.cells (tP M) r ≠ st M := by
    intro r hr; rw [C5]; exact R1.2.1 (j1 M) r hr
  have hc5ι0 : ∀ j : Fin M.k, c5.cells (ι M j) 0 = st M := by
    intro j; rw [C5, ← hc4]
    apply iter_c0
    by_cases hj : j.val = 0
    · have : ι M j = tX M := by simp [ι, tX, Fin.ext_iff, hj]
      rw [this, cX3]; simp [hI.X0]
    · rw [(kι j (by omega)).1, (hI.W j (by omega)).1]; simp
  obtain ⟨t6, ht6, c6, e6, hF⟩ := tail c5 s δ q n A (n * mag) (t0 + 2 * q) (p + q + 2) out (by rw [e5])
    hA1 hAq hnA hn
    (by rw [H5, (R3 (tI M) (by simp [tI])).2, hI3]; omega)
    (by rw [(sm (tO M) (by simp [tO]) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, hI.Oh])
    (by rw [(sm (tO M) (by simp [tO]) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, hI.O])
    (hc5ι0 _) hXne5
    (fun r h1 h2 => dd_eq_bit _ (hXne5 r h1) _ (by rw [hXdd, Mtape_in, if_neg (show r ≠ 0 by omega), if_pos h2]))
    (dd_eq_sep _ (hXne5 _ (by omega)) (by rw [hXdd, Mtape_in]; simp))
    (fun r hr => by rw [hXdd, Mtape_in]; simp [show r ≠ 0 by omega, show ¬ r ≤ q by omega, show r ≠ q + 1 by omega, show ¬ r ≤ 2 * q + 1 by omega])
    (fun r h1 h2 => dd_eq_bit _ (hPne5 r h1) _ (by rw [hPdd, Mtape_out, if_neg (show r ≠ 0 by omega), if_pos h2]))
    (fun b => dd_blank_not_bit _ (by rw [hPdd, Mtape_out]; simp) b)
    (by rw [(sm (tDL M) (by simp [tDL]) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).2, hI.Dh])
    (by rw [(sm (tDL M) (by simp [tDL]) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))).1, hI.D])
    (by rw [H5, (R3 (tQR M) (by simp [tQR])).2, hQ3h])
    (by rw [C5, (R3 (tQR M) (by simp [tQR])).1, hQ3, cc2, hI.Q0])
    (by rw [C5, (R3 (tQR M) (by simp [tQR])).1, hQ3, cc2]; exact hI.Q)
    (by rw [C5, (R3 (tQR M) (by simp [tQR])).1, hQ3, cc2, hI.Qq])
    (fun j hj => by
      refine ⟨hc5ι0 j, fun r hr => by rw [C5]; exact R1.2.1 j r hr, ?_⟩
      obtain ⟨R, hRt, hPre, hh⟩ := R4 j hj
      exact ⟨R, by omega, by rw [C5]; exact hPre, fun _ => by rw [H5]; exact hh⟩)
    (by omega)
  refine ⟨2 + (5 * q + 8) + t0 + 1 + t6, c6, ?_, ?_, hF⟩
  · rw [show 2 + (5 * q + 8) + t0 + 1 + t6 = 2 + ((5 * q + 8) + (t0 + (1 + t6))) by ring]
    exact ichain e2 (ichain e3 (ichain hc4 (ichain (ione hc5) e6)))
  · -- time
    have hxX : c5.head (tX M) ≤ t0 := by
      show c5.head (ι M M.inTape) ≤ t0; rw [H5, R1.2.2 M.inTape]; have := Mhead t0 cm M.inTape; have h0 : cm.head M.inTape = 0 := by rw [hcm]; rfl
      omega
    have hxP : c5.head (tP M) ≤ t0 := by
      show c5.head (ι M (j1 M)) ≤ t0; rw [H5, R1.2.2 (j1 M)]; have := Mhead t0 cm (j1 M); have h0 : cm.head (j1 M) = 0 := by rw [hcm]; rfl
      omega
    obtain ⟨K, hK⟩ : ∃ K, M.k = K + 1 := ⟨M.k - 1, by have := M.two_le_k; omega⟩
    have hnat : 2 + (5 * q + 8) + t0 + 1 + t6 ≤ (4 * M.k + 20) * (q + 1 + t0) := by
      rw [hK] at ht6 ⊢
      simp only [Nat.add_sub_cancel] at ht6
      nlinarith
    have ht0 : (t0 : ℝ) ≤ Tq := le_trans (by exact_mod_cast ht0) htm
    calc ((2 + (5 * q + 8) + t0 + 1 + t6 : ℕ) : ℝ) ≤ (((4 * M.k + 20) * (q + 1 + t0) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ((4 * M.k + 20 : ℕ) : ℝ) * ((q + 1 : ℕ) + (t0 : ℝ)) := by push_cast; ring
      _ ≤ ((4 * M.k + 20 : ℕ) : ℝ) * ((q + 1 : ℕ) + Tq) := by gcongr

theorem field_bd (c : (S M).Cfg) (q n A : ℕ) (δ : Bool) (Tq : ℝ) (hTq : 0 ≤ Tq)
    (hA1 : 1 ≤ A) (hAq : A + 1 ≤ q) (hnA : n.testBit (A - 1) = true) (hn : n < 2 ^ A)
    (p : ℕ) (out : List Bool) (hI : FInv q n δ c p out) (s : Bool)
    (hc0 : c.cells (tI M) p = bitS M s) (hc1 : c.cells (tI M) (p + 1) = bitS M true) :
    ∃ t c', (S M).step^[t] c = c' ∧ (t : ℝ) ≤ ((4 * M.k + 20 : ℕ) : ℝ) * ((q + 1 : ℕ) + Tq) ∧
      FInv q n δ c' (p + q + 2) (out ++ s :: bin (q + A + 1 - (if δ then 1 else 0)) (n * 2 ^ q)) := by
  obtain ⟨c2, e2, s2, cc2, hI2, hQ2, hh2⟩ := field_pre c q n δ p out hI s true hc0 hc1
  simp only [if_true] at s2
  have dXI : tX M ≠ tI M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have dXQ : tX M ≠ tQR M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have hj1 : 1 ≤ (j1 M).val := by simp [j1]
  have dPI : tP M ≠ tI M := ι_ne_small _ _ (by simp [tI])
  have dPQ : tP M ≠ tQR M := ι_ne_small _ _ (by simp [tQR])
  have cP : ∀ r, c.cells (tP M) r = if r = 0 then st M else bl M := (hI.W (j1 M) hj1).1
  obtain ⟨c3, e3, s3, hI3, hX3h, hQ3h, hP3h, hP3, hQ3, hX3, F3⟩ := ph_bd c2 s q n s2 (p + 2) hI2
    (by rw [hh2 _ dXI dXQ]; exact hI.Xh) (by rw [cc2]; exact hI.X0)
    (by rw [cc2]; exact hI.Xb) (by rw [cc2]; exact hI.Xs)
    (by rw [hh2 _ dPI dPQ]; exact (hI.W (j1 M) hj1).2) (by rw [cc2, cP]; simp)
    (fun r hr => by rw [cc2, cP, if_neg (by omega)])
    hQ2 (by rw [cc2]; exact hI.Q0) (by rw [cc2]; exact hI.Q) (by rw [cc2]; exact hI.Qq)
  have k3 : ∀ l, l ∉ [tI M, tX M, tQR M, tP M] → c3.cells l = c.cells l ∧ c3.head l = c.head l := by
    intro l hl
    obtain ⟨a, b⟩ := F3 l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    exact ⟨a.trans (by rw [cc2]), b.trans (hh2 l hl.1 hl.2.2.1)⟩
  have cP3 : ∀ r, c3.cells (tP M) r = if 1 ≤ r ∧ r ≤ 2 * q then mb M ((n * 2 ^ q).testBit (2 * q - r))
      else if r = 0 then st M else bl M := by intro r; rw [hP3 r, cc2, cP]
  have small : ∀ l : Fin (KK M), l.val < 8 → l ≠ tI M → l ≠ tQR M → l ∉ [tI M, tX M, tQR M, tP M] := by
    intro l hl h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨h1, ?_, h2, ?_⟩
    · intro h; rw [h] at hl; simp [tX, ι] at hl
    · intro h; rw [h] at hl; simp [tP, ι] at hl
  have kO := k3 (tO M) (small _ (by simp [tO]) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])))
  have kD := k3 (tDL M) (small _ (by simp [tDL]) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])))
  obtain ⟨t6, ht6, c6, e6, hF⟩ := tail c3 s δ q n A (n * 2 ^ q) (2 * q) (p + q + 2) out s3
    hA1 hAq hnA hn
    (by rw [hI3]; omega)
    (by rw [kO.2, hI.Oh]) (by rw [kO.1, hI.O])
    (by rw [hX3, cc2]; exact hI.X0) (by rw [hX3, cc2]; exact hI.Xne) (by rw [hX3, cc2]; exact hI.Xb)
    (by rw [hX3, cc2]; exact hI.Xs) (by rw [hX3, cc2]; exact hI.Xd)
    (fun r h1 h2 => by rw [cP3, if_pos ⟨h1, h2⟩])
    (fun b => by rw [cP3, if_neg (by omega), if_neg (by omega)]; exact fun h => mb_ne_bl (M := M) b h.symm)
    (by rw [kD.2, hI.Dh]) (by rw [kD.1, hI.D])
    hQ3h (by rw [hQ3, cc2, hI.Q0]) (by rw [hQ3, cc2]; exact hI.Q) (by rw [hQ3, cc2, hI.Qq])
    (fun j hj => by
      by_cases hjj : j = j1 M
      · subst hjj
        refine ⟨by rw [show ι M (j1 M) = tP M from rfl, cP3]; simp, fun r hr => ?_, 2 * q, le_rfl, ?_, fun h => absurd rfl h⟩
        · rw [show ι M (j1 M) = tP M from rfl, cP3]; split_ifs <;> first | exact mb_ne_st _ | omega | simp [bl, st]
        · rw [show ι M (j1 M) = tP M from rfl]
          refine ⟨fun r h1 h2 => by rw [cP3, if_pos ⟨h1, h2⟩]; simp, fun r hr => by rw [cP3, if_neg (by omega), if_neg (by omega)]⟩
      · have hk := k3 (ι M j) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨ι_ne_small j _ (by simp [tI]), ι_ne_X j hj, ι_ne_small j _ (by simp [tQR]), fun h => hjj (ι_inj h)⟩)
        have hW := hI.W j hj
        rw [hk.1, hk.2, show c.cells (ι M j) = fun r => if r = 0 then st M else bl M from funext hW.1, hW.2]
        exact ⟨by simp, fun r hr => by simp [show r ≠ 0 by omega, bl, st], 0, by omega, pre_clean, fun _ => by omega⟩)
    le_rfl
  refine ⟨2 + (3 * q + 5) + t6, c6, ?_, ?_, hF⟩
  · rw [show 2 + (3 * q + 5) + t6 = 2 + ((3 * q + 5) + t6) by ring]
    exact ichain e2 (ichain e3 e6)
  · rw [hX3h, hP3h] at ht6
    obtain ⟨K, hK⟩ : ∃ K, M.k = K + 1 := ⟨M.k - 1, by have := M.two_le_k; omega⟩
    have hnat : 2 + (3 * q + 5) + t6 ≤ (4 * M.k + 20) * (q + 1) := by
      rw [hK] at ht6 ⊢
      simp only [Nat.add_sub_cancel] at ht6
      nlinarith
    calc ((2 + (3 * q + 5) + t6 : ℕ) : ℝ) ≤ (((4 * M.k + 20) * (q + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ((4 * M.k + 20 : ℕ) : ℝ) * ((q + 1 : ℕ) + 0) := by push_cast; ring
      _ ≤ ((4 * M.k + 20 : ℕ) : ℝ) * ((q + 1 : ℕ) + Tq) := by gcongr

theorem field (c : (S M).Cfg) (q n A : ℕ) (δ : Bool) (Tq : ℝ) (hM : MultipliesAt M q Tq)
    (hA1 : 1 ≤ A) (hAq : A + 1 ≤ q) (hnA : n.testBit (A - 1) = true) (hn : n < 2 ^ A)
    (p : ℕ) (out : List Bool) (hI : FInv q n δ c p out) (s : Bool) (mag : ℕ) (hmag : mag ≤ 2 ^ q)
    (hc0 : c.cells (tI M) p = bitS M s) (hc1 : c.cells (tI M) (p + 1) = bitS M (mag.testBit q))
    (hcr : ∀ r, 1 ≤ r → r ≤ q → c.cells (tI M) (p + 1 + r) = bitS M (mag.testBit (q - r))) :
    ∃ t c', (S M).step^[t] c = c' ∧ (t : ℝ) ≤ ((4 * M.k + 20 : ℕ) : ℝ) * ((q + 1 : ℕ) + Tq) ∧
      FInv q n δ c' (p + q + 2) (out ++ s :: bin (q + A + 1 - (if δ then 1 else 0)) (n * mag)) := by
  by_cases hb : mag.testBit q = true
  · have : mag = 2 ^ q := le_antisymm hmag (Nat.ge_two_pow_of_testBit hb)
    subst this
    exact field_bd c q n A δ Tq (Tq_nonneg q Tq hM) hA1 hAq hnA hn p out hI s hc0 (by rw [hc1, hb])
  · have hlt : mag < 2 ^ q := lt_of_le_of_ne hmag (by rintro rfl; simp at hb)
    exact field_nx c q n A δ Tq hM hA1 hAq hnA hn p out hI s mag hlt hc0 (by rw [hc1]; simp only [Bool.not_eq_true] at hb; rw [hb]) hcr

open BitDFT in
theorem encInt_len (w : ℕ) (z : ℤ) : (encInt w z).length = w + 1 := by
  simp [encInt, bin_length]

open BitDFT in
theorem encList_cons (w : ℕ) (z : ℤ) (L : List ℤ) : encList w (z :: L) = encInt w z ++ encList w L := by
  simp [encList]

theorem getD_left (l l' : List Bool) (i : ℕ) (h : i < l.length) : (l ++ l').getD i false = l.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_right (l l' : List Bool) (i : ℕ) : (l ++ l').getD (l.length + i) false = l'.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

open BitDFT in
theorem loop (q n A : ℕ) (δ : Bool) (Tq : ℝ) (hM : MultipliesAt M q Tq) (hn1 : 1 ≤ n)
    (hA1 : 1 ≤ A) (hAq : A + 1 ≤ q) (hnA : n.testBit (A - 1) = true) (hn : n < 2 ^ A) :
    ∀ (L : List ℤ) (c : (S M).Cfg) (p : ℕ) (out : List Bool), FInv q n δ c p out →
      (∀ z ∈ L, z.natAbs ≤ 2 ^ q) →
      (∀ i < (encList (q + 1) L).length, c.cells (tI M) (p + i) = bitS M ((encList (q + 1) L).getD i false)) →
      c.cells (tI M) (p + (encList (q + 1) L).length) = bl M →
      ∃ t c', (S M).step^[t] c = c' ∧
        (t : ℝ) ≤ L.length * (((4 * M.k + 20 : ℕ) : ℝ) * ((q + 1 : ℕ) + Tq)) + 1 ∧
        c'.state = .halt ∧
        c'.cells (tO M) = (S M).tapeOf ((out ++ encList (q + A + 1 - (if δ then 1 else 0))
          (L.map (fun z => (n : ℤ) * z))).map (bitS M)) := by
  intro L
  induction L with
  | nil =>
    intro c p out hI hL hin hbl
    have e := step_keep c .halt (by rw [hI.sf]; simp)
      (by rw [hI.sf]; simp only [raw]; rw [if_pos (by simp only [rd, hI.Ih]; simpa [encList] using hbl)])
    refine ⟨1, _, ione e, by simp, rfl, ?_⟩
    simp only [List.map_nil, encList, List.flatMap_nil, List.append_nil]; exact hI.O
  | cons z L ih =>
    intro c p out hI hL hin hbl
    have hz := hL z (by simp)
    have len : (encInt (q + 1) z).length = q + 2 := encInt_len _ _
    have hin' : ∀ i < q + 2, c.cells (tI M) (p + i) = bitS M ((encInt (q + 1) z).getD i false) := by
      intro i hi
      rw [hin i (by rw [encList_cons, List.length_append, len]; omega), encList_cons, getD_left _ _ _ (by omega)]
    have g0 : (encInt (q + 1) z).getD 0 false = decide (z < 0) := by simp [encInt]
    have gr : ∀ r, r ≤ q → (encInt (q + 1) z).getD (1 + r) false = z.natAbs.testBit (q - r) := by
      intro r hr
      have : encInt (q + 1) z = [decide (z < 0)] ++ bin (q + 1) z.natAbs := rfl
      rw [this, show 1 + r = [decide (z < 0)].length + r by simp, getD_right, bin_getD _ _ _ (by omega), Nat.add_sub_cancel]
    obtain ⟨t1, c1, e1, ht1, hI1⟩ := field c q n A δ Tq hM hA1 hAq hnA hn p out hI (decide (z < 0)) z.natAbs hz
      (by rw [← g0]; simpa using hin' 0 (by omega))
      (by have := hin' 1 (by omega); rw [this]; congr 1; simpa using gr 0 (Nat.zero_le _))
      (fun r h1 h2 => by rw [Nat.add_assoc, hin' (1 + r) (by omega), gr r h2])
    have cI : c1.cells (tI M) = c.cells (tI M) := by rw [← e1, iter_I]
    obtain ⟨t2, c2, e2, ht2, hs2, hO2⟩ := ih c1 (p + q + 2) _ hI1 (fun z' hz' => hL z' (by simp [hz']))
      (fun i hi => by
        rw [cI, show p + q + 2 + i = p + ((encInt (q + 1) z).length + i) by rw [len]; ring,
          hin _ (by rw [encList_cons, List.length_append]; omega), encList_cons, getD_right])
      (by rw [cI, show p + q + 2 + (encList (q + 1) L).length = p + (encList (q + 1) (z :: L)).length by
          rw [encList_cons, List.length_append, len]; ring]; exact hbl)
    refine ⟨t1 + t2, c2, by rw [iter_add, e1, e2], ?_, hs2, ?_⟩
    · have h1 : ((t1 + t2 : ℕ) : ℝ) = t1 + t2 := by push_cast; ring
      rw [h1, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
    · rw [hO2]
      congr 2
      simp only [List.map_cons, encList_cons, List.append_assoc]
      congr 1
      have hpos : (0 : ℤ) < n := by exact_mod_cast hn1
      simp only [encInt, List.singleton_append, List.cons_append, List.nil_append]
      congr 1
      · simp only [decide_eq_decide]
        constructor
        · intro h; by_contra h'; push_neg at h'; nlinarith
        · intro h; nlinarith
      · rw [Int.natAbs_mul, Int.natAbs_natCast]

end FOS

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Classical
noncomputable section

namespace FOS
open IntMul BitDFT
variable {M : MultitapeTM}

theorem ph_u (c : (S M).Cfg) (hs : c.state = .u) (h0 N : ℕ) (hh : c.head (tI M) = h0)
    (hne : ∀ i < N, c.cells (tI M) (h0 + i) ≠ sp M) (hsp : c.cells (tI M) (h0 + N) = sp M) :
    (S M).step^[N + 1] c = ⟨.f0, c.cells, Function.update c.head (tI M) (h0 + N + 1)⟩ := by
  have d1 : tI M ≠ tO M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have d2 : tI M ≠ tSA M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have d3 : tO M ≠ tSA M := by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])
  have e1 := walk1 c .u (by simp) hs (tI M) (tO M) (tSA M) d1 d2 d3 .right N
    (fun i hi => by
      have h' : rd3 c (tI M) (tO M) (tSA M) .right .stay .stay i (tI M) = c.cells (tI M) (posn (c.head (tI M)) .right i) := by
        simp [rd3, mv3, d1, d2]
      simp only [raw]; rw [if_neg (by rw [h']; simp only [posn, hh]; exact hne i hi), h'])
    (fun _ _ => by simp) (by simp)
  obtain ⟨c1, hc1⟩ : ∃ x, (S M).step^[N] c = x := ⟨_, rfl⟩
  rw [hc1] at e1
  have r1 : rd c1 (tI M) = sp M := by rw [e1]; simp [rd, posn, hh, hsp]
  have e2 := step_mv1 c1 .f0 (tI M) .right (by rw [e1]; simp)
    (by rw [e1]; simp only [raw]; rw [← e1, r1, if_pos rfl]) (fun _ => by simp)
  rw [Function.iterate_succ_apply', hc1, e2, e1]
  simp [posn, hh, mvh]

/-! ## the input tape -/

theorem inp_x (x y : List Bool) (i : ℕ) (hi : i < x.length) :
    (S M).tapeOf (x.map (bitS M) ++ sp M :: y.map (bitS M)) (1 + i) = bitS M (x.getD i false) := by
  rw [Nat.add_comm, tape_getD (M := S M)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [List.getElem?_map, hi]

theorem inp_sep (x y : List Bool) :
    (S M).tapeOf (x.map (bitS M) ++ sp M :: y.map (bitS M)) (x.length + 1) = sp M := by
  rw [tape_getD (M := S M)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem inp_y (x y : List Bool) (i : ℕ) (hi : i < y.length) :
    (S M).tapeOf (x.map (bitS M) ++ sp M :: y.map (bitS M)) (x.length + 2 + i) = bitS M (y.getD i false) := by
  rw [show x.length + 2 + i = (x.length + 1 + i) + 1 by ring, tape_getD (M := S M)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, show x.length + 1 + i - x.length = i + 1 by omega, List.getElem?_cons_succ]
  simp [List.getElem?_map, hi]

theorem inp_end (x y : List Bool) :
    (S M).tapeOf (x.map (bitS M) ++ sp M :: y.map (bitS M)) (x.length + 2 + y.length) = bl M := by
  rw [show x.length + 2 + y.length = (x.length + 1 + y.length) + 1 by ring, tape_getD (M := S M)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, show x.length + 1 + y.length - x.length = y.length + 1 by omega, List.getElem?_cons_succ]
  rw [List.getElem?_eq_none (by simp)]; rfl

theorem encNat_len (n : ℕ) : (encNat n).length = 2 * n.size + 1 := by
  simp [encNat, bin_length]; ring

theorem encNat_getD (n i : ℕ) : (encNat n).getD i false =
    if i < n.size then true else if i = n.size then false
    else if i < 2 * n.size + 1 then n.testBit (2 * n.size - i) else false := by
  simp only [encNat, List.getD_eq_getElem?_getD]
  by_cases h1 : i < n.size
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp [h1]
  by_cases h2 : i = n.size
  · subst h2
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_replicate, List.length_singleton, h1, h2, if_false]
  by_cases h3 : i < 2 * n.size + 1
  · simp [bin, h3, show i - (n.size + 1) < n.size by omega]
    congr 1; omega
  · simp [h3]
    rw [List.getElem?_eq_none (by simp [bin]; omega)]; rfl

theorem init_phase (n q : ℕ) (V y : List Bool) (hn1 : 1 ≤ n) (hAq : n.size ≤ q) :
    ∃ t c, (S M).step^[t] ((S M).initCfg (encNat n ++ encNat q ++ V) y) = c ∧
      t ≤ 2 * n.size + 2 * q.size + 5 + (q + 1) * (2 * q.size + 3) + (4 * q + 9) + (V.length + 1) ∧
      FInv q n (decide (fl n.size n n.size = 2)) c ((encNat n ++ encNat q ++ V).length + 2) [] := by
  set A := n.size with hA
  set C := q.size with hC
  set x := encNat n ++ encNat q ++ V with hx
  set c0 := (S M).initCfg x y with hc0
  have hA1 : 1 ≤ A := by
    rw [hA]; by_contra h; push_neg at h
    have : n.size = 0 := by omega
    rw [Nat.size_eq_zero] at this; omega
  have lenN : (encNat n).length = 2 * A + 1 := encNat_len n
  have lenQ : (encNat q).length = 2 * C + 1 := encNat_len q
  have lenx : x.length = 2 * A + 2 * C + 2 + V.length := by
    rw [hx]; simp only [List.length_append, lenN, lenQ]; ring
  have cI : c0.cells (tI M) = (S M).tapeOf (x.map (bitS M) ++ sp M :: y.map (bitS M)) := by
    rw [hc0]; simp only [MultitapeTM.initCfg]; split_ifs with h
    · rfl
    · exact absurd rfl h
  have cO : ∀ l, l ≠ tI M → c0.cells l = (S M).tapeOf [] := by
    intro l hl
    rw [hc0]; simp only [MultitapeTM.initCfg]; split_ifs with h
    · exact absurd h hl
    · rfl
  have cell : ∀ i < x.length, c0.cells (tI M) (1 + i) = bitS M (x.getD i false) := by
    intro i hi; rw [cI, inp_x x y i hi]
  have xn : ∀ i < 2 * A + 1, x.getD i false = (encNat n).getD i false := by
    intro i hi; rw [hx, getD_left _ _ _ (by simp only [List.length_append, lenN]; omega), getD_left _ _ _ (by omega)]
  have xq : ∀ i < 2 * C + 1, x.getD (2 * A + 1 + i) false = (encNat q).getD i false := by
    intro i hi
    rw [hx, getD_left _ _ _ (by simp only [List.length_append, lenN, lenQ]; omega), ← lenN, getD_right]
  have xV : ∀ i, x.getD (2 * A + 2 * C + 2 + i) false = V.getD i false := by
    intro i
    rw [hx, show 2 * A + 2 * C + 2 + i = (encNat n ++ encNat q).length + i by
      simp only [List.length_append, lenN, lenQ]; ring, getD_right]
  have hblank : ∀ l, l ≠ tI M → ∀ p, 1 ≤ p → c0.cells l p = bl M := by
    intro l hl p hp; rw [cO l hl, tapeOf_nil, if_neg (by omega)]
  obtain ⟨c1, e1, s1, hI1, hO1h, hO1, hN1h, hN1, hN10, hD1h, hD1, hQB1h, hQB10, hQB1C, hQB1, hQR1h, hQR1, F1⟩ :=
    ph_header c0 rfl (fun _ => rfl) (fun i => by
      by_cases hi : i = tI M
      · subst hi; rw [cI]; rfl
      · rw [cO i hi]; rfl) hblank A C n q hA1
    (fun i hi => by rw [cell i (by omega), xn i (by omega), encNat_getD, if_pos hi]; rfl)
    (by rw [Nat.add_comm, cell A (by omega), xn A (by omega), encNat_getD, if_neg (by omega), if_pos rfl]; rfl)
    (fun i hi => by
      rw [show A + 2 + i = 1 + (A + 1 + i) by ring, cell _ (by omega), xn _ (by omega), encNat_getD,
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 2; omega)
    (fun i hi => by
      rw [show 2 * A + 2 + i = 1 + (2 * A + 1 + i) by ring, cell _ (by omega), xq _ (by omega), encNat_getD, if_pos hi]; rfl)
    (by rw [show 2 * A + 2 + C = 1 + (2 * A + 1 + C) by ring, cell _ (by omega), xq _ (by omega), encNat_getD,
        if_neg (by omega), if_pos rfl]; rfl)
    (fun i hi => by
      rw [show 2 * A + 3 + C + i = 1 + (2 * A + 1 + (C + 1 + i)) by ring, cell _ (by omega), xq _ (by omega), encNat_getD,
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 2; omega)
  have small1 : ∀ l : Fin (KK M), 8 ≤ l.val → c1.cells l = c0.cells l ∧ c1.head l = c0.head l := by
    intro l hl; apply F1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at hl <;>
      simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL] at hl
  have hQRc0 : ∀ r, c0.cells (tQR M) r = if r = 0 then st M else bl M := by
    intro r; rw [cO _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])), tapeOf_nil]
  obtain ⟨t2, ht2, c2, e2, s2, hQR2h, hQR2, F2⟩ := ph_dec C q c1 s1 hQB1h hQB10 hQB1C hQB1 (Nat.lt_size_self q)
    (fun i hi => by rw [hQR1, hQR1h, hQRc0, if_neg (by omega)])
  have k2 : ∀ l, l ≠ tQB M → l ≠ tQR M → c2.cells l = c1.cells l ∧ c2.head l = c1.head l := by
    intro l h1 h2; apply F2; simp [h1, h2]
  have hX1 : ∀ r, c1.cells (tX M) r = if r = 0 then st M else bl M := by
    intro r; rw [(small1 (tX M) (by simp [tX, ι])).1, cO _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])), tapeOf_nil]
  have kX := k2 (tX M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
  have kN := k2 (tNB M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
  have nst : ∀ r, 1 ≤ r → c1.cells (tNB M) r ≠ st M := by
    rw [← e1]; apply iter_nst; intro r hr; rw [hblank _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) r hr]; simp [bl, st]
  obtain ⟨c3, e3, s3, hX3h, hX30, hX3b, hX3s, hX3e, hQR3h, hQR3, F3⟩ := ph_x c2 q A n s2 hAq (Nat.lt_size_self n)
    (by rw [hQR2h, hQR1h]; ring) (by rw [hQR2, hQR1, hQR1h, hQRc0]; simp)
    (fun r h1 h2 => by rw [hQR2, hQR1, hQR1h, hQRc0]; split_ifs <;> first | omega | simp [mk, st, bl])
    (by rw [kX.2, (small1 (tX M) (by simp [tX, ι])).2]; rfl) (by rw [kX.1, hX1]; simp)
    (fun r hr => by rw [kX.1, hX1, if_neg (by omega)])
    (by rw [kN.2, hN1h]) (by rw [kN.1, hN10]) (by rw [kN.1]; exact hN1)
    (by rw [kN.1]; exact nst _ (by omega))
  have k3 : ∀ l, l ≠ tQR M → l ≠ tX M → l ≠ tNB M → l ≠ tQB M → c3.cells l = c1.cells l ∧ c3.head l = c1.head l := by
    intro l h1 h2 h3 h4
    obtain ⟨a, b⟩ := F3 l (by simp [h1, h2, h3])
    obtain ⟨a', b'⟩ := k2 l h4 h1
    exact ⟨a.trans a', b.trans b'⟩
  have cI3 : c3.cells (tI M) = c0.cells (tI M) := by rw [← e3, iter_I, ← e2, iter_I, ← e1, iter_I]
  have kI := k3 (tI M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
  have e4 := ph_u c3 s3 (2 * A + 2 * C + 3) V.length (by rw [kI.2, hI1])
    (fun i hi => by
      rw [cI3, show 2 * A + 2 * C + 3 + i = 1 + (2 * A + 2 * C + 2 + i) by ring, cell _ (by omega), xV]; simp)
    (by rw [cI3, cI, show 2 * A + 2 * C + 3 + V.length = x.length + 1 by omega, inp_sep])
  refine ⟨2 * A + 2 * C + 5 + (t2 + (4 * q + 9 + (V.length + 1))), _,
    ichain e1 (ichain e2 (ichain e3 e4)), by nlinarith, ?_⟩
  have ιn : ∀ j : Fin M.k, 1 ≤ j.val → ι M j ≠ tQR M ∧ ι M j ≠ tX M ∧ ι M j ≠ tNB M ∧ ι M j ≠ tQB M ∧ ι M j ≠ tI M :=
    fun j hj => ⟨ι_ne_small _ _ (by simp [tQR]), ι_ne_X j hj, ι_ne_small _ _ (by simp [tNB]),
      ι_ne_small _ _ (by simp [tQB]), ι_ne_small _ _ (by simp [tI])⟩
  have kO := k3 (tO M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
  have kD := k3 (tDL M) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff])) (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))
  have hQRc3 : ∀ r, c3.cells (tQR M) r = if 1 ≤ r ∧ r < 1 + q then mk M else if r = 0 then st M else bl M := by
    intro r; rw [hQR3, hQR2, hQR1, hQR1h, hQRc0]
  refine ⟨rfl, ?_, ?_, ?_, ?_, hX30, ?_, hX3b, hX3s, ?_, hQR3h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp only [Function.update_apply, show tO M ≠ tI M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), if_false]; rw [kO.2, hO1h]; rfl
  · rw [kO.1, hO1, cO _ (by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]))]; rfl
  · simp only [Function.update_apply, show tX M ≠ tI M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), if_false]; exact hX3h
  · intro r hr
    by_cases h1 : r ≤ q
    · rw [hX3b r hr h1]; exact mb_ne_st _
    by_cases h2 : r = q + 1
    · rw [h2, hX3s]; exact m_ne_st _
    · rw [hX3e r (by omega)]; simp [bl, st]
  · intro r hr; rw [hX3e r (by omega)]; rfl
  · rw [hQRc3]; simp
  · intro r h1 h2; rw [hQRc3, if_pos ⟨h1, by omega⟩]
  · rw [hQRc3, if_neg (by omega), if_neg (by omega)]
  · simp only [Function.update_apply, show tDL M ≠ tI M by (simp [tI, tO, tSA, tNB, tSC, tQB, tQR, tDL, tX, tP, ι, j1, Fin.ext_iff]), if_false]; rw [kD.2, hD1h]
  · rw [kD.1, hD1]; by_cases h : fl A n A = 2 <;> simp [h, bitS]
  · intro j hj
    obtain ⟨a1, a2, a3, a4, a5⟩ := ιn j hj
    have kj := k3 (ι M j) a1 a2 a3 a4
    have sj := small1 (ι M j) (by simp [ι])
    refine ⟨fun r => ?_, ?_⟩
    · show c3.cells (ι M j) r = _
      rw [kj.1, sj.1, cO _ a5, tapeOf_nil]
    · simp only [Function.update_apply, a5, if_false]; rw [kj.2, sj.2]; rfl

end FOS

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Classical
noncomputable section

namespace FOS
open IntMul BitDFT

theorem msb (n : ℕ) (hn : 1 ≤ n) : n.testBit (n.size - 1) = true := by
  have h1 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by have := Nat.size_pos.mpr hn; omega)
  have h2 : n < 2 ^ n.size := Nat.lt_size_self n
  have h3 : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := Nat.size_pos.mpr hn; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 2 ^ (n.size - 1) + m := ⟨n - 2 ^ (n.size - 1), by omega⟩
  generalize n.size - 1 = A at h1 h2 h3 hm ⊢
  rw [hm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt (by omega)]; rfl

theorem fl_char (A n : ℕ) : ∀ i, 2 ≤ i →
    fl A n i = if (∀ j, 1 ≤ j → j < i → n.testBit (A - 1 - j) = false) then 2 else 3 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    show gf (gf 0 _) _ = _
    by_cases hb : n.testBit (A - 1 - 1) = true
    · rw [if_neg (fun h => by have := h 1 le_rfl (by norm_num); rw [hb] at this; exact absurd this (by simp)), hb]; rfl
    · rw [if_pos (fun j h1 h2 => by obtain rfl : j = 1 := by omega
                                    simpa using hb)]
      rw [Bool.not_eq_true] at hb; rw [hb]; rfl
  | succ i hi ih =>
    show gf (fl A n i) _ = _
    rw [ih]
    by_cases hz : ∀ j, 1 ≤ j → j < i → n.testBit (A - 1 - j) = false
    · rw [if_pos hz]
      by_cases hb : n.testBit (A - 1 - i) = true
      · rw [hb, if_neg]; · rfl
        intro h; have := h i (by omega) (by omega); rw [hb] at this; exact absurd this (by simp)
      · rw [Bool.not_eq_true] at hb; rw [hb, if_pos]; · rfl
        intro j h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
        · exact hz j h1 h
        · subst h; exact hb
    · rw [if_neg hz, if_neg]
      · cases n.testBit (A - 1 - i) <;> rfl
      · intro h; exact hz fun j h1 h2 => h j h1 (by omega)

theorem lg_eq (n : ℕ) (hn : 1 ≤ n) :
    lg n = n.size - (if decide (fl n.size n n.size = 2) = true then 1 else 0) := by
  set A := n.size with hA
  have hA1 : 1 ≤ A := Nat.size_pos.mpr hn
  have h1 : 2 ^ (A - 1) ≤ n := Nat.lt_size.mp (by omega)
  have h2 : n < 2 ^ A := Nat.lt_size_self n
  have hm := msb n hn
  rw [← hA] at hm
  by_cases hA2 : A = 1
  · have hn1 : n = 1 := by rw [hA2] at h2; omega
    have g : ∀ b, gf 0 b ≠ 2 := by decide
    have : fl A n A ≠ 2 := by rw [hA2]; exact g _
    simp only [this, decide_false, Bool.false_eq_true, if_false, hA2]
    subst hn1; rfl
  rw [fl_char A n A (by omega)]
  by_cases hz : ∀ j, 1 ≤ j → j < A → n.testBit (A - 1 - j) = false
  · rw [if_pos hz]; simp only [decide_true, if_true]
    have hn' : n = 2 ^ (A - 1) := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_two_pow]
      by_cases hk : k < A - 1
      · rw [show k = A - 1 - (A - 1 - k) by omega, hz _ (by omega) (by omega)]; simp; omega
      by_cases hk2 : k = A - 1
      · subst hk2; rw [hm]; simp
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        simp; omega
    unfold lg; rw [hn', Nat.clog_pow 2 _ (by norm_num)]; rw [max_eq_left (by omega)]
  · rw [if_neg hz]; simp only [show (3 : Fin 4) ≠ 2 by decide, decide_false, Bool.false_eq_true, if_false]
    push_neg at hz
    obtain ⟨j, hj1, hj2, hjb⟩ := hz
    have hne : n ≠ 2 ^ (A - 1) := by
      intro h; rw [h, Nat.testBit_two_pow] at hjb; simp at hjb; omega
    have c1 : Nat.clog 2 n ≤ A := Nat.clog_le_of_le_pow h2.le
    have c2 : A - 1 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (lt_of_le_of_ne h1 (Ne.symm hne))
    unfold lg; rw [max_eq_left (by omega)]; omega

theorem size_le_lg (q : ℕ) : q.size ≤ 2 * lg q := by
  have h : q.size ≤ Nat.clog 2 q + 1 := Nat.size_le.mpr
    (lt_of_le_of_lt (Nat.le_pow_clog (by norm_num) q) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  unfold lg; have := le_max_left (Nat.clog 2 q) 1; have := le_max_right (Nat.clog 2 q) 1; omega

theorem disc (p : ℕ) (z : ℤ × ℤ) (h : inDisc p z) : z.1.natAbs ≤ 2 ^ p ∧ z.2.natAbs ≤ 2 ^ p := by
  unfold inDisc value at h
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  rw [norm_div, norm_pow] at h
  simp only [Complex.norm_ofNat] at h
  rw [div_le_one hp] at h
  have r1 := Complex.abs_re_le_norm ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
  have r2 := Complex.abs_im_le_norm ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
  simp at r1 r2
  constructor
  · have : ((z.1.natAbs : ℕ) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs]; push_cast; exact le_trans r1 h
    exact_mod_cast this
  · have : ((z.2.natAbs : ℕ) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs]; push_cast; exact le_trans r2 h
    exact_mod_cast this

end FOS

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Classical
noncomputable section

namespace FOS
open IntMul BitDFT
variable {M : MultitapeTM}

def vecL {n : ℕ} (V : Fin n → ℤ × ℤ) : List ℤ := (List.finRange n).flatMap (fun k => [(V k).1, (V k).2])

theorem encV {n : ℕ} (w : ℕ) (V : Fin n → ℤ × ℤ) : encVector w V = encList w (vecL V) := by
  simp [encVector, encList, vecL, encComplex, List.flatMap_assoc]

theorem vecL_len {n : ℕ} (V : Fin n → ℤ × ℤ) : (vecL V).length = 2 * n := by
  simp [vecL, List.length_flatMap]; ring

theorem encList_len (w : ℕ) (L : List ℤ) : (encList w L).length = L.length * (w + 1) := by
  induction L with
  | nil => simp [encList]
  | cons z L ih => rw [encList_cons, List.length_append, encInt_len, ih, List.length_cons]; ring

theorem initI (x y : List Bool) :
    ((S M).initCfg x y).cells (tI M) = (S M).tapeOf (x.map (bitS M) ++ sp M :: y.map (bitS M)) := by
  simp only [MultitapeTM.initCfg]; split_ifs with h
  · rfl
  · exact absurd rfl h

theorem time_real (n q ℓ A C K t1 t2 : ℕ) (Tq Tnq : ℝ) (hn : 1 ≤ n) (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ)
    (hC : C ≤ 2 * ℓ) (hA : A ≤ n)
    (ht1 : t1 ≤ 2 * A + 2 * C + 5 + (q + 1) * (2 * C + 3) + (4 * q + 9) + (2 * n * (q + 2) + 1))
    (ht2 : (t2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) * ((K : ℝ) * ((q + 1 : ℕ) + Tq)) + 1)
    (hTq : 0 ≤ Tq) (hTnq : 0 ≤ Tnq) :
    ((t1 + t2 : ℕ) : ℝ) ≤ ((K : ℝ) * 4 + 60) * (Tnq + (n : ℝ) * Tq + (q : ℝ) * (ℓ : ℝ) ^ 2 + (n : ℝ) * q) := by
  have h1 : q * C ≤ 2 * (q * ℓ) := by rw [show 2 * (q * ℓ) = q * (2 * ℓ) by ring]; exact Nat.mul_le_mul_left _ hC
  have h6 : 1 ≤ n * q := Nat.mul_pos hn hq
  have h2 : q * ℓ ≤ q * ℓ * ℓ := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : ℓ ≤ q * ℓ := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : q ≤ n * q := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : n ≤ n * q := Nat.le_mul_of_pos_right _ (by omega)
  have hnat : t1 ≤ 40 * (n * q) + 20 * (q * ℓ * ℓ) := by
    have e : (q + 1) * (2 * C + 3) = 2 * (q * C) + 2 * C + 3 * q + 3 := by ring
    have e2 : 2 * n * (q + 2) = 2 * (n * q) + 4 * n := by ring
    omega
  have r1 : (t1 : ℝ) ≤ 40 * ((n : ℝ) * q) + 20 * ((q : ℝ) * ℓ * ℓ) := by exact_mod_cast hnat
  have r4 : (n : ℝ) ≤ n * q := by exact_mod_cast h5
  have r5 : (1 : ℝ) ≤ n * q := by exact_mod_cast (show 1 ≤ n * q by nlinarith)
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have p1 : (0 : ℝ) ≤ K * Tnq := mul_nonneg hK0 hTnq
  have p2 : (0 : ℝ) ≤ (K : ℝ) * (n * Tq) := mul_nonneg hK0 (mul_nonneg hn0 hTq)
  have p3 : (0 : ℝ) ≤ (K : ℝ) * (q * ℓ ^ 2) := mul_nonneg hK0 (by positivity)
  have p4 : (K : ℝ) * n ≤ K * (n * q) := mul_le_mul_of_nonneg_left r4 hK0
  have p5 : (0 : ℝ) ≤ n * Tq := mul_nonneg hn0 hTq
  have p6 : (0 : ℝ) ≤ q * ℓ ^ 2 := by positivity
  push_cast at ht2 ⊢
  have e3 : (2 * (n : ℝ)) * ((K : ℝ) * ((q : ℝ) + 1 + Tq)) = 2 * (K * (n * q)) + 2 * (K * n) + 2 * (K * (n * Tq)) := by ring
  have e4 : ((K : ℝ) * 4 + 60) * (Tnq + (n : ℝ) * Tq + (q : ℝ) * (ℓ : ℝ) ^ 2 + (n : ℝ) * q) =
      4 * (K * Tnq) + 4 * (K * (n * Tq)) + 4 * (K * (q * ℓ ^ 2)) + 4 * (K * (n * q)) + 60 * Tnq + 60 * (n * Tq)
        + 60 * (q * ℓ ^ 2) + 60 * (n * q) := by ring
  have e5 : (q : ℝ) * ℓ * ℓ = q * ℓ ^ 2 := by ring
  rw [e3] at ht2; rw [e4]; rw [e5] at r1
  linarith

theorem main (T : ℕ → ℝ) (hM : Multiplier M T) :
    ∃ S : IntMul.MultitapeTM, ∃ D : ℝ, 0 < D ∧
      ∀ n b : ℕ, 1 ≤ n → 1 ≤ b →
        ∀ U W : Fin n → ℤ × ℤ, vectorDisc (guardPrecision n b) W →
          ∃ t : ℕ, (t : ℝ) ≤ D * transferCost T n (guardPrecision n b) ∧
            S.HaltsWithOutput (fourierInput (guardPrecision n b) U)
              (encVector (guardPrecision n b + 1) W) t
              (encVector (guardPrecision n b + IntMul.lg n + 1)
                (fun k => ((n : ℤ) * (W k).1, (n : ℤ) * (W k).2))) := by
  refine ⟨S M, ((4 * M.k + 20 : ℕ) : ℝ) * 4 + 60, by positivity, ?_⟩
  intro n b hn hb U W hW
  set q := guardPrecision n b with hq
  set A := n.size with hA
  set δ := decide (fl A n A = 2) with hδ
  have hlg := lg_eq n hn
  rw [← hA, ← hδ] at hlg
  have hA1 : 1 ≤ A := Nat.size_pos.mpr hn
  have hd : (if δ = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hAq : A + 1 ≤ q := by rw [hq]; unfold guardPrecision; omega
  have hq1 : 1 ≤ q := by omega
  have hMq := hM q hq1
  obtain ⟨t1, c1, e1, ht1, hF1⟩ := init_phase (M := M) n q (encVector (q + 1) U) (encVector (q + 1) W) hn (by omega)
  set x := encNat n ++ encNat q ++ encVector (q + 1) U with hx
  have hy : encVector (q + 1) W = encList (q + 1) (vecL W) := encV _ _
  have cI1 : c1.cells (tI M) = (S M).tapeOf (x.map (bitS M) ++ sp M :: (encList (q + 1) (vecL W)).map (bitS M)) := by
    rw [← e1, iter_I, initI, hy]
  obtain ⟨t2, c2, e2, ht2, hs2, hO2⟩ := loop q n A δ (T q) hMq hn hA1 hAq (msb n hn) (Nat.lt_size_self n)
    (vecL W) c1 (x.length + 2) [] hF1
    (fun z hz => by
      simp only [vecL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hz
      obtain ⟨k, hk | hk⟩ := hz <;> subst hk
      · exact (disc q (W k) (hW k)).1
      · exact (disc q (W k) (hW k)).2)
    (fun i hi => by rw [cI1, inp_y x _ i hi])
    (by rw [cI1, inp_end])
  refine ⟨t1 + t2, ?_, ?_, ?_⟩
  · -- time bound
    have hℓ1 : 1 ≤ lg q := le_max_right _ _
    have hC : q.size ≤ 2 * lg q := size_le_lg q
    have hAn : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)
    have hV : (encVector (q + 1) U).length = 2 * n * (q + 2) := by
      rw [encV, encList_len, vecL_len]
    rw [hV] at ht1
    rw [vecL_len] at ht2
    have hTq := Tq_nonneg q (T q) hMq
    have hTnq := Tq_nonneg (n * q) (T (n * q)) (hM (n * q) (Nat.mul_pos hn hq1))
    unfold transferCost
    clear_value q A δ x
    exact time_real n q (lg q) n.size q.size (4 * M.k + 20) t1 t2 (T q) (T (n * q)) hn hq1 hℓ1 hC hAn ht1 ht2 hTq hTnq
  · rw [Nat.add_comm, Function.iterate_add_apply]; show ((S M).step^[t2] ((S M).step^[t1] ((S M).initCfg x _))).state = _
    rw [e1, e2, hs2]
  · rw [Nat.add_comm, Function.iterate_add_apply]; show ((S M).step^[t2] ((S M).step^[t1] ((S M).initCfg x _))).cells (tO M) = _
    rw [e1, e2, hO2, List.nil_append, encV]
    show _ = (S M).tapeOf (List.map (bitS M) _)
    congr 3
    · rw [hlg]; omega
    · simp [vecL, List.map_flatMap]

end FOS


open BitDFT

theorem solution
    (M : IntMul.MultitapeTM) (T : ℕ → ℝ) (hM : Multiplier M T) :
    ∃ S : IntMul.MultitapeTM, ∃ D : ℝ, 0 < D ∧
      ∀ n b : ℕ, 1 ≤ n → 1 ≤ b →
        ∀ U W : Fin n → ℤ × ℤ, vectorDisc (guardPrecision n b) W →
          ∃ t : ℕ, (t : ℝ) ≤ D * transferCost T n (guardPrecision n b) ∧
            S.HaltsWithOutput (fourierInput (guardPrecision n b) U)
              (encVector (guardPrecision n b + 1) W) t
              (encVector (guardPrecision n b + IntMul.lg n + 1)
                (fun k => ((n : ℤ) * (W k).1, (n : ℤ) * (W k).2))) :=
  FOS.main T hM

