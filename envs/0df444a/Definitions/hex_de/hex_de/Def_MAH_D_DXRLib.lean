-- Prove2me | Definitions.hex_de.hex_de.Def_MAH_D_DXRLib
-- name    : MAH_D_DXRLib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:42:13.19086+00:00
-- url     : https://prove2.me/theorems/dedee8ec-4b27-4a15-9a77-25f6c9c484e2
-- title:
--   Supporting development: DXRLib
-- statement:
--   Supporting development `DXRLib` for the formalization of Hoza, *Multi-Access Randomness Saves Space, Even for Halting Algorithms* (STOC 2027 submission #92): definitions together with their verified lemmas, packaged as one sorry-free module so that the main proofs stay within the verification time limit.
--
--   Atomic and generic bounded realizers (numbers, booleans, options, lists)
--
--   **Formalization Note** This module is part of a formal disproof of `theorem_1_1` as formalized on the platform. In the formal model the counting oracle writes its answer onto the query tape and the machine may query again on that answer, so the formal class `InPSharpP` can square string lengths at every query. The disproof uses a diagonal language over coded multi-access machines, together with the OAI realizer compiler for the polynomial-time verifier. It contains no unproved statements.
-- source:
--   Hoza, STOC 2027 submission #92, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf

import Mathlib
import Definitions.hex_1c.hex_7a.Def_OAIThreeMachineSched01
import Definitions.hex_77.hex_37.Def_MAH_D_DXRBase

/-!
# Atomic and generic bounded realizers (numbers, booleans, options, lists)
-/

namespace MultiAccessLogspace.Halting.DX

open OAI.ThreeMachine.StackCompiler

namespace PR
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem bd_bool (b : α → Bool) : Bd (fun x => volume (b x)) :=
  (Bd.const 3).mono (fun x => volume_bool _)

/-! ### Numbers -/

def succ : PR (fun n : ℕ => n + 1) where
  R := Realizer.succ
  time := (Bd.mul (Bd.const 200) (Bd.add Bd.vol (Bd.const 1))).mono (fun n => by
    have := Realizer.time_succ_le n; simp only [volume_nat] at *; nlinarith)
  vol := (Bd.add Bd.vol (Bd.const 2)).mono (fun n => by simp only [volume_nat]; omega)

def pred : PR (fun n : ℕ => n - 1) :=
  (⟨Realizer.pred, (Bd.add Bd.vol (Bd.const 2)).mono (fun _ => le_refl _),
    Bd.vol.mono (fun n => by simp only [volume_nat, Nat.pred_eq_sub_one]; omega)⟩ :
    PR Nat.pred).congr (fun _ => rfl)

theorem bd_sq_pair (K : ℕ) : Bd (fun x : ℕ × ℕ => K * (x.1 + x.2 + 1) ^ 2) :=
  (Bd.mul (Bd.const K) (Bd.pow Bd.vol 2)).mono (fun x => by
    obtain ⟨a, b⟩ := x
    simp only [volume_pair, volume_nat]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

def add : PR (fun x : ℕ × ℕ => x.1 + x.2) where
  R := Realizer.add
  time := (bd_sq_pair 10000000).mono (fun x => Realizer.time_add_le x.1 x.2)
  vol := Bd.vol.mono (fun x => by obtain ⟨a, b⟩ := x; simp only [volume_pair, volume_nat]; omega)

def sub : PR (fun x : ℕ × ℕ => x.1 - x.2) where
  R := Realizer.sub
  time := (bd_sq_pair 10000000).mono (fun x => Realizer.time_sub_le x.1 x.2)
  vol := Bd.vol.mono (fun x => by obtain ⟨a, b⟩ := x; simp only [volume_pair, volume_nat]; omega)

def le : PR (fun x : ℕ × ℕ => decide (x.1 ≤ x.2)) where
  R := Realizer.le
  time := (bd_sq_pair 1000000000).mono (fun x => Realizer.time_le_le x.1 x.2)
  vol := bd_bool _

def eqNat : PR (fun x : ℕ × ℕ => decide (x.1 = x.2)) where
  R := Realizer.eqNat
  time := (bd_sq_pair 10000000000).mono (fun x => Realizer.time_eqNat_le x.1 x.2)
  vol := bd_bool _

def test (p : α → Bool) (h : ∀ x, (enc x).nonempty = p x) : PR p where
  R := Realizer.test p h
  time := (Bd.mul (Bd.const 10000) (Bd.add Bd.vol (Bd.const 1))).mono
    (fun x => Realizer.time_test_le p h x)
  vol := bd_bool _

def not : PR (fun b : Bool => !b) where
  R := Realizer.not
  time := (Bd.const 10000).mono (fun b => Realizer.time_not_le b)
  vol := bd_bool _

def and : PR (fun x : Bool × Bool => x.1 && x.2) where
  R := Realizer.and
  time := (Bd.const 10000).mono (fun x => Realizer.time_and_le x)
  vol := bd_bool _

def or : PR (fun x : Bool × Bool => x.1 || x.2) where
  R := Realizer.or
  time := (Bd.const 10000).mono (fun x => Realizer.time_or_le x)
  vol := bd_bool _

def isZero : PR (fun n : ℕ => decide (n = 0)) :=
  ((test (fun n : ℕ => decide (0 < n)) (by intro n; cases n <;> rfl)).comp not).congr
    (fun n => by cases n <;> rfl)

/-- Boolean equality. -/
def beq : PR (fun x : Bool × Bool => decide (x.1 = x.2)) :=
  (ite fst snd (snd.comp not)).congr (fun x => by
    obtain ⟨a, b⟩ := x; cases a <;> cases b <;> rfl)

/-! ### Options and lists: atoms -/

def head? : PR (fun xs : List α => xs.head?) where
  R := (Uniform.head? (I := Unit) (α := fun _ => α)).specialize ()
  time := (Bd.mul (Bd.const 10000) (Bd.add Bd.vol (Bd.const 1))).mono
    (fun xs => Uniform.time_head?_le (I := Unit) (α := fun _ => α) () xs)
  vol := (Bd.add Bd.vol (Bd.const 1)).mono (fun xs => by
    cases xs with
    | nil => simp
    | cons a xs => simp only [List.head?_cons, volume_some, volume_cons]; omega)

def tail : PR (fun xs : List α => xs.tail) where
  R := (Uniform.tail (I := Unit) (α := fun _ => α)).specialize ()
  time := (Bd.add Bd.vol (Bd.const 2)).mono (fun _ => le_refl _)
  vol := Bd.vol.mono (fun xs => by cases xs <;> simp <;> omega)

def optGetD : PR (fun x : Option α × α => x.1.getD x.2) where
  R := (Uniform.getD (I := Unit) (α := fun _ => α)).specialize ()
  time := (Bd.mul (Bd.const 10000) (Bd.add Bd.vol (Bd.const 1))).mono (fun x => by
    obtain ⟨o, a⟩ := x
    have := Uniform.time_getD_le (I := Unit) (α := fun _ => α) () o a
    rw [volume_pair]
    exact this.trans (by omega))
  vol := Bd.vol.mono (fun x => by
    obtain ⟨o, a⟩ := x
    cases o with
    | none => simp; omega
    | some b => simp only [Option.getD_some, volume_pair, volume_some]; omega)

def isCons : PR (fun xs : List α => !xs.isEmpty) :=
  test _ (by intro xs; cases xs <;> rfl)

def isSome : PR (fun o : Option α => o.isSome) :=
  test _ (by intro o; cases o <;> rfl)

/-- `xs.headD d`. -/
def headD : PR (fun x : List α × α => x.1.headD x.2) :=
  ((fst.comp head?).pair snd).comp optGetD |>.congr (fun x => by
    obtain ⟨xs, d⟩ := x; cases xs <;> rfl)

/-! ### Generic list operations -/

def reverse : PR (fun xs : List α => xs.reverse) :=
  ((id.pair (nil : PR (fun _ : List α => ([] : List α)))).comp
    ((cons (α := α)).fold 1 (fun a b => by simp only [volume_cons]; omega))).congr
    (fun xs => by simp only [Realizer.fold_cons_eq, List.append_nil])

theorem volume_reverse' (xs : List α) : volume xs.reverse = volume xs := volume_reverse xs

def append : PR (fun x : List α × List α => x.1 ++ x.2) :=
  (((fst.comp reverse).pair snd).comp
    ((cons (α := α)).fold 1 (fun a b => by simp only [volume_cons]; omega))).congr
    (fun x => by simp only [Realizer.fold_cons_eq, List.reverse_reverse])

theorem foldl_succ_eq (xs : List α) (n : ℕ) :
    xs.foldl (fun b _ => b + 1) n = n + xs.length := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih => simp only [List.foldl_cons, ih, List.length_cons]; omega

def length : PR (fun xs : List α => xs.length) :=
  ((id.pair (const 0)).comp
    ((snd (α := α) (β := ℕ)).comp succ |>.fold 2 (fun a b => by
      have := volume_pos a; simp only [volume_nat] <;> omega))).congr
    (fun xs => by simp only [foldl_succ_eq, Nat.zero_add])

theorem iterate_tail (n : ℕ) (xs : List α) : List.tail^[n] xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, List.drop_tail]

def drop : PR (fun x : List α × ℕ => x.1.drop x.2) :=
  ((snd.pair fst).comp ((tail (α := α)).iterate (fun _ => 0) 0
    (fun s => by cases s <;> simp <;> omega) (fun _ => rfl) (fun _ => Nat.zero_le _))).congr
    (fun x => iterate_tail x.2 x.1)

def getElem? : PR (fun x : List α × ℕ => x.1[x.2]?) :=
  (drop.comp head?).congr (fun x => by simp only [List.head?_drop])

/-- `xs.getD n d`. -/
def getD : PR (fun x : (List α × ℕ) × α => x.1.1.getD x.1.2 x.2) :=
  (((fst.comp getElem?).pair snd).comp optGetD).congr
    (fun x => List.getD_eq_getElem?_getD.symm)

theorem iterate_rep (n : ℕ) (a : α) (l : List α) :
    (fun x : α × List α => (x.1, x.1 :: x.2))^[n] (a, l) = (a, List.replicate n a ++ l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [List.replicate_succ']

/-- `List.replicate n a`. -/
def replicate : PR (fun x : ℕ × α => List.replicate x.1 x.2) :=
  ((fst.pair (snd.pair (nil : PR (fun _ : ℕ × α => ([] : List α))))).comp
    ((fst.pair (cons (α := α))).iterate (fun s => volume s.1) 1
      (fun s => by obtain ⟨a, l⟩ := s; simp only [volume_pair, volume_cons]; omega) (fun _ => rfl)
      (fun s => by obtain ⟨a, l⟩ := s; simp only [volume_pair]; omega)) |>.comp snd).congr
    (fun x => by simp only [iterate_rep, List.append_nil])

theorem iterate_addc (n a c : ℕ) :
    (fun x : ℕ × ℕ => (x.1, x.2 + x.1))^[n] (a, c) = (a, c + n * a) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih]; simp only [Prod.mk.injEq, true_and]; ring

/-- Multiplication. -/
def mul : PR (fun x : ℕ × ℕ => x.1 * x.2) :=
  ((snd.pair (fst.pair (const 0))).comp
    ((fst.pair ((snd.pair fst).comp add)).iterate (fun s => volume s.1) 1
      (fun s => by obtain ⟨a, l⟩ := s; simp only [volume_pair, volume_nat]; omega) (fun _ => rfl)
      (fun s => by obtain ⟨a, l⟩ := s; simp only [volume_pair]; omega)) |>.comp snd).congr
    (fun x => by simp only [iterate_addc, Nat.zero_add]; ring)

/-! ### Search -/

/-- Step of the search fold: state `(key, found, entry)`. -/
def findStep (p : α × γ → Bool) (x : α × (γ × (Bool × α))) : γ × (Bool × α) :=
  if x.2.2.1 then x.2 else if p (x.1, x.2.1) then (x.2.1, (true, x.1)) else x.2

theorem findStep_fold_true (p : α × γ → Bool) (xs : List α) (k : γ) (e : α) :
    xs.foldl (fun b a => findStep p (a, b)) (k, (true, e)) = (k, (true, e)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons]; exact ih

theorem findStep_fold (p : α × γ → Bool) (xs : List α) (k : γ) (d : α) :
    xs.foldl (fun b a => findStep p (a, b)) (k, (false, d)) =
      (k, ((xs.find? (fun a => p (a, k))).isSome, (xs.find? (fun a => p (a, k))).getD d)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons]
    by_cases h : p (a, k) = true
    · rw [show findStep p (a, (k, (false, d))) = (k, (true, a)) by simp [findStep, h],
        findStep_fold_true]
      simp [List.find?_cons, h]
    · rw [show findStep p (a, (k, (false, d))) = (k, (false, d)) by simp [findStep, h], ih]
      simp [List.find?_cons, h]

def findStepPR {p : α × γ → Bool} (P : PR p) : PR (findStep p) :=
  (ite ((snd.comp snd).comp fst)
    (snd)
    (ite ((fst.pair (snd.comp fst)).comp P)
      ((snd.comp fst).pair ((const true).pair fst))
      snd)).congr (fun _ => rfl)

/-- `(xs.find? (p · k)).isSome` and `(xs.find? (p · k)).getD d`. -/
def find {p : α × γ → Bool} (P : PR p) (d : α) :
    PR (fun x : List α × γ => ((x.1.find? (fun a => p (a, x.2))).isSome,
      (x.1.find? (fun a => p (a, x.2))).getD d)) :=
  ((fst.pair (snd.pair (const (false, d)))).comp
    ((findStepPR P).fold 2 (fun a b => by
      obtain ⟨k, f, e⟩ := b
      unfold findStep
      dsimp only
      split
      · omega
      · split
        · simp only [volume_pair, volume_bool_true]
          have := volume_pos e; have := volume_pos f; omega
        · omega)) |>.comp snd).congr
    (fun x => by simp only [findStep_fold])

end PR

end MultiAccessLogspace.Halting.DX


