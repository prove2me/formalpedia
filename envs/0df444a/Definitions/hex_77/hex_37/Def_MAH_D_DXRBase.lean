-- Prove2me | Definitions.hex_77.hex_37.Def_MAH_D_DXRBase
-- name    : MAH_D_DXRBase
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:25:59.740864+00:00
-- url     : https://prove2.me/theorems/77372475-37f3-4c30-a1e4-d1062e4135a3
-- title:
--   Supporting development: DXRBase
-- statement:
--   Supporting development `DXRBase` for the formalization of Hoza, *Multi-Access Randomness Saves Space, Even for Halting Algorithms* (STOC 2027 submission #92): definitions together with their verified lemmas, packaged as one sorry-free module so that the main proofs stay within the verification time limit.
--
--   Polynomially bounded realizers
--
--   `Bd g` : `g x ≤ C * (volume x + 1) ^ d`. `PR f` : a `Realizer f` whose time and output volume
--   are `Bd`. Closure under composition, pairing, choice, folds and iterations with controlled
--   accumulator growth.
--
--   **Formalization Note** This module is part of a formal disproof of `theorem_1_1` as formalized on the platform. In the formal model the counting oracle writes its answer onto the query tape and the machine may query again on that answer, so the formal class `InPSharpP` can square string lengths at every query. The disproof uses a diagonal language over coded multi-access machines, together with the OAI realizer compiler for the polynomial-time verifier. It contains no unproved statements.
-- source:
--   Hoza, STOC 2027 submission #92, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf

import Mathlib
import Definitions.hex_1c.hex_7a.Def_OAIThreeMachineSched01

/-!
# Polynomially bounded realizers

`Bd g` : `g x ≤ C * (volume x + 1) ^ d`. `PR f` : a `Realizer f` whose time and output volume
are `Bd`. Closure under composition, pairing, choice, folds and iterations with controlled
accumulator growth.
-/

namespace MultiAccessLogspace.Halting.DX

open OAI.ThreeMachine.StackCompiler

/-- Polynomially bounded in the input volume. -/
def Bd {α : Type} [Coding α] (g : α → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ x, g x ≤ C * (volume x + 1) ^ d

namespace Bd
variable {α β : Type} [Coding α] [Coding β]

theorem mono {g h : α → ℕ} (hh : Bd h) (hle : ∀ x, g x ≤ h x) : Bd g := by
  obtain ⟨C, d, hC⟩ := hh
  exact ⟨C, d, fun x => (hle x).trans (hC x)⟩

theorem const (c : ℕ) : Bd (fun _ : α => c) := ⟨c, 0, fun _ => by simp⟩

theorem vol : Bd (fun x : α => volume x) := ⟨1, 1, fun _ => by simp⟩

theorem add {g h : α → ℕ} (hg : Bd g) (hh : Bd h) : Bd (fun x => g x + h x) := by
  obtain ⟨C1, d1, h1⟩ := hg
  obtain ⟨C2, d2, h2⟩ := hh
  refine ⟨C1 + C2, max d1 d2, fun x => ?_⟩
  have e1 : (volume x + 1) ^ d1 ≤ (volume x + 1) ^ (max d1 d2) :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have e2 : (volume x + 1) ^ d2 ≤ (volume x + 1) ^ (max d1 d2) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc g x + h x ≤ C1 * (volume x + 1) ^ d1 + C2 * (volume x + 1) ^ d2 :=
        Nat.add_le_add (h1 x) (h2 x)
    _ ≤ C1 * (volume x + 1) ^ (max d1 d2) + C2 * (volume x + 1) ^ (max d1 d2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
    _ = (C1 + C2) * (volume x + 1) ^ (max d1 d2) := by ring

theorem mul {g h : α → ℕ} (hg : Bd g) (hh : Bd h) : Bd (fun x => g x * h x) := by
  obtain ⟨C1, d1, h1⟩ := hg
  obtain ⟨C2, d2, h2⟩ := hh
  refine ⟨C1 * C2, d1 + d2, fun x => ?_⟩
  calc g x * h x ≤ (C1 * (volume x + 1) ^ d1) * (C2 * (volume x + 1) ^ d2) :=
        Nat.mul_le_mul (h1 x) (h2 x)
    _ = (C1 * C2) * (volume x + 1) ^ (d1 + d2) := by ring

theorem pow {g : α → ℕ} (hg : Bd g) (k : ℕ) : Bd (fun x => g x ^ k) := by
  obtain ⟨C, d, h⟩ := hg
  refine ⟨C ^ k, d * k, fun x => ?_⟩
  calc g x ^ k ≤ (C * (volume x + 1) ^ d) ^ k := Nat.pow_le_pow_left (h x) k
    _ = C ^ k * (volume x + 1) ^ (d * k) := by rw [mul_pow, pow_mul]

theorem comp {f : α → β} {g : β → ℕ} (hf : Bd (fun x => volume (f x))) (hg : Bd g) :
    Bd (fun x => g (f x)) := by
  obtain ⟨C1, d1, h1⟩ := hf
  obtain ⟨C2, d2, h2⟩ := hg
  refine ⟨C2 * (C1 + 1) ^ d2, d1 * d2, fun x => ?_⟩
  have hp : 1 ≤ (volume x + 1) ^ d1 := Nat.one_le_pow _ _ (by omega)
  have e : volume (f x) + 1 ≤ (C1 + 1) * (volume x + 1) ^ d1 := by
    have := h1 x; nlinarith
  calc g (f x) ≤ C2 * (volume (f x) + 1) ^ d2 := h2 _
    _ ≤ C2 * ((C1 + 1) * (volume x + 1) ^ d1) ^ d2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
    _ = C2 * (C1 + 1) ^ d2 * (volume x + 1) ^ (d1 * d2) := by rw [mul_pow, ← pow_mul]; ring

end Bd

theorem length_le_volume {α : Type} [Coding α] (xs : List α) : xs.length ≤ volume xs := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [volume_cons, List.length_cons]; have := volume_pos a; omega

theorem volume_le_of_mem {α : Type} [Coding α] {xs : List α} {a : α} (h : a ∈ xs) :
    volume a ≤ volume xs := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    simp only [volume_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; omega
    · have := ih h; omega

/-- A realizer with polynomially bounded time and output volume. -/
structure PR {α β : Type} [Coding α] [Coding β] (f : α → β) where
  R : Realizer f
  time : Bd R.time
  vol : Bd (fun x => volume (f x))

namespace PR
variable {α β γ δ : Type} [Coding α] [Coding β] [Coding γ] [Coding δ]

def congr {f f' : α → β} (P : PR f) (h : ∀ x, f x = f' x) : PR f' where
  R := P.R.congr h
  time := P.time
  vol := P.vol.mono (fun x => by rw [h x])

def id : PR (fun x : α => x) where
  R := Realizer.id
  time := (Bd.add Bd.vol (Bd.const 2)).mono (fun x => (Realizer.time_id x).le)
  vol := Bd.vol

def fst : PR (fun x : α × β => x.1) where
  R := Realizer.fst
  time := (Bd.add Bd.vol (Bd.const 2)).mono (fun x => (Realizer.time_fst x).le)
  vol := Bd.vol.mono (fun x => by rw [volume_prod]; omega)

def snd : PR (fun x : α × β => x.2) where
  R := Realizer.snd
  time := (Bd.add Bd.vol (Bd.const 2)).mono (fun x => (Realizer.time_snd x).le)
  vol := Bd.vol.mono (fun x => by rw [volume_prod]; omega)

def comp {f : α → β} {g : β → γ} (P : PR f) (Q : PR g) : PR (fun x => g (f x)) where
  R := (P.R.comp Q.R).congr (fun _ => rfl)
  time := (Bd.add (Bd.add P.time (Bd.comp P.vol Q.time))
      (Bd.mul (Bd.const 10) (Bd.add P.vol (Bd.const 1)))).mono
      (fun x => (Realizer.time_comp P.R Q.R x).le)
  vol := Bd.comp (g := fun y => volume (g y)) P.vol Q.vol

def pair {f : α → β} {g : α → γ} (P : PR f) (Q : PR g) : PR (fun x => (f x, g x)) where
  R := P.R.pair Q.R
  time := (Bd.add (Bd.add P.time Q.time)
      (Bd.mul (Bd.const 20) (Bd.add (Bd.add (Bd.add Bd.vol P.vol) Q.vol) (Bd.const 1)))).mono
      (fun x => (Realizer.time_pair P.R Q.R x).le)
  vol := (Bd.add (Bd.add P.vol Q.vol) (Bd.const 1)).mono (fun x => (volume_pair _ _).le)

def const (b : β) : PR (fun _ : α => b) where
  R := Realizer.constant b
  time := (Bd.mul (Bd.const (2 * volume b + 1))
      (Bd.add (Bd.mul (Bd.const 20) Bd.vol) (Bd.const (50 * volume b + 50)))).mono
      (fun x => le_of_eq (by change (2*volume b+1)*(20*volume x+50*volume b+50) = _; ring))
  vol := Bd.const _

def choose {f g : α → β} (A : PR f) (B : PR g) :
    PR (fun x : Bool × α => if x.1 then f x.2 else g x.2) where
  R := A.R.choose B.R
  time := (Bd.add (Bd.add ((snd (α := Bool) (β := α)).comp A).time
      ((snd (α := Bool) (β := α)).comp B).time)
      (Bd.mul (Bd.const 30) (Bd.add (Bd.add (Bd.add Bd.vol
        (Bd.comp (snd (α := Bool) (β := α)).vol A.vol))
        (Bd.comp (snd (α := Bool) (β := α)).vol B.vol)) (Bd.const 1)))).mono
      (fun x => (Realizer.time_choose A.R B.R x).le)
  vol := (Bd.add (Bd.comp (snd (α := Bool) (β := α)).vol A.vol)
      (Bd.comp (snd (α := Bool) (β := α)).vol B.vol)).mono
      (fun x => by obtain ⟨b, a⟩ := x; cases b <;> simp)

def ite {p : α → Bool} {f g : α → β} (P : PR p) (A : PR f) (B : PR g) :
    PR (fun x => if p x then f x else g x) :=
  ((P.pair id).comp (choose A B)).congr (fun _ => rfl)

def cons : PR (fun x : α × List α => x.1 :: x.2) where
  R := Realizer.cons
  time := (Bd.add Bd.vol (Bd.const 2)).mono (fun x => (Realizer.time_reinterpret _ _ x).le)
  vol := Bd.vol.mono (fun x => by rw [volume_prod, volume_cons])

def nil : PR (fun _ : α => ([] : List β)) := const []

/-! ### Folds -/

theorem foldTime_bd {F : α × β → β} (R : Realizer F) (K T W : ℕ)
    (hgrow : ∀ a b, volume (F (a, b)) ≤ volume b + K * (volume a + 1))
    (htime : ∀ a b, volume a + volume b ≤ W → R.time (a, b) ≤ T) :
    ∀ (xs : List α) (b : β), volume b + (K + 1) * volume xs ≤ W →
      Realizer.foldTime R b xs ≤ xs.length * (T + 60 * W + 20) + 1 := by
  intro xs
  induction xs with
  | nil => intro b _; simp [Realizer.foldTime]
  | cons a xs ih =>
    intro b hb
    simp only [volume_cons] at hb
    have hg := hgrow a b
    have e : (K + 1) * (volume a + volume xs + 1) =
        K * (volume a + 1) + (K + 1) * volume xs + (volume a + 1) := by ring
    rw [e] at hb
    have h1 := ih (F (a, b)) (by omega)
    have h2 := htime a b (by omega)
    have hk : (K + 1) * volume xs ≥ volume xs := Nat.le_mul_of_pos_left _ (by omega)
    simp only [Realizer.foldTime, volume_cons, List.length_cons]
    have e2 : (xs.length + 1) * (T + 60 * W + 20) =
        xs.length * (T + 60 * W + 20) + (T + 60 * W + 20) := by ring
    rw [e2]
    omega

theorem fold_vol_le {F : α × β → β} (K : ℕ)
    (hgrow : ∀ a b, volume (F (a, b)) ≤ volume b + K * (volume a + 1)) :
    ∀ (xs : List α) (b : β),
      volume (xs.foldl (fun b a => F (a, b)) b) ≤ volume b + (K + 1) * volume xs := by
  intro xs
  induction xs with
  | nil => intro b; simp
  | cons a xs ih =>
    intro b
    rw [List.foldl_cons]
    have h1 := ih (F (a, b))
    have hg := hgrow a b
    simp only [volume_cons]
    have e : (K + 1) * (volume a + volume xs + 1) =
        K * (volume a + 1) + (K + 1) * volume xs + (volume a + 1) := by ring
    omega

def fold {F : α × β → β} (P : PR F) (K : ℕ)
    (hgrow : ∀ a b, volume (F (a, b)) ≤ volume b + K * (volume a + 1)) :
    PR (fun x : List α × β => x.1.foldl (fun b a => F (a, b)) x.2) where
  R := P.R.fold
  time := by
    obtain ⟨C, d, hC⟩ := P.time
    refine Bd.mono (h := fun x => 2 * volume x + 6 + (volume x * (C * ((K + 1) * volume x + 2) ^ d
      + 60 * ((K + 1) * volume x) + 20) + 1)) ?_ ?_
    · exact Bd.add (Bd.add (Bd.mul (Bd.const 2) Bd.vol) (Bd.const 6))
        (Bd.add (Bd.mul Bd.vol (Bd.add (Bd.add (Bd.mul (Bd.const C)
          (Bd.pow (Bd.add (Bd.mul (Bd.const (K+1)) Bd.vol) (Bd.const 2)) d))
          (Bd.mul (Bd.const 60) (Bd.mul (Bd.const (K+1)) Bd.vol))) (Bd.const 20))) (Bd.const 1))
    · intro x
      rw [Realizer.time_fold]
      have hft := foldTime_bd P.R K (C * ((K + 1) * volume x + 2) ^ d) ((K + 1) * volume x) hgrow
        (fun a b hab => (hC (a, b)).trans (by
          rw [volume_pair]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))) x.1 x.2
        (by rw [volume_prod]; nlinarith)
      have hl : x.1.length ≤ volume x := (length_le_volume x.1).trans (by rw [volume_prod]; omega)
      have := Nat.mul_le_mul_right (C * ((K + 1) * volume x + 2) ^ d
        + 60 * ((K + 1) * volume x) + 20) hl
      omega
  vol := (Bd.mul (Bd.const (K + 1)) Bd.vol).mono (fun x => by
    have := fold_vol_le K hgrow x.1 x.2
    rw [volume_prod]
    nlinarith)

/-! ### Iteration -/

theorem iterate_vol_le {f : α → α} (g : α → ℕ) (K : ℕ)
    (hgrow : ∀ s, volume (f s) ≤ volume s + K * (g s + 1)) (hinv : ∀ s, g (f s) = g s) :
    ∀ j s, volume (f^[j] s) ≤ volume s + j * (K * (g s + 1)) ∧ g (f^[j] s) = g s := by
  intro j
  induction j with
  | zero => intro s; simp
  | succ j ih =>
    intro s
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih (f s)
    rw [hinv] at h1 h2
    refine ⟨?_, h2⟩
    have := hgrow s
    rw [Nat.succ_mul]
    omega

def iterate {f : α → α} (P : PR f) (g : α → ℕ) (K : ℕ)
    (hgrow : ∀ s, volume (f s) ≤ volume s + K * (g s + 1)) (hinv : ∀ s, g (f s) = g s)
    (hg : ∀ s, g s ≤ volume s) :
    PR (fun x : ℕ × α => f^[x.1] x.2) where
  R := P.R.iterate
  time := by
    obtain ⟨C, d, hC⟩ := P.time
    refine Bd.mono (h := fun x => 10000 * (volume x + 1) *
      (C * (volume x + volume x * (K * (volume x + 1)) + 1) ^ d
        + (volume x + volume x * (K * (volume x + 1))) + volume x + 1)) ?_ ?_
    · exact Bd.mul (Bd.mul (Bd.const 10000) (Bd.add Bd.vol (Bd.const 1)))
        (Bd.add (Bd.add (Bd.add (Bd.mul (Bd.const C) (Bd.pow (Bd.add (Bd.add Bd.vol
          (Bd.mul Bd.vol (Bd.mul (Bd.const K) (Bd.add Bd.vol (Bd.const 1))))) (Bd.const 1)) d))
          (Bd.add Bd.vol (Bd.mul Bd.vol (Bd.mul (Bd.const K) (Bd.add Bd.vol (Bd.const 1))))))
          Bd.vol) (Bd.const 1))
    · intro x
      obtain ⟨m, a⟩ := x
      have hva : volume a ≤ volume (m, a) := by rw [volume_pair]; omega
      have hm : m ≤ volume (m, a) := by rw [volume_pair, volume_nat]; omega
      have hga := hg a
      have hV : ∀ j ≤ m, volume (f^[j] a) ≤ volume (m, a) + volume (m, a) * (K * (volume (m, a) + 1)) := by
        intro j hj
        have h1 := (iterate_vol_le g K hgrow hinv j a).1
        have h2 : j * (K * (g a + 1)) ≤ volume (m, a) * (K * (volume (m, a) + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
        omega
      have h := Realizer.time_iterate_le P.R m a
        (C * (volume (m, a) + volume (m, a) * (K * (volume (m, a) + 1)) + 1) ^ d)
        (volume (m, a) + volume (m, a) * (K * (volume (m, a) + 1)))
        (fun j hj => (hC _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by have := hV j (le_of_lt hj); omega) _))) hV
      refine h.trans ?_
      have : 10000 * (m + 1) ≤ 10000 * (volume (m, a) + 1) := by omega
      exact Nat.mul_le_mul this (by omega)
  vol := by
    refine Bd.mono (h := fun x => volume x + volume x * (K * (volume x + 1))) ?_ ?_
    · exact Bd.add Bd.vol (Bd.mul Bd.vol (Bd.mul (Bd.const K) (Bd.add Bd.vol (Bd.const 1))))
    · intro x
      obtain ⟨m, a⟩ := x
      have hva : volume a ≤ volume (m, a) := by rw [volume_pair]; omega
      have hm : m ≤ volume (m, a) := by rw [volume_pair, volume_nat]; omega
      have h1 := (iterate_vol_le g K hgrow hinv m a).1
      have h2 : m * (K * (g a + 1)) ≤ volume (m, a) * (K * (volume (m, a) + 1)) :=
        Nat.mul_le_mul hm (Nat.mul_le_mul_left _ (by have := hg a; omega))
      dsimp only
      omega

end PR

end MultiAccessLogspace.Halting.DX


