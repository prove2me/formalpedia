-- Prove2me | Definitions.hex_56.hex_a0.Def_ShiAuthentication_BA_PolyScan
-- name    : ShiAuthentication_BA_PolyScan
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:22:47.075309+00:00
-- url     : https://prove2.me/theorems/56a0de28-9dfa-5e2a-95c2-aee2fbd14f0a
-- title:
--   Scanning a prefix-free message code in polynomial time
-- statement:
--   A polynomial-time finite-state scanner that returns the length of the first complete `encMsg` code at the start of a bit string, or a value exceeding the string's length if there is none. It reads the string once from left to right, keeping a counter of pending subterms. The scanner is used to split concatenated message codes, for example the vector and the table of a forwarded packet.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, Theorem 4.6 (p. 21), proof p. 22 ("Checking signatures, constructing Γp, and finding a maximum matching require polynomial computation")

import Definitions.hex_c5.hex_5b.Def_ShiAuthentication_BA_PolyA

set_option autoImplicit false



namespace P3Scan
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableTidilyInPolyTime

def scan_δ1 (m : ℕ) (b : Bool) (q : ℕ) : ℕ :=
  if m = 0 then (if b = true then 2 else 1)
  else if m = 1 then (if b = true then 4 else 3)
  else if m = 2 then (if b = true then 11 else 5)
  else if m = 3 then 7
  else if m = 4 then (if b = true then (if q = 1 then 12 else 0) else 9)
  else (if b = true then 11 else 0)

def scan_δ2 (m : ℕ) (b : Bool) (q : ℕ) : ℕ :=
  if m = 7 then (if b = true then 8 else (if q = 1 then 12 else 0))
  else if m = 13 then (if b = true then 8 else 11)
  else if m = 8 then (if b = true then 7 else 13)
  else if m = 9 then (if b = true then 10 else 0)
  else if m = 14 then (if b = true then 10 else 11)
  else if m = 10 then (if b = true then 9 else 14)
  else m

def scan_δ (m : ℕ) (b : Bool) (q : ℕ) : ℕ :=
  if m ≤ 5 then scan_δ1 m b q else scan_δ2 m b q

def scan_qn (m : ℕ) (b : Bool) (q : ℕ) : ℕ :=
  if m = 4 ∧ b = true then q - 1
  else if m = 5 ∧ b = false then q + 1
  else if m = 7 ∧ b = false then q - 1
  else q

def scan_step (s : ℕ × ℕ × ℕ) (b : Bool) : ℕ × ℕ × ℕ :=
  (scan_δ s.1 b s.2.1, scan_qn s.1 b s.2.1, if s.1 = 12 then s.2.2 else s.2.2 + 1)

abbrev scan_E : ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

abbrev scan_I : (ℕ × Bool) × ℕ ↪ List Bool :=
  encPair (encPair encUnary encBool) encUnary

theorem scan_δ1_pt : ComputableTidilyInPolyTime (fun p : (ℕ × Bool) × ℕ => scan_δ1 p.1.1 p.1.2 p.2)
    scan_I encUnary := by
  unfold scan_δ1; fun_prop

theorem scan_δ2_pt : ComputableTidilyInPolyTime (fun p : (ℕ × Bool) × ℕ => scan_δ2 p.1.1 p.1.2 p.2)
    scan_I encUnary := by
  unfold scan_δ2; fun_prop

theorem scan_δ_pt : ComputableTidilyInPolyTime (fun p : (ℕ × Bool) × ℕ => scan_δ p.1.1 p.1.2 p.2)
    scan_I encUnary := by
  unfold scan_δ
  exact ite_decide (by fun_prop) scan_δ1_pt scan_δ2_pt

theorem scan_qn_pt : ComputableTidilyInPolyTime (fun p : (ℕ × Bool) × ℕ => scan_qn p.1.1 p.1.2 p.2)
    scan_I encUnary := by
  unfold scan_qn; fun_prop

@[fun_prop] theorem scan_δ_pt' {γ : Type} {enc : γ ↪ List Bool} {m : γ → ℕ} {b : γ → Bool} {q : γ → ℕ}
    (hm : ComputableTidilyInPolyTime m enc encUnary) (hb : ComputableTidilyInPolyTime b enc encBool)
    (hq : ComputableTidilyInPolyTime q enc encUnary) :
    ComputableTidilyInPolyTime (fun a => scan_δ (m a) (b a) (q a)) enc encUnary :=
  scan_δ_pt.comp ((hm.prod hb).prod hq)

@[fun_prop] theorem scan_qn_pt' {γ : Type} {enc : γ ↪ List Bool} {m : γ → ℕ} {b : γ → Bool} {q : γ → ℕ}
    (hm : ComputableTidilyInPolyTime m enc encUnary) (hb : ComputableTidilyInPolyTime b enc encBool)
    (hq : ComputableTidilyInPolyTime q enc encUnary) :
    ComputableTidilyInPolyTime (fun a => scan_qn (m a) (b a) (q a)) enc encUnary :=
  scan_qn_pt.comp ((hm.prod hb).prod hq)

theorem scan_step_pt : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × ℕ) × Bool => scan_step p.1 p.2)
    (encPair scan_E encBool) scan_E := by
  unfold scan_step
  fun_prop

def scan_run (w : List Bool) : ℕ × ℕ × ℕ := w.foldl scan_step (0, 1, 0)

def scan (w : List Bool) : ℕ := if (scan_run w).1 = 12 then (scan_run w).2.2 else w.length + 1

theorem scan_δ_le (m : ℕ) (b : Bool) (q : ℕ) : scan_δ m b q ≤ max m 14 := by
  unfold scan_δ scan_δ1 scan_δ2
  split_ifs <;> omega

theorem scan_qn_le (m : ℕ) (b : Bool) (q : ℕ) : scan_qn m b q ≤ q + 1 := by
  unfold scan_qn
  split_ifs <;> omega

theorem scan_E_len (s : ℕ × ℕ × ℕ) : (scan_E s).length = 2 * s.1 + 1 + (2 * s.2.1 + 1) + s.2.2 := by
  simp [encPair_apply, length_frame]; omega

theorem scan_growth (s : ℕ × ℕ × ℕ) (b : Bool) :
    (scan_E (scan_step s b)).length ≤ (scan_E s).length + 40 := by
  rw [scan_E_len, scan_E_len]
  have h1 := scan_δ_le s.1 b s.2.1
  have h2 := scan_qn_le s.1 b s.2.1
  simp only [scan_step]
  split_ifs <;> omega

theorem scan_run_pt : ComputableTidilyInPolyTime scan_run encBits scan_E := by
  unfold scan_run
  exact foldl_of_bounded_growth (encA := encBool) (encL := encBits) (id' (encIn := encBits))
    (const (0, 1, 0)) scan_step_pt scan_growth

theorem scan_pt : ComputableTidilyInPolyTime scan encBits encUnary := by
  unfold scan
  have := scan_run_pt
  fun_prop

open ShiAuthentication.BA (Msg)

abbrev pr (ds : List Bool) : List Bool := ds.flatMap (fun d => [true, d])

theorem scan_encNat (k : ℕ) : ShiAuthentication.BA.encNat k = pr (Nat.bits k) ++ [false] := rfl

def NormD (ds : List Bool) : Prop := ds = [] ∨ ds.getLast? = some true

theorem scan_normD_bits (k : ℕ) : NormD (Nat.bits k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · left; simp
      · rw [Nat.bit0_bits m (by omega)]
        rcases ih m (by omega) with h | h
        · exfalso
          have : m = 0 := Turing.MultiTapeTM.encNat.injective (by simp [h])
          omega
        · right
          cases hb : Nat.bits m with
          | nil => rw [hb] at h; simp at h
          | cons a l => rw [hb] at h; simp [List.getLast?_cons] at h ⊢; exact h
    · rw [Nat.bit1_bits]
      rcases ih m (by omega) with h | h
      · rw [h]; right; simp
      · right
        cases hb : Nat.bits m with
        | nil => simp
        | cons a l => rw [hb] at h; simp [List.getLast?_cons] at h ⊢; exact h

theorem scan_bits_of_normD (ds : List Bool) (h : NormD ds) : ∃ k, Nat.bits k = ds := by
  induction ds with
  | nil => exact ⟨0, by simp⟩
  | cons d ds ih =>
    cases ds with
    | nil =>
      rcases h with h | h
      · simp at h
      · simp at h; subst h; exact ⟨1, Nat.one_bits⟩
    | cons e es =>
      have h' : NormD (e :: es) := by
        rcases h with h | h
        · simp at h
        · right; simpa [List.getLast?_cons_cons] using h
      obtain ⟨k, hk⟩ := ih h'
      have hk0 : k ≠ 0 := by
        rintro rfl; simp at hk
      refine ⟨Nat.bit d k, ?_⟩
      rw [Nat.bits_append_bit k d (fun h0 => absurd h0 hk0), hk]

def Terms (q : ℕ) (u : List Bool) : Prop :=
  ∃ ms : List Msg, ms.length = q ∧ u = ms.flatMap ShiAuthentication.BA.encMsg

section steps
variable (q p : ℕ)
theorem st0 (b : Bool) : scan_step (0, q, p) b = (if b then 2 else 1, q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ1, scan_qn]
theorem st1 (b : Bool) : scan_step (1, q, p) b = (if b then 4 else 3, q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ1, scan_qn]
theorem st2 (b : Bool) : scan_step (2, q, p) b = (if b then 11 else 5, q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ1, scan_qn]
theorem st3 (b : Bool) : scan_step (3, q, p) b = (7, q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ1, scan_qn]
theorem st4 (b : Bool) : scan_step (4, q, p) b =
    (if b then (if q = 1 then 12 else 0) else 9, if b then q - 1 else q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ1, scan_qn]
theorem st5 (b : Bool) : scan_step (5, q, p) b = (if b then 11 else 0, if b then q else q + 1, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ1, scan_qn]
theorem st7 (b : Bool) : scan_step (7, q, p) b =
    (if b then 8 else (if q = 1 then 12 else 0), if b then q else q - 1, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ2, scan_qn]
theorem st13 (b : Bool) : scan_step (13, q, p) b = (if b then 8 else 11, q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ2, scan_qn]
theorem st8 (b : Bool) : scan_step (8, q, p) b = (if b then 7 else 13, q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ2, scan_qn]
theorem st9 (b : Bool) : scan_step (9, q, p) b = (if b then 10 else 0, q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ2, scan_qn]
theorem st14 (b : Bool) : scan_step (14, q, p) b = (if b then 10 else 11, q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ2, scan_qn]
theorem st10 (b : Bool) : scan_step (10, q, p) b = (if b then 9 else 14, q, p + 1) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ2, scan_qn]
theorem st12 (b : Bool) : scan_step (12, q, p) b = (12, q, p) := by
  cases b <;> simp [scan_step, scan_δ, scan_δ2, scan_qn]
end steps

theorem fold12 (l : List Bool) (q p : ℕ) : l.foldl scan_step (12, q, p) = (12, q, p) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, st12, ih]

def lastF (m0 : ℕ) (ds : List Bool) (a b : ℕ) : ℕ := ds.foldl (fun _ d => if d then a else b) m0

theorem lastF_eq (ds : List Bool) (m0 a b : ℕ) :
    lastF m0 ds a b = (ds.getLast?.map (fun d => if d then a else b)).getD m0 := by
  induction ds generalizing m0 with
  | nil => rfl
  | cons d ds ih =>
    simp only [lastF, List.foldl_cons] at ih ⊢
    rw [ih]
    cases h : ds.getLast? <;> simp [List.getLast?_cons, h]

theorem natA (ds : List Bool) (m0 q p : ℕ) (hm : m0 = 7 ∨ m0 = 13) :
    (pr ds).foldl scan_step (m0, q, p) = (lastF m0 ds 7 13, q, p + 2 * ds.length) := by
  induction ds generalizing m0 p with
  | nil => simp [lastF]
  | cons d ds ih =>
    have h1 : scan_step (m0, q, p) true = (8, q, p + 1) := by
      rcases hm with rfl | rfl
      · rw [st7]; rfl
      · rw [st13]; rfl
    simp only [pr, List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons] at ih ⊢
    rw [h1, st8, ih _ _ (by cases d <;> simp)]
    simp [lastF, List.foldl_cons]; omega

theorem natB (ds : List Bool) (m0 q p : ℕ) (hm : m0 = 9 ∨ m0 = 14) :
    (pr ds).foldl scan_step (m0, q, p) = (lastF m0 ds 9 14, q, p + 2 * ds.length) := by
  induction ds generalizing m0 p with
  | nil => simp [lastF]
  | cons d ds ih =>
    have h1 : scan_step (m0, q, p) true = (10, q, p + 1) := by
      rcases hm with rfl | rfl
      · rw [st9]; rfl
      · rw [st14]; rfl
    simp only [pr, List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons] at ih ⊢
    rw [h1, st10, ih _ _ (by cases d <;> simp)]
    simp [lastF, List.foldl_cons]; omega

theorem lastF_bits (k a b : ℕ) : lastF a (Nat.bits k) a b = a := by
  rw [lastF_eq]
  rcases scan_normD_bits k with h | h <;> simp [h]

theorem runMsg (m : Msg) : ∀ q p, 1 ≤ q →
    (ShiAuthentication.BA.encMsg m).foldl scan_step (0, q, p) =
      (if q = 1 then 12 else 0, q - 1, p + (ShiAuthentication.BA.encMsg m).length) := by
  induction m with
  | num k =>
    intro q p hq
    have e : ShiAuthentication.BA.encMsg (.num k) =
        false :: false :: false :: (pr (Nat.bits k) ++ [false]) := rfl
    rw [e]
    simp only [List.foldl_cons, List.foldl_append, st0, st1, st3, Bool.false_eq_true, ite_false]
    rw [natA _ _ _ _ (Or.inl rfl), lastF_bits]
    simp [st7]; omega
  | key k =>
    intro q p hq
    have e : ShiAuthentication.BA.encMsg (.key k) =
        false :: false :: true :: (pr (Nat.bits k) ++ [false]) := rfl
    rw [e]
    simp only [List.foldl_cons, List.foldl_append, st0, st1, st3, Bool.false_eq_true, ite_false]
    rw [natA _ _ _ _ (Or.inl rfl), lastF_bits]
    simp [st7]; omega
  | sig k m ih =>
    intro q p hq
    have e : ShiAuthentication.BA.encMsg (.sig k m) =
        false :: true :: false :: (pr (Nat.bits k) ++ [false]) ++ ShiAuthentication.BA.encMsg m := rfl
    rw [e]
    simp only [List.foldl_cons, List.foldl_append, List.cons_append, st0, st1, st4,
      Bool.false_eq_true, ite_false, ite_true]
    rw [natB _ _ _ _ (Or.inl rfl), lastF_bits]
    simp only [List.foldl_cons, List.foldl_nil, st9, Bool.false_eq_true, ite_false]
    rw [ih q _ hq]
    simp; omega
  | nil =>
    intro q p hq
    have e : ShiAuthentication.BA.encMsg .nil = [false, true, true] := rfl
    rw [e]
    simp [st0, st1, st4]
  | cons a b iha ihb =>
    intro q p hq
    have e : ShiAuthentication.BA.encMsg (.cons a b) =
        true :: false :: false :: (ShiAuthentication.BA.encMsg a ++ ShiAuthentication.BA.encMsg b) := rfl
    rw [e]
    simp only [List.foldl_cons, List.foldl_append, st0, st2, st5, Bool.false_eq_true, ite_false,
      ite_true]
    rw [iha (q + 1) _ (by omega)]
    simp only [show q + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel]
    rw [ihb q _ hq]
    simp; omega

theorem scan_spec1 (m : Msg) (rest : List Bool) :
    scan (ShiAuthentication.BA.encMsg m ++ rest) = (ShiAuthentication.BA.encMsg m).length := by
  unfold scan scan_run
  rw [List.foldl_append, runMsg m 1 0 le_rfl]
  simp [fold12]

def R7 (q : ℕ) (u : List Bool) : Prop := ∃ ds v, NormD ds ∧ Terms (q - 1) v ∧ u = pr ds ++ false :: v
def R13 (q : ℕ) (u : List Bool) : Prop :=
  ∃ ds v, ds.getLast? = some true ∧ Terms (q - 1) v ∧ u = pr ds ++ false :: v
def R8 (q : ℕ) (u : List Bool) : Prop := ∃ d u', u = d :: u' ∧ (if d then R7 q u' else R13 q u')
def R9 (q : ℕ) (u : List Bool) : Prop := ∃ ds v, NormD ds ∧ Terms q v ∧ u = pr ds ++ false :: v
def R14 (q : ℕ) (u : List Bool) : Prop :=
  ∃ ds v, ds.getLast? = some true ∧ Terms q v ∧ u = pr ds ++ false :: v
def R10 (q : ℕ) (u : List Bool) : Prop := ∃ d u', u = d :: u' ∧ (if d then R9 q u' else R14 q u')

def RM (m q : ℕ) (u : List Bool) : Prop :=
  match m with
  | 0 => Terms q u
  | 1 => Terms q (false :: u)
  | 2 => Terms q (true :: u)
  | 3 => Terms q (false :: false :: u)
  | 4 => Terms q (false :: true :: u)
  | 5 => Terms q (true :: false :: u)
  | 7 => R7 q u
  | 8 => R8 q u
  | 9 => R9 q u
  | 10 => R10 q u
  | 13 => R13 q u
  | 14 => R14 q u
  | _ => False

def Valid (m : ℕ) : Prop := m ≤ 5 ∨ (7 ≤ m ∧ m ≤ 10) ∨ m = 13 ∨ m = 14

theorem terms_zero : Terms 0 [] := ⟨[], rfl, rfl⟩

theorem terms_cons {q : ℕ} {u : List Bool} (h : Terms q u) (m : Msg) :
    Terms (q + 1) (ShiAuthentication.BA.encMsg m ++ u) := by
  obtain ⟨ms, hl, rfl⟩ := h
  exact ⟨m :: ms, by simp [hl], by simp⟩

theorem terms_pred {q : ℕ} {u : List Bool} (hq : 1 ≤ q) (h : Terms (q - 1) u) (m : Msg) :
    Terms q (ShiAuthentication.BA.encMsg m ++ u) := by
  have := terms_cons h m
  rwa [Nat.sub_add_cancel hq] at this

theorem normD_cons_true (ds : List Bool) (h : NormD ds) : (true :: ds).getLast? = some true := by
  rcases h with rfl | h
  · rfl
  · cases ds with
    | nil => rfl
    | cons e es => simpa [List.getLast?_cons_cons] using h

theorem last_cons (d : Bool) (ds : List Bool) (h : ds.getLast? = some true) :
    (d :: ds).getLast? = some true := by
  cases ds with
  | nil => simp at h
  | cons e es => simpa [List.getLast?_cons_cons] using h

theorem r8_to_r13 {q : ℕ} {u : List Bool} (h : R8 q u) : R13 q (true :: u) := by
  obtain ⟨d, u', rfl, h⟩ := h
  cases d with
  | true =>
    simp only [ite_true] at h
    obtain ⟨ds, v, hn, hv, rfl⟩ := h
    exact ⟨true :: ds, v, normD_cons_true ds hn, hv, by simp [pr]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨ds, v, hn, hv, rfl⟩ := h
    exact ⟨false :: ds, v, last_cons _ _ hn, hv, by simp [pr]⟩

theorem r8_to_r7 {q : ℕ} {u : List Bool} (h : R8 q u) : R7 q (true :: u) := by
  obtain ⟨ds, v, hl, hv, he⟩ := r8_to_r13 h
  exact ⟨ds, v, Or.inr hl, hv, he⟩

theorem r10_to_r14 {q : ℕ} {u : List Bool} (h : R10 q u) : R14 q (true :: u) := by
  obtain ⟨d, u', rfl, h⟩ := h
  cases d with
  | true =>
    simp only [ite_true] at h
    obtain ⟨ds, v, hn, hv, rfl⟩ := h
    exact ⟨true :: ds, v, normD_cons_true ds hn, hv, by simp [pr]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨ds, v, hn, hv, rfl⟩ := h
    exact ⟨false :: ds, v, last_cons _ _ hn, hv, by simp [pr]⟩

theorem r10_to_r9 {q : ℕ} {u : List Bool} (h : R10 q u) : R9 q (true :: u) := by
  obtain ⟨ds, v, hl, hv, he⟩ := r10_to_r14 h
  exact ⟨ds, v, Or.inr hl, hv, he⟩

theorem semNK {q : ℕ} {u : List Bool} (b : Bool) (hq : 1 ≤ q) (h : R7 q u) :
    Terms q (false :: false :: b :: u) := by
  obtain ⟨ds, v, hn, hv, rfl⟩ := h
  obtain ⟨k, rfl⟩ := scan_bits_of_normD ds hn
  have := terms_pred hq hv (if b then Msg.key k else Msg.num k)
  cases b <;> simpa [ShiAuthentication.BA.encMsg, scan_encNat] using this

theorem semSig {q : ℕ} {u : List Bool} (hq : 1 ≤ q) (h : R9 q u) :
    Terms q (false :: true :: false :: u) := by
  obtain ⟨ds, v, hn, ⟨ms, hl, rfl⟩, rfl⟩ := h
  obtain ⟨k, rfl⟩ := scan_bits_of_normD ds hn
  cases ms with
  | nil => simp at hl; omega
  | cons m ms =>
    refine ⟨Msg.sig k m :: ms, by simpa using hl, ?_⟩
    simp [ShiAuthentication.BA.encMsg, scan_encNat]

theorem semNil {q : ℕ} {u : List Bool} (hq : 1 ≤ q) (h : Terms (q - 1) u) :
    Terms q (false :: true :: true :: u) := by
  simpa [ShiAuthentication.BA.encMsg] using terms_pred hq h Msg.nil

theorem semCons {q : ℕ} {u : List Bool} (hq : 1 ≤ q) (h : Terms (q + 1) u) :
    Terms q (true :: false :: false :: u) := by
  obtain ⟨ms, hl, rfl⟩ := h
  rcases ms with _ | ⟨a, _ | ⟨b, ms⟩⟩
  · simp at hl
  · simp at hl; omega
  · exact ⟨Msg.cons a b :: ms, by simp at hl ⊢; omega, by simp [ShiAuthentication.BA.encMsg]⟩

theorem dec7 {q : ℕ} {u : List Bool} (h : Terms (q - 1) u) : R7 q (false :: u) :=
  ⟨[], u, Or.inl rfl, h, rfl⟩

theorem dec9 {q : ℕ} {u : List Bool} (h : Terms q u) : R9 q (false :: u) :=
  ⟨[], u, Or.inl rfl, h, rfl⟩

theorem stepA (m q p : ℕ) (b : Bool) (hm : Valid m) (hq : 1 ≤ q) :
    (scan_step (m, q, p) b).2.2 = p + 1 ∧
    ((scan_step (m, q, p) b).1 = 12 → RM m q [b]) ∧
    (Valid (scan_step (m, q, p) b).1 → 1 ≤ (scan_step (m, q, p) b).2.1 ∧
      ∀ u, RM (scan_step (m, q, p) b).1 (scan_step (m, q, p) b).2.1 u → RM m q (b :: u)) := by
  rcases hm with hm | ⟨h1, h2⟩ | rfl | rfl
  · interval_cases m <;> cases b <;>
      simp only [st0, st1, st2, st3, st4, st5, Bool.false_eq_true, ite_true, ite_false] <;>
      (try split_ifs) <;> simp_all [Valid, RM] <;>
      first
        | exact fun u h => semNK _ hq h
        | exact fun u h => semSig hq h
        | exact semNil hq terms_zero
        | exact semNil (q := 1) le_rfl terms_zero
        | exact fun u h => semNil hq h
        | exact ⟨by omega, fun u h => semNil hq h⟩
        | exact fun u h => semCons hq h
        | skip
  · interval_cases m <;> cases b <;>
      simp only [st7, st8, st9, st10, Bool.false_eq_true, ite_true, ite_false] <;>
      (try split_ifs) <;> simp_all [Valid, RM] <;>
      first
        | exact fun u h => r8_to_r7 h
        | exact dec7 terms_zero
        | exact ⟨by omega, fun u h => dec7 h⟩
        | exact fun u h => ⟨true, u, rfl, by simpa using h⟩
        | exact fun u h => ⟨false, u, rfl, by simpa using h⟩
        | exact fun u h => r10_to_r9 h
        | exact fun u h => dec9 h
        | skip
  · cases b <;> simp only [st13, Bool.false_eq_true, ite_true, ite_false] <;> simp_all [Valid, RM] <;>
      exact fun u h => r8_to_r13 h
  · cases b <;> simp only [st14, Bool.false_eq_true, ite_true, ite_false] <;> simp_all [Valid, RM] <;>
      exact fun u h => r10_to_r14 h

theorem stuck (l : List Bool) (m q p : ℕ) (hm : ¬ Valid m) (h12 : m ≠ 12) :
    (l.foldl scan_step (m, q, p)).1 = m := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons]
    have : scan_step (m, q, p) b = (m, q, p + 1) := by
      simp only [Valid, not_or, not_and, not_le] at hm
      simp only [scan_step, scan_δ, scan_δ2, scan_qn]
      split_ifs <;> first | omega | rfl
    rw [this, ih]

theorem sound (w : List Bool) : ∀ m q p, Valid m → 1 ≤ q →
    (w.foldl scan_step (m, q, p)).1 = 12 →
    p < (w.foldl scan_step (m, q, p)).2.2 ∧
      RM m q (w.take ((w.foldl scan_step (m, q, p)).2.2 - p)) := by
  induction w with
  | nil =>
    intro m q p hm _ h
    simp only [List.foldl_nil] at h; subst h
    simp [Valid] at hm
  | cons b w ih =>
    intro m q p hm hq h
    obtain ⟨hp, hA, hB⟩ := stepA m q p b hm hq
    rw [List.foldl_cons] at h ⊢
    rcases hs : scan_step (m, q, p) b with ⟨m', q', p'⟩
    rw [hs] at h hp hA hB
    obtain rfl : p' = p + 1 := hp
    by_cases h12 : m' = 12
    · subst h12
      rw [fold12]
      refine ⟨by simp, ?_⟩
      simpa using hA rfl
    · by_cases hv : Valid m'
      · obtain ⟨hq', hBu⟩ := hB hv
        obtain ⟨hlt, hR⟩ := ih m' q' (p + 1) hv hq' h
        refine ⟨by omega, ?_⟩
        have e : (w.foldl scan_step (m', q', p + 1)).2.2 - p =
            ((w.foldl scan_step (m', q', p + 1)).2.2 - (p + 1)) + 1 := by omega
        rw [e, List.take_succ_cons]
        exact hBu _ hR
      · exfalso
        exact h12 ((stuck w m' q' (p + 1) hv h12).symm.trans h)

theorem scan_spec2 (w : List Bool) (h : scan w ≤ w.length) :
    ∃ m : Msg, w.take (scan w) = ShiAuthentication.BA.encMsg m := by
  unfold scan at h ⊢
  split_ifs at h ⊢ with h12
  · obtain ⟨_, hR⟩ := sound w 0 1 0 (by simp [Valid]) le_rfl h12
    obtain ⟨ms, hl, he⟩ := hR
    match ms, hl with
    | [m], _ => exact ⟨m, by simpa [scan_run] using he⟩
  · omega
end P3Scan

namespace ShiAuthentication.BA.Poly

open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBits)

theorem scan_exists : ∃ sc : List Bool → ℕ, ScanSpec sc ∧
    ComputableTidilyInPolyTime sc encBits Turing.MultiTapeTM.encUnary :=
  ⟨P3Scan.scan, ⟨P3Scan.scan_spec1, P3Scan.scan_spec2⟩, P3Scan.scan_pt⟩

end ShiAuthentication.BA.Poly


