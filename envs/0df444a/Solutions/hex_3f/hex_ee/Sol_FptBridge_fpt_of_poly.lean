-- Prove2me | solution 1 for FptBridge.fpt_of_poly
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-27T13:56:00.503299+00:00
-- url     : https://prove2.me/submissions/04c7def2-b6fe-405e-9888-6798cac18864

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

/-!
This file is assembled from the modules
  P2M.Fpt.Bridge
  P2M.Fpt.Words
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.Fpt.Bridge ====================

section

/-!
# From polynomial-time programs on padded inputs to FPT machines

The published module `Definitions.Def_QuantumMaxCutFiniteNumericRuntime` contains a library of
Boolean-stack machines (`OAI.MetricKMedian.Binary.Machine`) with polynomial-time programs
(`PolyProgram`), sequential composition (`Compose.run`) and a loop whose number of passes is
arbitrary (`PolyProgram.run_loop`). This file derives the one statement that the machine
statements of an FPT algorithm need:

> if `F` is polynomial-time on inputs padded with `2 ^ κ` unary symbols, and the parameter `κ`
> is polynomial-time computable, then one machine computes `a ↦ F (a, 1^(2^κ a))` within
> `C * 2 ^ (C * κ a) * (|a| + 1) ^ C` steps.

The padding is produced by a loop that doubles a unary word `κ` times. After this file an FPT
machine statement is a statement about a function being polynomial-time in the padded length,
for which the library's `Automatic.Poly` calculus (`fun_prop`) applies.
-/

namespace FptBridgeImpl

open OAI.MetricKMedian.Binary Turing

/-! ## Bounds of the form `C * 2 ^ (C * k) * (L + 1) ^ C` -/

/-- The bound `C * 2 ^ (C * k) * (L + 1) ^ C`. -/
def fptBound (C k L : ℕ) : ℕ := C * 2 ^ (C * k) * (L + 1) ^ C

theorem fptBound_factor_mono {C D : ℕ} (h : C ≤ D) (k L : ℕ) :
    2 ^ (C * k) * (L + 1) ^ C ≤ 2 ^ (D * k) * (L + 1) ^ D :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right k h))
    (Nat.pow_le_pow_right (by omega) h)

/-- Every polynomial is bounded by `c * (x + 1) ^ c` for some `c`. -/
theorem poly_bound (p : Polynomial ℕ) : ∃ c : ℕ, ∀ x : ℕ, p.eval x ≤ c * (x + 1) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨c, hc⟩ := hp
      obtain ⟨d, hd⟩ := hq
      refine ⟨c + d, fun x => ?_⟩
      rw [Polynomial.eval_add]
      have h1 : c * (x + 1) ^ c ≤ c * (x + 1) ^ (c + d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : d * (x + 1) ^ d ≤ d * (x + 1) ^ (c + d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      calc p.eval x + q.eval x ≤ c * (x + 1) ^ (c + d) + d * (x + 1) ^ (c + d) :=
            Nat.add_le_add ((hc x).trans h1) ((hd x).trans h2)
        _ = (c + d) * (x + 1) ^ (c + d) := by ring
  | monomial n a =>
      refine ⟨a + n, fun x => ?_⟩
      rw [Polynomial.eval_monomial]
      have h1 : x ^ n ≤ (x + 1) ^ (a + n) :=
        (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.mul_le_mul (by omega) h1

/-- `g` is bounded by `C * 2 ^ (C * κ) * (L + 1) ^ C` for one constant `C`. -/
def FptBounded {α : Type} (κ L : α → ℕ) (g : α → ℕ) : Prop :=
  ∃ C : ℕ, ∀ a, g a ≤ fptBound C (κ a) (L a)

namespace FptBounded
variable {α : Type} {κ L : α → ℕ} {g h : α → ℕ}

theorem mono (hg : FptBounded κ L g) (hh : ∀ a, h a ≤ g a) : FptBounded κ L h := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun a => (hh a).trans (hC a)⟩

theorem const (c : ℕ) : FptBounded κ L (fun _ => c) := by
  refine ⟨c, fun a => ?_⟩
  unfold fptBound
  have h1 : 1 ≤ 2 ^ (c * κ a) := Nat.one_le_two_pow
  have h2 : 1 ≤ (L a + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  calc c = c * 1 * 1 := by ring
    _ ≤ c * 2 ^ (c * κ a) * (L a + 1) ^ c := Nat.mul_le_mul (Nat.mul_le_mul_left c h1) h2

theorem add (hg : FptBounded κ L g) (hh : FptBounded κ L h) :
    FptBounded κ L (fun a => g a + h a) := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨D, hD⟩ := hh
  refine ⟨C + D, fun a => ?_⟩
  have h1 := fptBound_factor_mono (Nat.le_add_right C D) (κ a) (L a)
  have h2 := fptBound_factor_mono (Nat.le_add_left D C) (κ a) (L a)
  have hC' := hC a
  have hD' := hD a
  unfold fptBound at hC' hD' ⊢
  calc g a + h a ≤ C * (2 ^ (C * κ a) * (L a + 1) ^ C) + D * (2 ^ (D * κ a) * (L a + 1) ^ D) := by
        rw [← mul_assoc, ← mul_assoc]; exact Nat.add_le_add hC' hD'
    _ ≤ C * (2 ^ ((C + D) * κ a) * (L a + 1) ^ (C + D)) +
          D * (2 ^ ((C + D) * κ a) * (L a + 1) ^ (C + D)) :=
        Nat.add_le_add (Nat.mul_le_mul_left C h1) (Nat.mul_le_mul_left D h2)
    _ = (C + D) * 2 ^ ((C + D) * κ a) * (L a + 1) ^ (C + D) := by ring

theorem mul (hg : FptBounded κ L g) (hh : FptBounded κ L h) :
    FptBounded κ L (fun a => g a * h a) := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨D, hD⟩ := hh
  refine ⟨C * D + C + D, fun a => ?_⟩
  refine (Nat.mul_le_mul (hC a) (hD a)).trans ?_
  unfold fptBound
  calc C * 2 ^ (C * κ a) * (L a + 1) ^ C * (D * 2 ^ (D * κ a) * (L a + 1) ^ D)
      = (C * D) * (2 ^ ((C + D) * κ a) * (L a + 1) ^ (C + D)) := by
        rw [add_mul, pow_add, pow_add]; ring
    _ ≤ (C * D + C + D) *
          (2 ^ ((C * D + C + D) * κ a) * (L a + 1) ^ (C * D + C + D)) :=
        Nat.mul_le_mul (by omega) (fptBound_factor_mono (by omega) (κ a) (L a))
    _ = (C * D + C + D) * 2 ^ ((C * D + C + D) * κ a) * (L a + 1) ^ (C * D + C + D) := by
        ring

theorem pow (hg : FptBounded κ L g) (d : ℕ) : FptBounded κ L (fun a => g a ^ d) := by
  induction d with
  | zero => exact (const 1).mono (fun a => by simp)
  | succ d ih => exact (ih.mul hg).mono (fun a => (pow_succ (g a) d).le)

/-- A polynomial of an FPT-bounded quantity is FPT-bounded. -/
theorem polyEval (hg : FptBounded κ L g) (p : Polynomial ℕ) :
    FptBounded κ L (fun a => p.eval (g a)) := by
  obtain ⟨c, hc⟩ := poly_bound p
  exact ((const c).mul ((hg.add (const 1)).pow c)).mono (fun a => hc (g a))

theorem len : FptBounded κ L L := by
  refine ⟨1, fun a => ?_⟩
  unfold fptBound
  have h1 : 1 ≤ 2 ^ (1 * κ a) := Nat.one_le_two_pow
  calc L a ≤ 1 * 1 * (L a + 1) := by omega
    _ ≤ 1 * 2 ^ (1 * κ a) * (L a + 1) ^ 1 := by
        rw [pow_one]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1 h1)

theorem twoPow : FptBounded κ L (fun a => 2 ^ κ a) := by
  refine ⟨1, fun a => ?_⟩
  unfold fptBound
  simp only [one_mul, pow_one]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem param : FptBounded κ L κ := twoPow.mono (fun _ => Nat.lt_two_pow_self.le)

end FptBounded

/-! ## Unary padding -/

/-- Unary words: lists of `Unit`, one bit per element. -/
abbrev eU : List Unit → List Bool := encodeList (fun _ : Unit => ([] : List Bool))

theorem eU_length (p : List Unit) : (eU p).length = p.length := by
  induction p with
  | nil => rfl
  | cons u p ih =>
      have h := EncodedList.cons_length (fun _ : Unit => ([] : List Bool)) u p
      have ih' : (encodeList (fun _ : Unit => ([] : List Bool)) p).length = p.length := ih
      show (encodeList (fun _ : Unit => ([] : List Bool)) (u :: p)).length = (u :: p).length
      rw [h, ih', List.length_cons, List.length_nil]
      omega

/-- Doubling a unary word `j` times. -/
def padList : ℕ → List Unit → List Unit
  | 0, p => p
  | j + 1, p => padList j (p ++ p)

theorem padList_length : ∀ (j : ℕ) (p : List Unit), (padList j p).length = 2 ^ j * p.length
  | 0, p => by simp [padList]
  | j + 1, p => by rw [padList, padList_length j, List.length_append, pow_succ]; ring

theorem padList_eq (j : ℕ) : padList j [()] = List.replicate (2 ^ j) () := by
  rw [List.eq_replicate_iff]
  exact ⟨by simp [padList_length], fun _ _ => Subsingleton.elim _ _⟩

section Pad
variable {α : Type} (ea : α → List Bool)

/-- The state of the padding loop: the input, a counter, and the unary word built so far. -/
abbrev encState : (α × ℕ) × List Unit → List Bool := encodePair (encodePair ea Nat.bits) eU

/-- A padded input. -/
abbrev encPadded : α × List Unit → List Bool := encodePair ea eU

/-- One pass of the padding loop: stop when the counter is zero, otherwise decrease the counter
and double the word. -/
def padStep (s : (α × ℕ) × List Unit) : (α × List Unit) ⊕ ((α × ℕ) × List Unit) :=
  if s.1.2 = 0 then .inl (s.1.1, s.2) else .inr ((s.1.1, s.1.2 - 1), s.2 ++ s.2)

noncomputable def padProgram :
    PolyProgram (encState ea) (encodeLoop (encState ea) (encPadded ea)) (padStep (α := α)) := by
  let p1 := PolyProgram.fst (encodePair ea Nat.bits) eU
  let p2 := PolyProgram.snd (encodePair ea Nat.bits) eU
  let pa := p1.comp (PolyProgram.fst ea Nat.bits)
  let pj := p1.comp (PolyProgram.snd ea Nat.bits)
  let test := pj.comp PolyProgram.natZero
  let done := (pa.fanout p2).comp (PolyProgram.injectLeft (encState ea) (encPadded ea))
  let dec := (pj.fanout (PolyProgram.constant (encState ea) Nat.bits 1)).comp PolyProgram.natSub
  let dbl := (p2.fanout p2).comp (PolyProgram.listAppend (fun _ : Unit => ([] : List Bool)) ())
  let recur := ((pa.fanout dec).fanout dbl).comp
    (PolyProgram.injectRight (encState ea) (encPadded ea))
  exact (PolyProgram.ite test recur done).congr _ (fun s => by
    by_cases h : s.1.2 = 0 <;> simp [padStep, h])

noncomputable def padInit {κ : α → ℕ} (hκ : PolyProgram ea Nat.bits κ) :
    PolyProgram ea (encState ea) (fun a => ((a, κ a), [()])) :=
  (((PolyProgram.identity ea).fanout hκ).fanout (PolyProgram.constant ea eU [()])).congr _
    (fun _ => rfl)

/-- The padding loop started with counter `j` and word `p` makes `j + 1` passes and its states
have length at most `S`. -/
theorem pad_run (a : α) : ∀ (j : ℕ) (p : List Unit) (S : ℕ),
    2 * (2 * (ea a).length + 1 + (Nat.bits j).length) + 1 + 2 ^ j * p.length ≤ S →
    BoundedRun (encState ea) (padStep (α := α)) S (j + 1) ((a, j), p) (a, padList j p)
  | 0, p, S, h => by
      apply BoundedRun.stop
      · simp only [encodePair_length, eU_length]
        simpa using h
      · simp [padStep, padList]
  | j + 1, p, S, h => by
      have hbits : (Nat.bits j).length ≤ (Nat.bits (j + 1)).length := by
        rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size (Nat.le_succ j)
      have hpow : 2 ^ j * (p ++ p).length = 2 ^ (j + 1) * p.length := by
        rw [List.length_append, pow_succ]; ring
      have hpos : p.length ≤ 2 ^ (j + 1) * p.length :=
        Nat.le_mul_of_pos_left _ (by positivity)
      apply BoundedRun.step (a' := ((a, j), p ++ p))
      · simp only [encodePair_length, eU_length]
        omega
      · simp [padStep]
      · exact pad_run a j (p ++ p) S (by rw [hpow]; omega)

/-- A bound on the length of the states of the padding loop. -/
def padSize (κ : α → ℕ) (a : α) : ℕ := 2 * (2 * (ea a).length + 1 + κ a) + 1 + 2 ^ κ a

/-- The length of the padded input. -/
def paddedLen (κ : α → ℕ) (a : α) : ℕ := 2 * (ea a).length + 1 + 2 ^ κ a

theorem padSize_fpt (κ : α → ℕ) :
    FptBounded κ (fun a => (ea a).length) (padSize ea κ) :=
  ((((FptBounded.const 2).mul
    ((((FptBounded.const 2).mul FptBounded.len).add (FptBounded.const 1)).add
      FptBounded.param)).add (FptBounded.const 1)).add FptBounded.twoPow).mono
    (fun _ => le_of_eq rfl)

theorem paddedLen_fpt (κ : α → ℕ) :
    FptBounded κ (fun a => (ea a).length) (paddedLen ea κ) :=
  ((((FptBounded.const 2).mul FptBounded.len).add (FptBounded.const 1)).add
    FptBounded.twoPow).mono (fun _ => le_of_eq rfl)

end Pad

/-! ## The bridge -/

/-- **FPT machines from polynomial-time programs on padded inputs.** If `κ` is polynomial-time
computable and `F` is polynomial-time on pairs (input, unary word), then one machine computes
`a ↦ F (a, 1^(2^κ a))` within `C * 2 ^ (C * κ a) * (|a| + 1) ^ C` steps. -/
theorem fpt_trace {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (κ : α → ℕ)
    (F : α × List Unit → β) (hκ : PolyProgram ea Nat.bits κ)
    (hF : PolyProgram (encPadded ea) eb F) :
    ∃ C : ℕ, ∃ M : Machine, ∀ a, ∃ t ≤ fptBound C (κ a) (ea a).length,
      Trace M.step t (M.initialCfg (ea a))
        (M.finalCfg (eb (F (a, List.replicate (2 ^ κ a) ())))) := by
  have hT : FptBounded κ (fun a => (ea a).length) (fun a =>
      (padInit ea hκ).time.eval (ea a).length + 2 * padSize ea κ a + 2 +
        (κ a + 1) * (padProgram ea).passTime (padSize ea κ a) + 2 * paddedLen ea κ a + 2 +
        hF.time.eval (paddedLen ea κ a)) := by
    have hS := padSize_fpt ea κ
    have hP := paddedLen_fpt ea κ
    have hpass : FptBounded κ (fun a => (ea a).length)
        (fun a => (padProgram ea).passTime (padSize ea κ a)) :=
      (((hS.polyEval (padProgram ea).time).add
        ((FptBounded.const 2).mul (hS.polyEval (padProgram ea).sizeBound))).add
        (FptBounded.const 3)).mono (fun _ => le_of_eq rfl)
    exact ((((((FptBounded.len.polyEval (padInit ea hκ).time).add
      ((FptBounded.const 2).mul hS)).add (FptBounded.const 2)).add
      ((FptBounded.param.add (FptBounded.const 1)).mul hpass)).add
      ((FptBounded.const 2).mul hP)).add (FptBounded.const 2)).add (hP.polyEval hF.time)
  obtain ⟨C, hC⟩ := hT
  refine ⟨C, Compose.machine (Compose.machine (padInit ea hκ).machine
    (Loop.machine (padProgram ea).machine)) hF.machine, fun a => ?_⟩
  -- the initialisation
  have hI := (padInit ea hκ).outputs a
  have tI : Trace (padInit ea hκ).machine.step hI.steps
      ((padInit ea hκ).machine.initialCfg (ea a))
      ((padInit ea hκ).machine.finalCfg (encState ea ((a, κ a), [()]))) :=
    Trace.of_iterate hI.evals_in_steps
  have h1 : hI.steps ≤ (padInit ea hκ).time.eval (ea a).length := hI.steps_le_m
  -- the padding loop
  have hbits : (Nat.bits (κ a)).length ≤ κ a := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 Nat.lt_two_pow_self
  have hone : 1 ≤ 2 ^ κ a := Nat.one_le_two_pow
  have hrun : BoundedRun (encState ea) (padStep (α := α)) (padSize ea κ a) (κ a + 1)
      ((a, κ a), [()]) (a, padList (κ a) [()]) :=
    pad_run ea a (κ a) [()] _ (by
      simp only [padSize, List.length_singleton, mul_one]; omega)
  rw [padList_eq] at hrun
  obtain ⟨t₂, ht₂, tr₂⟩ := (padProgram ea).run_loop hrun
  have tr₁₂ := Compose.run (padInit ea hκ).machine (Loop.machine (padProgram ea).machine) tI tr₂
  have hlen0 : (encState ea ((a, κ a), [()])).length ≤ padSize ea κ a := by
    simp only [encodePair_length, eU_length, padSize, List.length_singleton]
    omega
  -- the main program
  have hF' := hF.outputs (a, List.replicate (2 ^ κ a) ())
  have tF : Trace hF.machine.step hF'.steps
      (hF.machine.initialCfg (encPadded ea (a, List.replicate (2 ^ κ a) ())))
      (hF.machine.finalCfg (eb (F (a, List.replicate (2 ^ κ a) ())))) :=
    Trace.of_iterate hF'.evals_in_steps
  have hlen1 : (encPadded ea (a, List.replicate (2 ^ κ a) ())).length = paddedLen ea κ a := by
    simp only [encodePair_length, eU_length, paddedLen, List.length_replicate]
  have h3 : hF'.steps ≤ hF.time.eval (paddedLen ea κ a) :=
    hF'.steps_le_m.trans (le_of_eq (congrArg (fun x => hF.time.eval x) hlen1))
  have tr := Compose.run (Compose.machine (padInit ea hκ).machine
    (Loop.machine (padProgram ea).machine)) hF.machine tr₁₂ tF
  refine ⟨_, ?_, tr⟩
  have hCa := hC a
  beta_reduce at hCa
  refine le_trans ?_ hCa
  omega

/-- A run of a Boolean-stack machine is a run in the sense of the mission's machine
statements. -/
theorem outputsWithin_of_trace (M : Machine) {s u : List Bool} {t T : ℕ}
    (tr : Trace M.step t (M.initialCfg s) (M.finalCfg u)) (ht : t ≤ T) :
    HMBinPacking.OutputsWithin ⟨M.tm, Equiv.refl Bool, Equiv.refl Bool⟩ s u T := by
  have e : TM2OutputsInTime M.tm s (some u) T := ⟨⟨t, tr.iterate_eq⟩, ht⟩
  unfold HMBinPacking.OutputsWithin
  refine ⟨?_⟩
  dsimp only [Machine.tm] at e ⊢
  have hid : ∀ l : List Bool, List.map (⇑(Equiv.refl Bool)) l = l := fun l => by simp
  convert e using 2 <;> exact hid _

/-- The bridge in the form of the mission's machine statements. -/
theorem fpt_outputsWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (κ : α → ℕ)
    (F : α × List Unit → β) (hκ : PolyProgram ea Nat.bits κ)
    (hF : PolyProgram (encPadded ea) eb F) :
    ∃ C : ℕ, ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ a,
      HMBinPacking.OutputsWithin M (ea a) (eb (F (a, List.replicate (2 ^ κ a) ())))
        (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) := by
  obtain ⟨C, M, h⟩ := fpt_trace ea eb κ F hκ hF
  refine ⟨C, ⟨M.tm, Equiv.refl Bool, Equiv.refl Bool⟩, fun a => ?_⟩
  obtain ⟨t, ht, tr⟩ := h a
  exact outputsWithin_of_trace M tr ht

end FptBridgeImpl

end

-- ==================== P2M.Fpt.Words ====================

section

/-!
# The bridge at the level of words

`FptBridgeImpl.fpt_of_poly`: if a function on (input word, unary padding) is polynomial-time in the
sense of the published `Automatic.Poly` calculus, and the parameter can be read from the input
word in polynomial time, then one machine computes the function on inputs padded with `2 ^ κ`
symbols within `C * 2 ^ (C * κ) * (|input| + 1) ^ C` steps. Nothing in the statement mentions a
machine model except the conclusion.
-/

namespace FptBridgeImpl

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Turing

theorem fptBound_mono {C D : ℕ} (h : C ≤ D) (k L : ℕ) : fptBound C k L ≤ fptBound D k L := by
  unfold fptBound
  rw [mul_assoc, mul_assoc]
  exact Nat.mul_le_mul h (fptBound_factor_mono h k L)

/-- An FPT bound in a quantity `L` that is itself FPT-bounded in `L'` is an FPT bound in `L'`. -/
theorem FptBounded.rebase {α : Type} {κ L L' : α → ℕ} (hL : FptBounded κ L' L) (C : ℕ) :
    FptBounded κ L' (fun a => fptBound C (κ a) (L a)) :=
  (((FptBounded.const C).mul (FptBounded.twoPow.pow C)).mul
    ((hL.add (FptBounded.const 1)).pow C)).mono (fun a => by
      unfold fptBound
      rw [← pow_mul, Nat.mul_comm (κ a) C])

/-- Machine runs may be given more time. -/
theorem outputsWithin_mono {M : Turing.TM2ComputableAux Bool Bool} {x y : List Bool} {t t' : ℕ}
    (h : HMBinPacking.OutputsWithin M x y t) (ht : t ≤ t') :
    HMBinPacking.OutputsWithin M x y t' := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.toEvalsTo, e.steps_le_m.trans ht⟩⟩

/-- **The bridge for word functions.** -/
theorem fpt_of_poly {α : Type} (ea : α → List Bool) (κ : α → ℕ) (out : α → List Bool)
    (kf : List Bool → ℕ) (hk : Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (f : List Bool × List Unit → List Bool) (hf : Poly f)
    (hfa : ∀ a, f (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ a,
      HMBinPacking.OutputsWithin M (ea a) (out a)
        (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) := by
  -- the parameter, as a program on the raw input word
  have Pk : PolyProgram ea Nat.bits κ :=
    (BooleanLists.packProgram.comp hk.program).recode ea (fun _ => rfl)
      (fun a => congrArg Nat.bits (hkf a))
  -- the function, as a program on the raw padded input
  have Pf : PolyProgram (encPadded ea) id (fun x : α × List Unit => f (ea x.1, x.2)) :=
    (((BooleanLists.packProgram.product (PolyProgram.identity eU)).comp hf.program).comp
      BooleanLists.unpackProgram).recode (fun x : α × List Unit => (ea x.1, x.2))
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨C, M, h⟩ := fpt_outputsWithin ea id κ _ Pk Pf
  refine ⟨C, M, fun a => ?_⟩
  have ha := h a
  simp only [id_eq, hfa a] at ha
  exact ha

end FptBridgeImpl

end

-- ==================== the statement ====================

section

open FptBridgeImpl
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem solution {α : Type} (ea : α → List Bool) (κ : α → ℕ) (out : α → List Bool)
    (kf : List Bool → ℕ) (hk : Automatic.Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (f : List Bool × List Unit → List Bool) (hf : Automatic.Poly f)
    (hfa : ∀ a, f (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ a,
      HMBinPacking.OutputsWithin M (ea a) (out a)
        (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) :=
  FptBridgeImpl.fpt_of_poly ea κ out kf hk hkf f hf hfa

end
