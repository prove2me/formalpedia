-- Prove2me | Definitions.hex_48.hex_97.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_A
-- name    : SubsetSumPartialMatch_SubsetSum_C32Lib_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:20.92831+00:00
-- url     : https://prove2.me/theorems/4897f1f4-ce2b-5229-a238-d0ce5a3cb9fc
-- title:
--   C32 library A: cost-annotated Hoare logic for structured RAM blocks, popcount and subset masks, input/output harness
-- statement:
--   Supporting library for Corollary 3.2 (uniform edge listing). It contains three parts.
--
--   1. A Hoare logic with explicit costs for structured RAM blocks: straight-line code, branches, while-loops and counted loops. Every memory word stays below a word length $W$, so each instruction costs at most $\kappa(W)=(W+2)^2$ bit operations.
--   2. Arithmetic on bit masks: the popcount, the $N$-bit masks with exactly $d$ ones, and cartesian products of edge rows.
--   3. A program harness. Its prologue copies the input words into an array; its epilogue writes an output list held in an array, and `harness_spec` turns a specification of the body into `Outputs` and `CostWithin` for the whole program.
-- source:
--   Subset Sum via Partial Match, Corollary 3.2 and its proof, pp. 17-18 (balanced construction of Theorem 3.1)

import Mathlib
import Definitions.hex_14.hex_82.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Growth


/-!
# C32 part A: a cost-bounded Hoare logic for deterministic RAM code

All memory words are kept below a word length `W` (`Bnd W`); every instruction then costs at most
`κ W = (W + 2)²`, so costs become instruction counts. Registers are the cells `< 64`; arrays
`j < 16` live at the constant base `64`, element `i` of array `j` at `ad j i = 64 + 16 i + j`.
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

abbrev Mem := ℕ → ℤ

def κ (W : ℕ) : ℕ := (W + 2) ^ 2

def Bnd (W : ℕ) (m : Mem) : Prop := 8 ≤ W ∧ ∀ a, wordLen (m a) ≤ W

/-- Hoare triple with an instruction budget `T` (each instruction charged `κ W`). -/
def HT (W : ℕ) (B : Block) (P : Mem → Prop) (Q : Mem → Mem → Prop) (T : ℕ) : Prop :=
  Spec blankTape B (fun c => Bnd W c.mem ∧ P c.mem)
    (fun c c' => Bnd W c'.mem ∧ Q c.mem c'.mem ∧ c'.cost ≤ c.cost + T * κ W)

/-! ## Memory semantics of non-jump instructions -/

def mexec : Instr → Mem → Mem
  | .const d v, m => Function.update m d v
  | .add d a b, m => Function.update m d (m a + m b)
  | .sub d a b, m => Function.update m d (m a - m b)
  | .mul d a b, m => Function.update m d (m a * m b)
  | .div d a b, m => Function.update m d (m a / m b)
  | .mod d a b, m => Function.update m d (m a % m b)
  | .load d a, m => Function.update m d (m (m a).natAbs)
  | .store a s, m => Function.update m (m a).natAbs (m s)
  | _, m => m

/-- Side conditions of one instruction: direct addresses are registers, values stay in `W`. -/
def IOK (W : ℕ) : Instr → Mem → Prop
  | .const d v, _ => d < 64 ∧ wordLen v ≤ W
  | .add d a b, m => d < 64 ∧ a < 64 ∧ b < 64 ∧ wordLen (m a + m b) ≤ W
  | .sub d a b, m => d < 64 ∧ a < 64 ∧ b < 64 ∧ wordLen (m a - m b) ≤ W
  | .mul d a b, m => d < 64 ∧ a < 64 ∧ b < 64 ∧ wordLen (m a * m b) ≤ W
  | .div d a b, _ => d < 64 ∧ a < 64 ∧ b < 64
  | .mod d a b, _ => d < 64 ∧ a < 64 ∧ b < 64
  | .load d a, _ => d < 64 ∧ a < 64
  | .store a s, _ => a < 64 ∧ s < 64
  | _, _ => False

def mexecs : List Instr → Mem → Mem
  | [], m => m
  | i :: is, m => mexecs is (mexec i m)

def OKs (W : ℕ) : List Instr → Mem → Prop
  | [], _ => True
  | i :: is, m => IOK W i m ∧ OKs W is (mexec i m)

@[simp] theorem mexecs_nil (m : Mem) : mexecs [] m = m := rfl
@[simp] theorem mexecs_cons (i : Instr) (is : List Instr) (m : Mem) :
    mexecs (i :: is) m = mexecs is (mexec i m) := rfl
@[simp] theorem OKs_nil (W : ℕ) (m : Mem) : OKs W [] m = True := rfl
@[simp] theorem OKs_cons (W : ℕ) (i : Instr) (is : List Instr) (m : Mem) :
    OKs W (i :: is) m = (IOK W i m ∧ OKs W is (mexec i m)) := rfl

theorem mexecs_append (l₁ l₂ : List Instr) (m : Mem) :
    mexecs (l₁ ++ l₂) m = mexecs l₂ (mexecs l₁ m) := by
  induction l₁ generalizing m with
  | nil => rfl
  | cons i l ih => exact ih _

theorem OKs_append (W : ℕ) (l₁ l₂ : List Instr) (m : Mem) :
    OKs W (l₁ ++ l₂) m ↔ OKs W l₁ m ∧ OKs W l₂ (mexecs l₁ m) := by
  induction l₁ generalizing m with
  | nil => simp
  | cons i l ih => simp only [List.cons_append, OKs_cons, mexecs_cons, ih, and_assoc]

theorem adrLen_le7 {d : ℕ} (h : d < 64) : adrLen d ≤ 7 := by
  unfold adrLen wordLen
  have := Nat.size_le.2 (show d < 2 ^ 6 by omega)
  simp only [Int.natAbs_natCast]; omega

theorem bnd_update {W : ℕ} {m : Mem} (h : Bnd W m) (d : ℕ) {v : ℤ} (hv : wordLen v ≤ W) :
    Bnd W (Function.update m d v) := by
  refine ⟨h.1, fun a => ?_⟩
  by_cases ha : a = d
  · subst ha; simpa using hv
  · rw [Function.update_of_ne ha]; exact h.2 a

theorem κ_ge {W : ℕ} (h : 8 ≤ W) : 2 * W + 22 ≤ κ W ∧ W * W + 22 ≤ κ W := by
  unfold κ; constructor <;> nlinarith

theorem IOK.nonJump {W : ℕ} {i : Instr} {m : Mem} (h : IOK W i m) : i.NonJump := by
  cases i <;> simp_all [IOK, Instr.NonJump]

theorem exec_ok {W : ℕ} {i : Instr} {c : Config} (hB : Bnd W c.mem) (hi : IOK W i c.mem) :
    (exec i blankTape c).mem = mexec i c.mem ∧ (exec i blankTape c).cost ≤ c.cost + κ W ∧
      Bnd W (mexec i c.mem) := by
  obtain ⟨hW8, hb⟩ := hB
  obtain ⟨k1, k2⟩ := κ_ge hW8
  cases i with
  | const d v =>
    obtain ⟨hd, hv⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d hv⟩
    simp only [exec, Config.write]; have := adrLen_le7 hd; omega
  | add d a b =>
    obtain ⟨hd, ha, hb2, hv⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d hv⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := hb a; have := hb b; omega
  | sub d a b =>
    obtain ⟨hd, ha, hb2, hv⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d hv⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := hb a; have := hb b; omega
  | mul d a b =>
    obtain ⟨hd, ha, hb2, hv⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d hv⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := Nat.mul_le_mul (hb a) (hb b); linarith
  | div d a b =>
    obtain ⟨hd, ha, hb2⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d ((wordLen_div_le _ _).trans (hb a))⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := Nat.mul_le_mul (hb a) (hb b); linarith
  | mod d a b =>
    obtain ⟨hd, ha, hb2⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d ((wordLen_mod_le _ _).trans (max_le (hb a) (hb b)))⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := Nat.mul_le_mul (hb a) (hb b); linarith
  | load d a =>
    obtain ⟨hd, ha⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d (hb _)⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha
    have := hb a; have := hb (c.mem a).natAbs; omega
  | store a s =>
    obtain ⟨ha, hs⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ _ (hb s)⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hs; have := adrLen_le7 ha
    have := hb a; have := hb s; omega
  | jump t => exact absurd hi id
  | jumpPos r t => exact absurd hi id
  | rand d => exact absurd hi id

theorem execs_ok {W : ℕ} : ∀ (is : List Instr) (c : Config), Bnd W c.mem → OKs W is c.mem →
    (execs is blankTape c).mem = mexecs is c.mem ∧
      (execs is blankTape c).cost ≤ c.cost + is.length * κ W ∧ Bnd W (mexecs is c.mem)
  | [], c, hB, _ => ⟨rfl, by simp, hB⟩
  | i :: is, c, hB, ⟨hi, hs⟩ => by
    obtain ⟨e1, c1, b1⟩ := exec_ok hB hi
    have hs' : OKs W is (exec i blankTape c).mem := by rw [e1]; exact hs
    have b1' : Bnd W (exec i blankTape c).mem := by rw [e1]; exact b1
    obtain ⟨e2, c2, b2⟩ := execs_ok is _ b1' hs'
    rw [e1] at e2 b2
    refine ⟨e2, ?_, b2⟩
    simp only [execs_cons, List.length_cons]
    rw [Nat.add_mul]; omega

theorem OKs.nonJump {W : ℕ} : ∀ {is : List Instr} {m : Mem}, OKs W is m → ∀ i ∈ is, i.NonJump
  | [], _, _ => by simp
  | j :: is, _, ⟨hj, hs⟩ => by
    intro i hi
    rcases List.mem_cons.1 hi with h | h
    · subst h; exact hj.nonJump
    · exact hs.nonJump i h

/-! ## Triples -/

theorem ht_straight (W : ℕ) (is : List Instr) :
    HT W (Block.straight is) (OKs W is) (fun m m' => m' = mexecs is m) is.length := by
  intro P b hP c hc ⟨hB, hok⟩
  obtain ⟨c', hc', hr, hpost⟩ := spec_straight blankTape is hok.nonJump P b hP c hc trivial
  refine ⟨c', hc', hr, ?_⟩
  subst hpost
  obtain ⟨e, hcost, hb⟩ := execs_ok is c hB hok
  simp only
  rw [e]
  exact ⟨hb, rfl, hcost⟩

theorem HT.conseq {W : ℕ} {B : Block} {P P' : Mem → Prop} {Q Q' : Mem → Mem → Prop} {T T' : ℕ}
    (h : HT W B P Q T) (hP : ∀ m, P' m → P m) (hQ : ∀ m m', P' m → Q m m' → Q' m m')
    (hT : T ≤ T') : HT W B P' Q' T' := by
  refine Spec.conseq h (fun c _ ⟨hb, hp⟩ => ⟨hb, hP _ hp⟩) ?_
  intro c c' _ _ ⟨_, hp⟩ ⟨hb', hq, hc⟩
  refine ⟨hb', hQ _ _ hp hq, hc.trans ?_⟩
  have := Nat.mul_le_mul_right (κ W) hT
  omega

theorem HT.ofFix {W : ℕ} {B : Block} {P : Mem → Prop} {Q : Mem → Mem → Prop} {T : ℕ}
    (h : ∀ m₀, P m₀ → HT W B (fun m => m = m₀) Q T) : HT W B P Q T := by
  intro Pr b hP c hc ⟨hb, hp⟩
  exact h c.mem hp Pr b hP c hc ⟨hb, rfl⟩

theorem HT.seq {W : ℕ} {B₁ B₂ : Block} {P P₂ : Mem → Prop} {Q₁ Q₂ : Mem → Mem → Prop}
    {T₁ T₂ : ℕ} (h₁ : HT W B₁ P Q₁ T₁) (h₂ : HT W B₂ P₂ Q₂ T₂)
    (hm : ∀ m m', P m → Q₁ m m' → P₂ m') :
    HT W (B₁.seq B₂) P (fun m m'' => ∃ m', Q₁ m m' ∧ Q₂ m' m'') (T₁ + T₂) := by
  have := spec_seq h₁ h₂ (fun c c' _ _ ⟨_, hp⟩ ⟨hb', hq, _⟩ => ⟨hb', hm _ _ hp hq⟩)
  refine Spec.conseq this (fun _ _ h => h) ?_
  intro c c'' _ _ _ ⟨c', _, ⟨_, hq₁, hc₁⟩, hb'', hq₂, hc₂⟩
  refine ⟨hb'', ⟨c'.mem, hq₁, hq₂⟩, ?_⟩
  rw [Nat.add_mul]; omega

/-- Sequencing when the first block is functional. -/
theorem HT.seqf {W : ℕ} {B₁ B₂ : Block} {P : Mem → Prop} {f : Mem → Mem}
    {Q₂ : Mem → Mem → Prop} {P₂ : Mem → Prop}
    {T₁ T₂ : ℕ} (h₁ : HT W B₁ P (fun m m' => m' = f m) T₁) (h₂ : HT W B₂ P₂ Q₂ T₂)
    (hm : ∀ m, P m → P₂ (f m)) :
    HT W (B₁.seq B₂) P (fun m m'' => Q₂ (f m) m'') (T₁ + T₂) := by
  refine (HT.seq h₁ h₂ (fun m m' hp h => by subst h; exact hm m hp)).conseq (fun _ h => h) ?_ le_rfl
  rintro m m'' _ ⟨m', rfl, h⟩; exact h

theorem HT.exists {W : ℕ} {B : Block} {α : Type} {P : α → Mem → Prop} {Q : Mem → Mem → Prop}
    {T : ℕ} (h : ∀ a, HT W B (P a) Q T) : HT W B (fun m => ∃ a, P a m) Q T := by
  intro Pr b hP c hc ⟨hb, a, hp⟩
  exact h a Pr b hP c hc ⟨hb, hp⟩

theorem testCost_le {W r : ℕ} {c : Config} (hr : r < 64) (hb : Bnd W c.mem) :
    testCost r c + 1 ≤ κ W := by
  unfold testCost
  have := adrLen_le7 hr; have := hb.2 r; have := κ_ge hb.1; omega

theorem HT.ite {W r : ℕ} (hr : r < 64) {B₁ B₂ : Block} {P : Mem → Prop} {Q : Mem → Mem → Prop}
    {T : ℕ} (h₁ : HT W B₁ (fun m => P m ∧ 0 < m r) Q T)
    (h₂ : HT W B₂ (fun m => P m ∧ m r ≤ 0) Q T) : HT W (Block.ite r B₁ B₂) P Q (T + 1) := by
  have := spec_ite h₁ h₂ (pre := fun c => Bnd W c.mem ∧ P c.mem)
    (fun c _ ⟨hb, hp⟩ hpos => ⟨hb, hp, hpos⟩) (fun c _ ⟨hb, hp⟩ hneg => ⟨hb, hp, hneg⟩)
  refine Spec.conseq this (fun _ _ h => h) ?_
  intro c c' _ _ ⟨hb, _⟩ h
  have htc := testCost_le (c := c) hr hb
  rcases h with ⟨_, hb', hq, hc⟩ | ⟨_, c₂, _, ⟨hb', hq, hc⟩, rfl⟩
  · refine ⟨hb', hq, ?_⟩
    simp only [Config.tick_cost] at hc; rw [Nat.add_mul]; omega
  · refine ⟨hb', hq, ?_⟩
    simp only [Config.tick_cost] at hc ⊢; rw [Nat.add_mul]; omega

theorem HT.while {W r : ℕ} (hr : r < 64) {B : Block} {T : ℕ} (n : ℕ)
    (Inv : Mem → Mem → Prop) (μ : Mem → Mem → ℕ)
    (hbody : ∀ m₀, HT W B (fun m => Inv m₀ m ∧ 0 < m r)
      (fun m m' => Inv m₀ m' ∧ μ m₀ m' < μ m₀ m) T) :
    HT W (Block.while r B) (fun m => Inv m m ∧ μ m m ≤ n)
      (fun m m' => Inv m m' ∧ m' r ≤ 0) (n * (T + 2) + 1) := by
  intro Pr b hP c hc ⟨hB, hI, hμ⟩
  set X := (T + 2) * κ W with hX
  have hw := spec_while (ω := blankTape) (r := r) (B := B) (fun c' => c' = c)
    (fun c₀ c' => Bnd W c'.mem ∧ Inv c₀.mem c'.mem ∧
      c'.cost + μ c₀.mem c'.mem * X ≤ c₀.cost + μ c₀.mem c₀.mem * X)
    (fun c₀ c' => μ c₀.mem c'.mem)
    (by intro c' _ h; subst h; exact ⟨hB, hI, le_rfl⟩)
    (by
      intro c₀ c₁ _ ⟨hB₁, hI₁, hcost₁⟩ hpos
      have htc := testCost_le (c := c₁) hr hB₁
      refine Spec.conseq (hbody c₀.mem) ?_ ?_
      · intro c' _ h; subst h; exact ⟨hB₁, hI₁, hpos⟩
      · intro c' c'' _ _ h ⟨hB₂, ⟨hI₂, hμ₂⟩, hc₂⟩
        subst h
        simp only [Config.tick_mem, Config.tick_cost] at *
        refine ⟨⟨hB₂, hI₂, ?_⟩, hμ₂⟩
        have h3 : μ c₀.mem c''.mem * X + X ≤ μ c₀.mem c₁.mem * X := by
          have := Nat.mul_le_mul_right X (Nat.succ_le_of_lt hμ₂); rw [Nat.succ_mul] at this
          exact this
        have h4 : X = T * κ W + 2 * κ W := by rw [hX]; ring
        omega)
  obtain ⟨c', hc', hreach, cf, _, ⟨hBf, hIf, hcf⟩, hrf, rfl⟩ := hw Pr b hP c hc rfl
  refine ⟨_, hc', hreach, ?_⟩
  simp only [Config.tick_mem, Config.tick_cost]
  refine ⟨hBf, ⟨hIf, hrf⟩, ?_⟩
  have htc := testCost_le (c := cf) hr hBf
  have h5 : μ c.mem c.mem * X ≤ n * X := Nat.mul_le_mul_right X hμ
  have h6 : (n * (T + 2) + 1) * κ W = n * X + κ W := by rw [hX]; ring
  rw [h6]; omega

/-- Counted loop: `while mem[rc] > 0 do (B; mem[rc] := mem[rc] - mem[r1])`. -/
def forLoop (rc r1 : ℕ) (B : Block) : Block :=
  Block.while rc (B.seq (Block.straight [Instr.sub rc rc r1]))

theorem HT.for {W rc r1 : ℕ} (hrc : rc < 64) (hr1 : r1 < 64) (hne : rc ≠ r1) {B : Block}
    {T : ℕ} (n : ℕ) (hn : wordLen (n : ℤ) ≤ W) (I : Mem → ℕ → Mem → Prop)
    (hI : ∀ m₀ k m v, I m₀ k m → I m₀ k (Function.update m rc v))
    (hbody : ∀ m₀ k, k < n → HT W B (fun m => I m₀ k m ∧ m rc = ((n - k : ℕ) : ℤ) ∧ m r1 = 1)
      (fun m m' => I m₀ (k + 1) m' ∧ m' rc = m rc ∧ m' r1 = 1) T) :
    HT W (forLoop rc r1 B) (fun m => I m 0 m ∧ m rc = n ∧ m r1 = 1)
      (fun m m' => I m n m' ∧ m' rc = 0 ∧ m' r1 = 1) (n * (T + 3) + 1) := by
  have hw := HT.while (W := W) hrc (B := B.seq (Block.straight [Instr.sub rc rc r1]))
    (T := T + 1) n
    (fun m₀ m => ∃ k ≤ n, I m₀ k m ∧ m rc = ((n - k : ℕ) : ℤ) ∧ m r1 = 1)
    (fun _ m => (m rc).toNat) (by
      intro m₀
      refine HT.conseq (P := fun m => ∃ k, (k ≤ n ∧ I m₀ k m ∧ m rc = ((n - k : ℕ) : ℤ) ∧
        m r1 = 1) ∧ 0 < m rc) ?_ (fun m ⟨⟨k, h⟩, h'⟩ => ⟨k, h, h'⟩) (fun _ _ _ h => h) le_rfl
      refine HT.exists fun k => ?_
      refine HT.ofFix fun m₁ ⟨⟨hk, hIk, hrck, hr1k⟩, hpos⟩ => ?_
      have hkn : k < n := by rw [hrck] at hpos; omega
      refine HT.conseq (HT.seq (hbody m₀ k hkn) (ht_straight W [Instr.sub rc rc r1]) ?_)
        (fun m h => by subst h; exact ⟨hIk, hrck, hr1k⟩) ?_ (by simp)
      · intro m m' ⟨_, hrcm, _⟩ ⟨_, hrc', hr1'⟩
        simp only [OKs_cons, OKs_nil, IOK, and_true]
        refine ⟨hrc, hrc, hr1, ?_⟩
        rw [hrc', hr1', hrcm]
        refine le_trans (wordLen_mono ?_) hn
        omega
      · rintro m m'' rfl ⟨m', ⟨hI', hrc', hr1'⟩, rfl⟩
        simp only [mexecs_cons, mexecs_nil, mexec]
        refine ⟨⟨k + 1, hkn, hI _ _ _ _ hI', ?_, ?_⟩, ?_⟩
        · rw [Function.update_self, hrc', hr1', hrck]; omega
        · rw [Function.update_of_ne (Ne.symm hne), hr1']
        · rw [Function.update_self, hrc', hr1', hrck]; omega)
  refine hw.conseq ?_ ?_ (by
    have : n * (T + 1 + 2) + 1 = n * (T + 3) + 1 := by ring
    omega)
  · intro m ⟨hI0, hrc0, hr10⟩
    exact ⟨⟨0, Nat.zero_le _, hI0, by simpa using hrc0, hr10⟩, by rw [hrc0]; simp⟩
  · intro m m' _ ⟨⟨k, hk, hIk, hrck, hr1k⟩, hle⟩
    have : k = n := by rw [hrck] at hle; omega
    subst this
    exact ⟨hIk, by simpa using hrck, hr1k⟩

/-! ## Determinism -/

theorem noRand_forLoop {rc r1 : ℕ} {B : Block} (h : B.NoRand) : (forLoop rc r1 B).NoRand :=
  (h.seq (Block.noRand_straight (by simp))).while

/-! ## Arrays and frames -/

/-- Address of element `i` of array `j`. -/
def ad (j i : ℕ) : ℕ := 64 + 16 * i + j

/-- Only registers in `rs` and arrays in `js` may differ. -/
def Fr (rs js : List ℕ) (m m' : Mem) : Prop :=
  ∀ a, a ∉ rs → (∀ j ∈ js, ∀ i, a ≠ ad j i) → m' a = m a

theorem Fr.refl (rs js : List ℕ) (m : Mem) : Fr rs js m m := fun _ _ _ => rfl

theorem Fr.trans {rs js : List ℕ} {m₁ m₂ m₃ : Mem} (h₁ : Fr rs js m₁ m₂) (h₂ : Fr rs js m₂ m₃) :
    Fr rs js m₁ m₃ := fun a ha hj => (h₂ a ha hj).trans (h₁ a ha hj)

theorem Fr.mono {rs js rs' js' : List ℕ} {m m' : Mem} (h : Fr rs js m m') (hr : rs ⊆ rs')
    (hj : js ⊆ js') : Fr rs' js' m m' :=
  fun a ha hjs => h a (fun h' => ha (hr h')) (fun j hjm i => hjs j (hj hjm) i)

theorem Fr.reg {rs js : List ℕ} {m m' : Mem} (h : Fr rs js m m') {r : ℕ} (hr : r < 64)
    (hrs : r ∉ rs) : m' r = m r :=
  h r hrs (fun j _ i => by unfold ad; omega)

theorem Fr.arr {rs js : List ℕ} {m m' : Mem} (h : Fr rs js m m') {j : ℕ} (hj : j < 16)
    (hjs : ∀ j' ∈ js, j' < 16 ∧ j' ≠ j) (i : ℕ) (hrs : ∀ r ∈ rs, r < 64) : m' (ad j i) = m (ad j i) :=
  h _ (fun hm => by have := hrs _ hm; unfold ad at this; omega)
    (fun j' hj' i' => by have := hjs j' hj'; unfold ad; omega)

theorem Fr.upd_reg {rs js : List ℕ} {m : Mem} {r : ℕ} (hr : r ∈ rs) (v : ℤ) :
    Fr rs js m (Function.update m r v) :=
  fun a ha _ => Function.update_of_ne (by rintro rfl; exact ha hr) _ _

theorem Fr.upd_arr {rs js : List ℕ} {m : Mem} {j : ℕ} (hj : j ∈ js) (i : ℕ) (v : ℤ) :
    Fr rs js m (Function.update m (ad j i) v) :=
  fun a _ hjs => Function.update_of_ne (hjs j hj i) _ _

theorem ad_inj {j j' i i' : ℕ} (hj : j < 16) (hj' : j' < 16) : ad j i = ad j' i' ↔ j = j' ∧ i = i' := by
  unfold ad; omega


@[simp] theorem ad_eq_small {j i a : ℕ} (h : a < 64) : (ad j i = a) = False := by
  unfold ad; simp; omega

@[simp] theorem small_eq_ad {j i a : ℕ} (h : a < 64) : (a = ad j i) = False := by
  unfold ad; simp; omega

@[simp] theorem ad_eq_ad {j j' i i' : ℕ} (hj : j < 16) (hj' : j' < 16) :
    (ad j i = ad j' i') = (j = j' ∧ i = i') := by
  unfold ad; apply propext; omega

theorem ad_ge (j i : ℕ) : 64 ≤ ad j i := by unfold ad; omega

/-! ## Array access macros (scratch registers 62, 63) -/

/-- `v := A_j[mem i]`. -/
def rd (v j i : ℕ) : List Instr :=
  [.const 63 16, .mul 63 63 i, .const 62 ((64 + j : ℕ) : ℤ), .add 63 63 62, .load v 63]

/-- `A_j[mem i] := mem v`. -/
def wr (j i v : ℕ) : List Instr :=
  [.const 63 16, .mul 63 63 i, .const 62 ((64 + j : ℕ) : ℤ), .add 63 63 62, .store 63 v]

theorem natAbs_ad {j : ℕ} {x : ℤ} (hx : 0 ≤ x) :
    (16 * x + ((64 + j : ℕ) : ℤ)).natAbs = ad j x.toNat := by
  unfold ad; omega

theorem rd_eq {v j i : ℕ} (hv : v < 62) (hi : i < 62) (m : Mem) (h0 : 0 ≤ m i) :
    mexecs (rd v j i) m = Function.update (Function.update (Function.update m 62 ((64 + j : ℕ) : ℤ))
      63 (ad j (m i).toNat)) v (m (ad j (m i).toNat)) := by
  have hi63 : i ≠ 63 := by omega
  have e1 : (16 * m i + ((64 + j : ℕ) : ℤ)).natAbs = ad j (m i).toNat := natAbs_ad h0
  simp only [rd, mexecs_cons, mexecs_nil, mexec, Function.update_self,
    Function.update_of_ne hi63, Function.update_of_ne (show (63 : ℕ) ≠ 62 by decide)]
  rw [e1]
  have ha1 : ad j (m i).toNat ≠ 63 := by have := ad_ge j (m i).toNat; omega
  have ha2 : ad j (m i).toNat ≠ 62 := by have := ad_ge j (m i).toNat; omega
  rw [Function.update_of_ne ha1, Function.update_of_ne ha2, Function.update_of_ne ha1]
  congr 1
  case e_v => rw [Function.update_of_ne ha1]
  funext a
  simp only [Function.update_apply]
  have hj : ((64 + j : ℕ) : ℤ) = 64 + (j : ℤ) := by push_cast; ring
  have hx : ((ad j (m i).toNat : ℕ) : ℤ) = 16 * m i + (64 + j) := by unfold ad; push_cast; omega
  split_ifs <;> first | rfl | (subst_vars; simp_all) | omega

theorem wr_eq {j i v : ℕ} (hv : v < 62) (hi : i < 62) (m : Mem) (h0 : 0 ≤ m i) :
    mexecs (wr j i v) m = Function.update (Function.update (Function.update m 62 ((64 + j : ℕ) : ℤ))
      63 (ad j (m i).toNat)) (ad j (m i).toNat) (m v) := by
  have hi63 : i ≠ 63 := by omega
  have e1 : (16 * m i + ((64 + j : ℕ) : ℤ)).natAbs = ad j (m i).toNat := natAbs_ad h0
  simp only [wr, mexecs_cons, mexecs_nil, mexec, Function.update_self,
    Function.update_of_ne hi63, Function.update_of_ne (show (63 : ℕ) ≠ 62 by decide)]
  rw [e1, Function.update_of_ne (show v ≠ 63 by omega), Function.update_of_ne (show v ≠ 62 by omega)]
  congr 1
  case e_v => rw [Function.update_of_ne (show v ≠ 63 by omega), Function.update_of_ne (show v ≠ 63 by omega)]
  funext a
  simp only [Function.update_apply]
  have hx : ((ad j (m i).toNat : ℕ) : ℤ) = 16 * m i + (64 + j) := by unfold ad; push_cast; omega
  split_ifs <;> first | rfl | (subst_vars; simp_all) | omega

theorem wordLen_le_of_natAbs_le {W : ℕ} {Γ : ℕ} (hW : wordLen (Γ : ℤ) ≤ W) {v : ℤ}
    (h : v.natAbs ≤ Γ) : wordLen v ≤ W :=
  le_trans (wordLen_mono (by simpa using h)) hW

theorem OKs_rd {W v j i : ℕ} (hv : v < 62) (hi : i < 62) (hj : j < 16) (m : Mem) (hW : 8 ≤ W)
    (h0 : 0 ≤ m i) (hb : wordLen ((ad j (m i).toNat : ℕ) : ℤ) ≤ W) : OKs W (rd v j i) m := by
  have hi63 : i ≠ 63 := by omega
  have hx : ((ad j (m i).toNat : ℕ) : ℤ) = 16 * m i + ((64 + j : ℕ) : ℤ) := by
    unfold ad; push_cast; omega
  have hc : ∀ c : ℕ, c < 80 → wordLen (c : ℤ) ≤ W := fun c hc =>
    le_trans (wordLen_le_of_lt_two_pow (m := 7) (by simp; omega)) (by omega)
  simp only [rd, OKs_cons, OKs_nil, IOK, mexec, Function.update_self,
    Function.update_of_ne hi63, Function.update_of_ne (show (63 : ℕ) ≠ 62 by decide)]
  refine ⟨⟨by norm_num, by simpa using hc 16 (by norm_num)⟩, ⟨by norm_num, by norm_num, by omega, ?_⟩,
    ⟨by norm_num, hc _ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by omega, by norm_num⟩, trivial⟩
  · refine le_trans (wordLen_mono ?_) hb; rw [hx]; omega
  · rw [← hx]; exact hb

theorem OKs_wr {W v j i : ℕ} (hv : v < 62) (hi : i < 62) (hj : j < 16) (m : Mem) (hW : 8 ≤ W)
    (h0 : 0 ≤ m i) (hb : wordLen ((ad j (m i).toNat : ℕ) : ℤ) ≤ W) : OKs W (wr j i v) m := by
  have hi63 : i ≠ 63 := by omega
  have hx : ((ad j (m i).toNat : ℕ) : ℤ) = 16 * m i + ((64 + j : ℕ) : ℤ) := by
    unfold ad; push_cast; omega
  have hc : ∀ c : ℕ, c < 80 → wordLen (c : ℤ) ≤ W := fun c hc =>
    le_trans (wordLen_le_of_lt_two_pow (m := 7) (by simp; omega)) (by omega)
  simp only [wr, OKs_cons, OKs_nil, IOK, mexec, Function.update_self,
    Function.update_of_ne hi63, Function.update_of_ne (show (63 : ℕ) ≠ 62 by decide)]
  refine ⟨⟨by norm_num, by simpa using hc 16 (by norm_num)⟩, ⟨by norm_num, by norm_num, by omega, ?_⟩,
    ⟨by norm_num, hc _ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by omega⟩, trivial⟩
  · refine le_trans (wordLen_mono ?_) hb; rw [hx]; omega
  · rw [← hx]; exact hb


/-! ## Forward reasoning from a fixed start memory -/

/-- From the start memory `m₀`, `B` ends in a memory satisfying `Q` within budget `T`. -/
def RQ (W : ℕ) (B : Block) (m₀ : Mem) (Q : Mem → Prop) (T : ℕ) : Prop :=
  HT W B (fun m => m = m₀) (fun _ m => Q m) T

theorem HT.ofRQ {W : ℕ} {B : Block} {P : Mem → Prop} {Q : Mem → Mem → Prop} {T : ℕ}
    (h : ∀ m₀, P m₀ → RQ W B m₀ (Q m₀) T) : HT W B P Q T :=
  HT.ofFix fun m₀ hp => (h m₀ hp).conseq (fun _ h => h) (fun m m' hm hq => by subst hm; exact hq) le_rfl

theorem RQ.ofHT {W : ℕ} {B : Block} {P : Mem → Prop} {Q : Mem → Mem → Prop} {T : ℕ}
    (h : HT W B P Q T) {m₀ : Mem} (hp : P m₀) : RQ W B m₀ (Q m₀) T :=
  h.conseq (fun m hm => by subst hm; exact hp) (fun m m' hm hq => by subst hm; exact hq) le_rfl

theorem RQ.mono {W : ℕ} {B : Block} {m₀ : Mem} {Q Q' : Mem → Prop} {T T' : ℕ}
    (h : RQ W B m₀ Q T) (hQ : ∀ m, Q m → Q' m) (hT : T ≤ T') : RQ W B m₀ Q' T' :=
  HT.conseq h (fun _ h => h) (fun _ m' _ hq => hQ m' hq) hT

theorem RQ.seq {W : ℕ} {B₁ B₂ : Block} {m₀ : Mem} {Q₁ Q₂ : Mem → Prop} {T₁ T₂ : ℕ}
    (h₁ : RQ W B₁ m₀ Q₁ T₁) (h₂ : ∀ m, Q₁ m → RQ W B₂ m Q₂ T₂) :
    RQ W (B₁.seq B₂) m₀ Q₂ (T₁ + T₂) := by
  have := HT.seq (P₂ := Q₁) (Q₂ := fun _ m => Q₂ m) h₁
    (HT.ofRQ (P := Q₁) (Q := fun _ m => Q₂ m) fun m hm => h₂ m hm) (fun _ _ _ h => h)
  exact this.conseq (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) le_rfl

theorem RQ.str {W : ℕ} {is : List Instr} {m₀ : Mem} {Q : Mem → Prop} {T : ℕ}
    (h : OKs W is m₀) (hQ : Q (mexecs is m₀)) (hT : is.length ≤ T) :
    RQ W (Block.straight is) m₀ Q T :=
  (ht_straight W is).conseq (fun m hm => by subst hm; exact h)
    (fun m m' hm h' => by subst hm; subst h'; exact hQ) hT

theorem RQ.ite {W r : ℕ} (hr : r < 64) {B₁ B₂ : Block} {m₀ : Mem} {Q : Mem → Prop} {T : ℕ}
    (h₁ : 0 < m₀ r → RQ W B₁ m₀ Q T) (h₂ : m₀ r ≤ 0 → RQ W B₂ m₀ Q T) :
    RQ W (Block.ite r B₁ B₂) m₀ Q (T + 1) :=
  HT.ite hr ((HT.ofRQ (P := fun m => m = m₀ ∧ 0 < m r) (Q := fun _ m => Q m) fun m ⟨hm, hp⟩ => by
      subst hm; exact h₁ hp).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl)
    ((HT.ofRQ (P := fun m => m = m₀ ∧ m r ≤ 0) (Q := fun _ m => Q m) fun m ⟨hm, hp⟩ => by
      subst hm; exact h₂ hp).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl)

theorem RQ.for {W rc r1 : ℕ} (hrc : rc < 64) (hr1 : r1 < 64) (hne : rc ≠ r1) {B : Block}
    {T : ℕ} (n : ℕ) (hn : wordLen (n : ℤ) ≤ W) (I : ℕ → Mem → Prop)
    (hI : ∀ k m v, I k m → I k (Function.update m rc v))
    (hbody : ∀ k, k < n → ∀ m, I k m → m rc = ((n - k : ℕ) : ℤ) → m r1 = 1 →
      RQ W B m (fun m' => I (k + 1) m' ∧ m' rc = m rc ∧ m' r1 = 1) T)
    {m₀ : Mem} (h0 : I 0 m₀) (hc : m₀ rc = n) (h1 : m₀ r1 = 1) :
    RQ W (forLoop rc r1 B) m₀ (fun m => I n m ∧ m rc = 0 ∧ m r1 = 1) (n * (T + 3) + 1) := by
  have := HT.for (B := B) (T := T) hrc hr1 hne n hn (fun _ k m => I k m) (fun _ k m v h => hI k m v h)
    (fun _ k hk => HT.ofRQ fun m ⟨hIk, hrc', hr1'⟩ => (hbody k hk m hIk hrc' hr1').mono
      (fun m' h => h) le_rfl)
  exact RQ.ofHT (P := fun m => I 0 m ∧ m rc = n ∧ m r1 = 1) this ⟨h0, hc, h1⟩

theorem RQ.while {W r : ℕ} (hr : r < 64) {B : Block} {T : ℕ} (n : ℕ)
    (Inv : Mem → Prop) (μ : Mem → ℕ)
    (hbody : ∀ m, Inv m → 0 < m r → RQ W B m (fun m' => Inv m' ∧ μ m' < μ m) T)
    {m₀ : Mem} (h0 : Inv m₀) (hμ : μ m₀ ≤ n) :
    RQ W (Block.while r B) m₀ (fun m => Inv m ∧ m r ≤ 0) (n * (T + 2) + 1) := by
  have := HT.while (B := B) (T := T) hr n (fun _ m => Inv m) (fun _ m => μ m)
    (fun _ => HT.ofRQ fun m ⟨hI, hp⟩ => hbody m hI hp)
  exact RQ.ofHT (P := fun m => Inv m ∧ μ m ≤ n) this ⟨h0, hμ⟩


theorem RQ.skip {W : ℕ} {m₀ : Mem} {Q : Mem → Prop} (h : Q m₀) (T : ℕ) : RQ W Block.skip m₀ Q T := by
  intro P b hP c hc ⟨hb, hm⟩
  obtain ⟨c', hc', hr, hcc⟩ := spec_skip blankTape P b hP c hc trivial
  subst hcc
  exact ⟨_, hc', hr, hb, hm ▸ h, by omega⟩

/-- The program of a closed block, run on an input, from an `RQ` triple on the initial memory. -/
theorem RQ.toProgram {W : ℕ} {B : Block} {input : List ℤ} {Q : Mem → Prop} {T : ℕ}
    (h : RQ W B (initMem input) Q T) (hb : Bnd W (initMem input)) :
    ∃ c', Q c'.mem ∧ Outputs B.toProgram blankTape input (outputOf c') ∧
      CostWithin B.toProgram blankTape input (T * κ W : ℕ) := by
  obtain ⟨c', _, ⟨_, hq, hc⟩, ho, hcw⟩ := spec_toProgram h input ⟨hb, rfl⟩
  refine ⟨c', hq, ho, hcw.mono ?_⟩
  simp only [initConfig] at hc
  exact_mod_cast (by omega : c'.cost ≤ T * κ W)

end SubsetSumPartialMatch.SubsetSum.C32


/-! # C32 part G: popcount and Gosper's next-combination step -/

namespace SubsetSumPartialMatch.SubsetSum.C32

/-- Number of one bits. -/
def pc (x : ℕ) : ℕ := if x = 0 then 0 else x % 2 + pc (x / 2)
decreasing_by omega

theorem pc_zero : pc 0 = 0 := by rw [pc]; simp

theorem pc_eq (x : ℕ) : pc x = x % 2 + pc (x / 2) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [pc_zero]
  · rw [pc, if_neg (by omega)]

theorem pc_two_mul (a : ℕ) : pc (2 * a) = pc a := by
  rw [pc_eq]; simp [Nat.mul_mod_right, Nat.mul_div_cancel_left a (by norm_num : 0 < 2)]

theorem pc_two_mul_add_one (a : ℕ) : pc (2 * a + 1) = pc a + 1 := by
  rw [pc_eq]
  have h1 : (2 * a + 1) % 2 = 1 := by omega
  have h2 : (2 * a + 1) / 2 = a := by omega
  rw [h1, h2]; ring

theorem pc_add_mul : ∀ j a r, r < 2 ^ j → pc (2 ^ j * a + r) = pc a + pc r
  | 0, a, r, hr => by simp at hr; subst hr; simp [pc_zero]
  | j + 1, a, r, hr => by
    rw [pc_eq, pc_eq r]
    have e : 2 ^ (j + 1) * a + r = 2 * (2 ^ j * a) + r := by ring
    have h1 : (2 ^ (j + 1) * a + r) % 2 = r % 2 := by
      rw [e]; omega
    have h2 : (2 ^ (j + 1) * a + r) / 2 = 2 ^ j * a + r / 2 := by
      rw [e]; omega
    rw [h1, h2, pc_add_mul j a (r / 2) (by rw [pow_succ] at hr; omega)]
    ring

theorem pc_pow_mul (j a : ℕ) : pc (2 ^ j * a) = pc a := by
  have := pc_add_mul j a 0 (by positivity); simpa [pc_zero] using this

theorem pc_mersenne : ∀ m, pc (2 ^ m - 1) = m
  | 0 => by simp [pc_zero]
  | m + 1 => by
    have : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega
    rw [this, pc_two_mul_add_one, pc_mersenne m]

theorem pc_le : ∀ j r, r < 2 ^ j → pc r ≤ j
  | 0, r, hr => by simp at hr; subst hr; simp [pc_zero]
  | j + 1, r, hr => by
    rw [pc_eq]
    have := pc_le j (r / 2) (by rw [pow_succ] at hr; omega)
    omega

theorem pc_eq_iff : ∀ j r, r < 2 ^ j → pc r = j → r = 2 ^ j - 1
  | 0, r, hr, _ => by simp at hr; simp [hr]
  | j + 1, r, hr, h => by
    rw [pc_eq] at h
    have hl := pc_le j (r / 2) (by rw [pow_succ] at hr; omega)
    have hr2 : r % 2 = 1 := by omega
    have := pc_eq_iff j (r / 2) (by rw [pow_succ] at hr; omega) (by omega)
    have h3 := Nat.one_le_two_pow (n := j)
    rw [pow_succ]; omega

theorem pc_pos {s : ℕ} (hs : 0 < s) : 0 < pc s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rw [pc_eq]
    rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
    · have := ih (s / 2) (by omega) (by omega); omega
    · omega

theorem pc_succ_even {c : ℕ} (hc : c % 2 = 0) : pc (c + 1) = pc c + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, c = 2 * a := ⟨c / 2, by omega⟩
  rw [pc_two_mul_add_one, pc_two_mul]

/-- Gosper's step: for `x = 2^v (H 2^m + 2^m - 1)` with `H` even and `m ≥ 1`, the next number
with the same popcount is `x + 2^v + 2^(m-1) - 1`. -/
theorem gosper_next (v m H : ℕ) (hm : 1 ≤ m) (hH : H % 2 = 0) :
    let x := 2 ^ v * (2 ^ m * H + (2 ^ m - 1))
    let y := x + 2 ^ v + (2 ^ (m - 1) - 1)
    x < y ∧ pc y = pc x ∧ ∀ z, x < z → z < y → pc z ≠ pc x := by
  intro x y
  have hpm : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 := Nat.one_le_two_pow (n := m - 1)
  have hv1 := Nat.one_le_two_pow (n := v)
  have ex : x = 2 ^ (m + v) * H + 2 ^ v * (2 ^ m - 1) := by
    simp only [x]; rw [pow_add]; ring
  have ey : y = 2 ^ (m + v) * (H + 1) + (2 ^ (m - 1) - 1) := by
    simp only [y, x]; rw [pow_add, hpm]
    have : 2 ^ v * (2 * 2 ^ (m - 1) * H + (2 * 2 ^ (m - 1) - 1)) + 2 ^ v =
        2 * 2 ^ (m - 1) * 2 ^ v * (H + 1) := by
      have e1 : 2 * 2 ^ (m - 1) - 1 + 1 = 2 * 2 ^ (m - 1) := by omega
      calc 2 ^ v * (2 * 2 ^ (m - 1) * H + (2 * 2 ^ (m - 1) - 1)) + 2 ^ v
          = 2 ^ v * (2 * 2 ^ (m - 1) * H + (2 * 2 ^ (m - 1) - 1 + 1)) := by ring
        _ = _ := by rw [e1]; ring
    omega
  have hlow : 2 ^ v * (2 ^ m - 1) < 2 ^ (m + v) := by
    rw [pow_add, Nat.mul_comm (2 ^ m)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hlow2 : 2 ^ (m - 1) - 1 < 2 ^ (m + v) := by
    have : 2 ^ (m - 1) ≤ 2 ^ (m + v) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have pcx : pc x = pc H + m := by
    rw [ex, pc_add_mul _ _ _ hlow, pc_pow_mul, pc_mersenne]
  have pcy : pc y = pc H + m := by
    rw [ey, pc_add_mul _ _ _ hlow2, pc_succ_even hH, pc_mersenne]; omega
  refine ⟨by simp only [y]; omega, by rw [pcx, pcy], fun z hxz hzy => ?_⟩
  set P := 2 ^ (m + v) with hP
  have hPpos : 0 < P := by positivity
  have hz : z = P * (z / P) + z % P := (Nat.div_add_mod z P).symm
  have hzm : z % P < P := Nat.mod_lt _ hPpos
  rw [pcx]
  have hA : z / P = H ∨ z / P = H + 1 := by
    have h1 : P * H ≤ z := by omega
    have h2 : z < P * (H + 2) := by rw [ey] at hzy; nlinarith
    have h3 : H ≤ z / P := (Nat.le_div_iff_mul_le hPpos).2 (by linarith)
    have h4 : z / P < H + 2 := (Nat.div_lt_iff_lt_mul hPpos).2 (by linarith)
    omega
  rw [hz, pc_add_mul _ _ _ hzm]
  rcases hA with hA | hA
  · rw [hA]
    -- `z % P` lies strictly between `2^v (2^m - 1)` and `2^(m+v)`
    have hgt : 2 ^ v * (2 ^ m - 1) < z % P := by
      have : z = P * H + z % P := by rw [← hA]; exact hz
      omega
    obtain ⟨s, hs, hs0⟩ : ∃ s, z % P = 2 ^ v * (2 ^ m - 1) + s ∧ 0 < s :=
      ⟨z % P - 2 ^ v * (2 ^ m - 1), by omega, by omega⟩
    have hsv : s < 2 ^ v := by
      have : 2 ^ v * (2 ^ m - 1) + 2 ^ v = 2 ^ (m + v) := by
        rw [pow_add]
        have e1 : 2 ^ m - 1 + 1 = 2 ^ m := by have := Nat.one_le_two_pow (n := m); omega
        calc 2 ^ v * (2 ^ m - 1) + 2 ^ v = 2 ^ v * (2 ^ m - 1 + 1) := by ring
          _ = _ := by rw [e1]; ring
      omega
    rw [hs, pc_add_mul _ _ _ hsv, pc_mersenne]
    have := pc_pos hs0
    omega
  · rw [hA, pc_succ_even hH]
    have hlt : z % P < 2 ^ (m - 1) - 1 := by
      have : z = P * (H + 1) + z % P := by rw [← hA]; exact hz
      rw [ey] at hzy; omega
    have hle := pc_le (m - 1) (z % P) (by omega)
    intro heq
    have := pc_eq_iff (m - 1) (z % P) (by omega) (by omega)
    omega


/-! ## Bit sets -/

/-- The positions `i < N` of the one bits of `x`. -/
def bitset (N x : ℕ) : Finset (Fin N) := Finset.univ.filter fun i : Fin N => x / 2 ^ (i : ℕ) % 2 = 1

/-- The integer with bit set `S`. -/
def xOf {N : ℕ} (S : Finset (Fin N)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)

theorem div_pow_succ (x i : ℕ) : x / 2 ^ (i + 1) = x / 2 / 2 ^ i := by
  rw [Nat.div_div_eq_div_mul, pow_succ']

theorem sum_bits : ∀ N x : ℕ,
    (∑ i : Fin N, if x / 2 ^ (i : ℕ) % 2 = 1 then 2 ^ (i : ℕ) else 0) = x % 2 ^ N
  | 0, x => by simp [Nat.mod_one]
  | N + 1, x => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, div_pow_succ]
    have : ∀ i : Fin N, (if x / 2 / 2 ^ (i : ℕ) % 2 = 1 then 2 ^ ((i : ℕ) + 1) else 0) =
        2 * (if x / 2 / 2 ^ (i : ℕ) % 2 = 1 then 2 ^ (i : ℕ) else 0) := by
      intro i; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum, sum_bits N (x / 2),
      pow_succ', Nat.mod_mul]
    split_ifs <;> omega

theorem card_bits : ∀ N x : ℕ, (bitset N x).card = pc (x % 2 ^ N)
  | 0, x => by simp [bitset, Nat.mod_one, pc_zero]
  | N + 1, x => by
    rw [bitset, Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, div_pow_succ]
    have := card_bits N (x / 2)
    rw [bitset, Finset.card_filter] at this
    rw [this, pow_succ', Nat.mod_mul]
    have e : (x % 2 + 2 * (x / 2 % 2 ^ N)) = 2 * (x / 2 % 2 ^ N) + x % 2 := by ring
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h, add_zero, pc_two_mul]; simp
    · rw [h, pc_two_mul_add_one]; simp; ring

theorem xOf_bitset {N x : ℕ} (hx : x < 2 ^ N) : xOf (bitset N x) = x := by
  rw [xOf, bitset, Finset.sum_filter, sum_bits, Nat.mod_eq_of_lt hx]

theorem card_bitset {N x : ℕ} (hx : x < 2 ^ N) : (bitset N x).card = pc x := by
  rw [card_bits, Nat.mod_eq_of_lt hx]

theorem bitset_surj (N : ℕ) (S : Finset (Fin N)) : ∃ x, x < 2 ^ N ∧ bitset N x = S := by
  have hinj : Function.Injective (fun x : Fin (2 ^ N) => bitset N x) := by
    intro a b h
    have := congrArg xOf h
    simp only at this
    rw [xOf_bitset a.2, xOf_bitset b.2] at this
    exact Fin.ext this
  have hbij := (Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, by simp [Fintype.card_finset]⟩
  obtain ⟨x, hx⟩ := hbij.2 S
  exact ⟨x, x.2, hx⟩

theorem xOf_lt {N : ℕ} (S : Finset (Fin N)) : xOf S < 2 ^ N := by
  obtain ⟨x, hx, rfl⟩ := bitset_surj N S; rwa [xOf_bitset hx]

theorem bitset_xOf {N : ℕ} (S : Finset (Fin N)) : bitset N (xOf S) = S := by
  obtain ⟨x, hx, rfl⟩ := bitset_surj N S; rw [xOf_bitset hx]

theorem xOf_inj {N : ℕ} {S S' : Finset (Fin N)} (h : xOf S = xOf S') : S = S' := by
  rw [← bitset_xOf S, h, bitset_xOf]

/-- The integers below `2^N` with exactly `d` one bits, in increasing order. -/
def popList (N d : ℕ) : List ℕ := (List.range (2 ^ N)).filter fun x => pc x = d

theorem mem_popList {N d x : ℕ} : x ∈ popList N d ↔ x < 2 ^ N ∧ pc x = d := by
  simp [popList]

theorem popList_nodup (N d : ℕ) : (popList N d).Nodup := List.nodup_range.filter _

theorem bitset_mem_powersetCard {N d x : ℕ} (hx : x ∈ popList N d) :
    bitset N x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin N)) := by
  rw [mem_popList] at hx
  rw [Finset.mem_powersetCard, card_bitset hx.1]; exact ⟨Finset.subset_univ _, hx.2⟩

theorem popList_length (N d : ℕ) : (popList N d).length = N.choose d := by
  have hnd : ((popList N d).map (bitset N)).Nodup := by
    refine (popList_nodup N d).map_on fun x hx y hy h => ?_
    rw [mem_popList] at hx hy
    rw [← xOf_bitset hx.1, ← xOf_bitset hy.1, h]
  have hfs : ((popList N d).map (bitset N)).toFinset =
      Finset.powersetCard d (Finset.univ : Finset (Fin N)) := by
    ext S
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact bitset_mem_powersetCard hx
    · intro hS
      refine ⟨xOf S, mem_popList.2 ⟨xOf_lt S, ?_⟩, bitset_xOf S⟩
      rw [← card_bitset (xOf_lt S), bitset_xOf]
      exact (Finset.mem_powersetCard.1 hS).2
  rw [← List.length_map (f := bitset N), ← List.toFinset_card_of_nodup hnd, hfs,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## Digit codes -/

theorem digits_decode (β : ℕ) (hβ : 0 < β) : ∀ (k : ℕ) (a : ℕ → ℕ), (∀ t < k, a t < β) →
    ∀ s < k, (∑ t ∈ Finset.range k, a t * β ^ t) / β ^ s % β = a s
  | 0, _, _, s, hs => absurd hs (Nat.not_lt_zero _)
  | k + 1, a, ha, s, hs => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ', ← mul_assoc]
    have e : ∑ t ∈ Finset.range k, a (t + 1) * β * β ^ t = β * ∑ t ∈ Finset.range k, a (t + 1) * β ^ t := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
    rw [e]
    have ha0 := ha 0 (by omega)
    rcases s with _ | s
    · simp only [pow_zero, Nat.div_one]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha0]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : (β * ∑ t ∈ Finset.range k, a (t + 1) * β ^ t + a 0) / β =
          ∑ t ∈ Finset.range k, a (t + 1) * β ^ t := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hβ, Nat.div_eq_of_lt ha0, zero_add]
      rw [this]
      exact digits_decode β hβ k (fun t => a (t + 1)) (fun t ht => ha (t + 1) (by omega)) s (by omega)

/-! ## Tuples of middle gates -/

section Tuples
variable {M : Type}

/-- All tuples `τ : Fin b → M` with `τ i ∈ es i`, in lexicographic order (last coordinate fastest). -/
def tup (es : ℕ → List M) : (b : ℕ) → List (Fin b → M)
  | 0 => [Fin.elim0]
  | b + 1 => (tup es b).flatMap fun τ => (es b).map fun e => Fin.snoc τ e

theorem mem_tup (es : ℕ → List M) : ∀ (b : ℕ) (τ : Fin b → M), τ ∈ tup es b ↔ ∀ i : Fin b, τ i ∈ es i
  | 0, τ => by simp [tup]; exact funext fun i => i.elim0
  | b + 1, τ => by
    simp only [tup, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨τ', hτ', e, he, rfl⟩ i
      rw [mem_tup es b] at hτ'
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using he
      · simpa using hτ' j
    · intro h
      refine ⟨Fin.init τ, (mem_tup es b _).2 fun j => by simpa [Fin.init] using h j.castSucc,
        τ (Fin.last b), by simpa using h (Fin.last b), Fin.snoc_init_self τ⟩

theorem tup_nodup (es : ℕ → List M) (hes : ∀ b, (es b).Nodup) : ∀ b, (tup es b).Nodup
  | 0 => by simp [tup]
  | b + 1 => by
    simp only [tup]
    rw [List.nodup_flatMap]
    refine ⟨fun τ _ => (hes b).map fun e e' h => by simpa using congrFun h (Fin.last b), ?_⟩
    refine (tup_nodup es hes b).pairwise_of_forall_ne fun τ _ τ' _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro t h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨e, _, rfl⟩ := h1
    obtain ⟨e', _, h⟩ := h2
    apply hne
    funext j
    simpa using (congrFun h j.castSucc).symm

/-- The program's partial-product lists: pairs (partial name, partial coefficient). -/
def prodL (ℓ : ℕ → List (ℕ × ℤ)) (M0 : ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => [(0, 1)]
  | b + 1 => (prodL ℓ M0 b).flatMap fun p => (ℓ b).map fun q => (p.1 + (q.1 : ℤ) * (M0 : ℤ) ^ b, p.2 * q.2)

theorem prodL_eq (es : ℕ → List M) (enc : M → ℕ) (f : ℕ → M → ℤ) (M0 : ℕ) (ℓ : ℕ → List (ℕ × ℤ))
    (hℓ : ∀ b, ℓ b = (es b).map fun e => (enc e, f b e)) :
    ∀ b, prodL ℓ M0 b = (tup es b).map fun τ =>
      (∑ i : Fin b, (enc (τ i) : ℤ) * (M0 : ℤ) ^ (i : ℕ), ∏ i : Fin b, f i (τ i))
  | 0 => by simp [prodL, tup]
  | b + 1 => by
    simp only [prodL, tup, prodL_eq es enc f M0 ℓ hℓ b, List.flatMap_map, List.map_flatMap, hℓ b,
      List.map_map]
    congr 1; funext τ
    congr 1; funext e
    simp [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]

end Tuples

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part B: input/output harness

`harness Body` saves the registers' input cells, copies the input words into array `0`, runs
`Body`, and moves array `10` (length in register `8`) to the output cells.
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

theorem ht_str {W : ℕ} (is : List Instr) {P : Mem → Prop} (hP : ∀ m, P m → OKs W is m) :
    HT W (Block.straight is) P (fun m m' => m' = mexecs is m) is.length :=
  (ht_straight W is).conseq hP (fun _ _ _ h => h) le_rfl

theorem wl_small {W c : ℕ} (hW : 8 ≤ W) (hc : c < 128) : wordLen (c : ℤ) ≤ W :=
  le_trans (wordLen_le_of_lt_two_pow (m := 7) (by simp; omega)) (by omega)

/-! ## Prologue -/

def pro1 : List Instr := [.mul 0 0 0, .mul 0 0 0, .mul 0 0 0, .store 0 1, .const 1 1]

def saveLoop : ℕ → List Instr
  | 0 => []
  | t + 1 => saveLoop t ++ [.add 0 0 1, .store 0 (t + 2)]

def pro2 : List Instr := [.const 2 62, .sub 1 0 2, .load 3 1, .const 9 1, .add 4 3 9, .const 6 0,
  .add 5 4 6]

theorem saveLoop_eq (X : ℕ) (hX : 64 ≤ X) : ∀ t, t ≤ 62 → ∀ m : Mem, m 0 = X → m 1 = 1 →
    mexecs (saveLoop t) m = fun a => if a = 0 then ((X + t : ℕ) : ℤ)
      else if X + 1 ≤ a ∧ a ≤ X + t then m (a - X + 1) else m a
  | 0, _, m, h0, _ => by
    funext a; simp only [saveLoop, mexecs_nil]
    split_ifs with h1 h2
    · subst h1; simpa using h0
    · omega
    · rfl
  | t + 1, ht, m, h0, h1 => by
    simp only [saveLoop, mexecs_append, saveLoop_eq X hX t (by omega) m h0 h1, mexecs_cons,
      mexecs_nil, mexec]
    funext a
    simp only [Function.update_apply]
    have hn1 : ¬ ((1 : ℕ) = 0) := by omega
    have hn2 : ¬ (X + 1 ≤ 1 ∧ 1 ≤ X + t) := by omega
    have hn3 : ¬ ((t + 2 : ℕ) = 0) := by omega
    have hn4 : ¬ (X + 1 ≤ t + 2 ∧ t + 2 ≤ X + t) := by omega
    simp only [hn1, hn2, hn3, hn4, if_false, if_true, h1]
    have e : (((X + t : ℕ) : ℤ) + 1).natAbs = X + (t + 1) := by omega
    rw [e]
    clear e hn1 hn2 hn3 hn4
    split_ifs <;> first | rfl | omega | (congr 1; omega) | (push_cast; ring_nf)

theorem saveLoop_ok {W : ℕ} (hW : 8 ≤ W) (X : ℕ) (hX : 64 ≤ X) (hXW : wordLen ((X + 62 : ℕ) : ℤ) ≤ W) :
    ∀ t, t ≤ 62 → ∀ m : Mem, m 0 = X → m 1 = 1 → OKs W (saveLoop t) m
  | 0, _, m, _, _ => by simp [saveLoop]
  | t + 1, ht, m, h0, h1 => by
    rw [saveLoop, OKs_append]
    refine ⟨saveLoop_ok hW X hX hXW t (by omega) m h0 h1, ?_⟩
    rw [saveLoop_eq X hX t (by omega) m h0 h1]
    simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num, by omega⟩
    have hn2 : ¬ (X + 1 ≤ 1 ∧ 1 ≤ X + t) := by omega
    simp only [show (1 : ℕ) ≠ 0 by omega, if_false, hn2, h1]
    refine le_trans (wordLen_mono ?_) hXW
    omega

/-- Source address of input word `i` (0-based) after the save step. -/
def src (X i : ℕ) : ℕ := if i < 63 then X + i else i + 1

/-! ## The copy loop (descending) -/

def cbody : Block :=
  (Block.straight [.sub 10 5 9, .const 11 63, .sub 12 11 10]).seq
    ((Block.ite 12 (Block.straight [.add 13 1 10]) (Block.straight [.add 13 10 9])).seq
      (Block.straight ([.load 14 13] ++ wr 0 10 14)))

def copyIn : Block := forLoop 5 9 cbody

def CI (X : ℕ) (inp : List ℤ) (k : ℕ) (m : Mem) : Prop :=
  m 1 = X ∧ m 9 = 1 ∧ (∀ i < inp.length, inp.length - k ≤ i → m (ad 0 i) = inp.getD i 0) ∧
    (∀ i < inp.length - k, m (src X i) = inp.getD i 0)

theorem src_ge {X i : ℕ} (hX : 64 ≤ X) : 64 ≤ src X i ∨ i + 1 = src X i := by
  unfold src; split_ifs <;> omega

theorem ht_copyIn {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (X : ℕ) (inp : List ℤ)
    (hX : 64 + 16 * inp.length + 16 ≤ X) (hXΓ : X + inp.length + 64 ≤ Γ) :
    HT W copyIn (fun m => CI X inp 0 m ∧ m 5 = inp.length ∧ m 9 = 1)
      (fun _ m' => CI X inp inp.length m') (inp.length * (11 + 3) + 1) := by
  refine (HT.for (W := W) (T := 11) (by norm_num) (by norm_num) (by norm_num) inp.length ?_
    (fun _ k m => CI X inp k m) ?_ ?_).conseq (fun m h => h) (fun _ _ _ h => h.1) le_rfl
  · exact wordLen_le_of_natAbs_le hΓ (by simp; omega)
  · intro m₀ k m v ⟨h1, h9, ha, hs⟩
    refine ⟨by rw [Function.update_of_ne (by norm_num)]; exact h1,
      by rw [Function.update_of_ne (by norm_num)]; exact h9, fun i hi hk => ?_, fun i hi => ?_⟩
    · rw [Function.update_of_ne (by have := ad_ge 0 i; omega)]; exact ha i hi hk
    · rw [Function.update_of_ne (by unfold src; split_ifs <;> omega)]; exact hs i hi
  · intro m₀ k hk
    refine HT.ofRQ fun m₁ ⟨⟨h1, h9, ha, hs⟩, h5, _⟩ => ?_
    unfold cbody
    set L := inp.length with hLdef
    have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
    set i := L - 1 - k with hi
    have hiL : i < L := by omega
    refine RQ.mono (T := 3 + (2 + 6)) ?_ (fun _ h => h) (by norm_num)
    refine RQ.seq (Q₁ := fun m => m = mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁)
      (RQ.str ?_ rfl le_rfl) fun m2 hm2 => ?_
    · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_apply]
      simp only [h5, h9, if_false, if_true]
      refine ⟨⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩,
        by norm_num, by norm_num, by norm_num, hwl _ ?_⟩ <;> omega
    subst hm2
    have e10 : mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁ 10 = (i : ℤ) := by
      simp [mexec, Function.update_apply, h5, h9]; omega
    have e12 : mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁ 12 = 63 - (i : ℤ) := by
      simp [mexec, Function.update_apply, h5, h9]; omega
    have eo : ∀ a, a ≠ 10 → a ≠ 11 → a ≠ 12 →
        mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁ a = m₁ a := by
      intro a h10 h11 h12; simp [mexec, Function.update_apply, h10, h11, h12]
    set m2 := mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁ with hm2
    refine RQ.seq (Q₁ := fun m => m = Function.update m2 13 ((src X i : ℕ) : ℤ))
      (RQ.ite (by norm_num) (fun hp => RQ.str ?_ ?_ le_rfl) (fun hp => RQ.str ?_ ?_ le_rfl))
      fun m3 hm3 => ?_
    · simp only [OKs_cons, OKs_nil, IOK, and_true]
      refine ⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩
      rw [eo 1 (by norm_num) (by norm_num) (by norm_num), e10, h1]; omega
    · simp only [mexecs_cons, mexecs_nil, mexec]
      rw [e12] at hp
      rw [eo 1 (by norm_num) (by norm_num) (by norm_num), e10, h1, src, if_pos (by omega)]
      push_cast; rfl
    · simp only [OKs_cons, OKs_nil, IOK, and_true]
      refine ⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩
      rw [eo 9 (by norm_num) (by norm_num) (by norm_num), e10, h9]; omega
    · simp only [mexecs_cons, mexecs_nil, mexec]
      rw [e12] at hp
      rw [eo 9 (by norm_num) (by norm_num) (by norm_num), e10, h9, src, if_neg (by omega)]
      push_cast; rfl
    subst hm3
    have hsrc : 64 ≤ src X i := by unfold src; split_ifs <;> omega
    set m3 := Function.update m2 13 ((src X i : ℕ) : ℤ) with hm3
    have e3_10 : m3 10 = (i : ℤ) := by rw [hm3, Function.update_of_ne (by norm_num), e10]
    have e3s : m3 (src X i) = inp.getD i 0 := by
      rw [hm3, Function.update_of_ne (by omega), eo _ (by omega) (by omega) (by omega)]
      exact hs i (by omega)
    set v := inp.getD i 0 with hv
    have e4 : mexecs [.load 14 13] m3 = Function.update m3 14 v := by
      simp only [mexecs_cons, mexecs_nil, mexec]
      rw [hm3, Function.update_self, Int.natAbs_natCast, ← hm3, e3s]
    have hadW : wordLen ((ad 0 i : ℕ) : ℤ) ≤ W := hwl _ (by unfold ad; simp; omega)
    refine RQ.str ?_ ?_ (by simp [wr])
    · rw [OKs_append, e4]
      refine ⟨by simp [IOK], OKs_wr (by norm_num) (by norm_num) (by norm_num) _ hW8 ?_ ?_⟩
      · rw [Function.update_of_ne (by norm_num), e3_10]; positivity
      · rw [Function.update_of_ne (by norm_num), e3_10]; simpa using hadW
    · rw [mexecs_append, e4, wr_eq (by norm_num) (by norm_num) _
        (by rw [Function.update_of_ne (by norm_num), e3_10]; positivity)]
      rw [Function.update_of_ne (show (10 : ℕ) ≠ 14 by norm_num), e3_10, Int.toNat_natCast,
        Function.update_self]
      have hfar : ∀ a, 64 ≤ a → a ≠ ad 0 i → Function.update (Function.update (Function.update
          (Function.update m3 14 v) 62 ((64 + 0 : ℕ) : ℤ)) 63 ((ad 0 i : ℕ) : ℤ)) (ad 0 i) v a = m₁ a := by
        intro a ha hne
        rw [Function.update_of_ne hne, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hm3, Function.update_of_ne (by omega),
          eo _ (by omega) (by omega) (by omega)]
      have hreg : ∀ a, a = 1 ∨ a = 5 ∨ a = 9 → Function.update (Function.update (Function.update
          (Function.update m3 14 v) 62 ((64 + 0 : ℕ) : ℤ)) 63 ((ad 0 i : ℕ) : ℤ)) (ad 0 i) v a = m₁ a := by
        intro a ha
        have h64 : a < 64 := by omega
        rw [Function.update_of_ne (by have := ad_ge 0 i; omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3,
          Function.update_of_ne (by omega), eo _ (by omega) (by omega) (by omega)]
      refine ⟨⟨by rw [hreg 1 (by simp)]; exact h1, by rw [hreg 9 (by simp)]; exact h9,
        fun i' hi' hk' => ?_, fun i' hi' => ?_⟩, by rw [hreg 5 (by simp)], by rw [hreg 9 (by simp)]; exact h9⟩
      · by_cases hii : i' = i
        · subst hii; rw [Function.update_self]
        · rw [hfar _ (ad_ge 0 i') (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega)]
          exact ha i' hi' (by omega)
      · have hs' : 64 ≤ src X i' ∧ src X i' ≠ ad 0 i := by
          unfold src ad; split_ifs <;> constructor <;> omega
        rw [hfar _ hs'.1 hs'.2]
        exact hs i' (by omega)


/-! ## Epilogue -/

def epi1 : List Instr := [.const 9 1, .const 21 16, .mul 20 8 21, .const 21 96, .add 20 20 21,
  .store 20 8, .const 23 1, .const 22 63]

def nbody : List Instr := [.sub 24 23 9] ++ rd 25 10 24 ++
  [.add 26 20 23, .store 26 25, .add 27 26 26, .sub 28 26 9, .store 27 28, .add 23 23 9]

/-- Node invariant after `k` nodes. -/
def NI (Z mo : ℕ) (out : List ℤ) (k : ℕ) (m : Mem) : Prop :=
  m 9 = 1 ∧ m 8 = mo ∧ m 20 = Z ∧ m 23 = k + 1 ∧ m Z = mo ∧
    (∀ u < mo, m (ad 10 u) = out.getD u 0) ∧
    (∀ j, 1 ≤ j → j ≤ k → j ≤ mo → m (Z + j) = out.getD (j - 1) 0) ∧
    (∀ j, 1 ≤ j → j ≤ k → m (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ))

theorem rq_nodes {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (out : List ℤ)
    (hbig : 64 * out.length + 4096 ≤ Γ) (m₀ : Mem) (h0 : NI (16 * out.length + 96) out.length out 0 m₀)
    (h22 : m₀ 22 = 63) :
    RQ W (forLoop 22 9 (Block.straight nbody)) m₀
      (fun m => NI (16 * out.length + 96) out.length out 63 m) (63 * (12 + 3) + 1) := by
  set mo := out.length with hmo
  set Z := 16 * mo + 96 with hZ
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  refine (RQ.for (T := 12) (by norm_num) (by norm_num) (by norm_num) 63 (wl_small hW8 (by norm_num))
    (fun k m => NI Z mo out k m) ?_ ?_ h0 (by rw [h22]; rfl) h0.1).mono (fun _ h => h.1) le_rfl
  · intro k m v ⟨h9, h8, h20, h23, hZm, hout, hn, hl⟩
    refine ⟨by rw [Function.update_of_ne (by norm_num), h9], by rw [Function.update_of_ne (by norm_num), h8],
      by rw [Function.update_of_ne (by norm_num), h20], by rw [Function.update_of_ne (by norm_num), h23],
      by rw [Function.update_of_ne (by omega), hZm], fun u hu => ?_, fun j h1 h2 h3 => ?_,
      fun j h1 h2 => ?_⟩
    · rw [Function.update_of_ne (by have := ad_ge 10 u; omega)]; exact hout u hu
    · rw [Function.update_of_ne (by omega)]; exact hn j h1 h2 h3
    · rw [Function.update_of_ne (by omega)]; exact hl j h1 h2
  · intro k hk m ⟨h9, h8, h20, h23, hZm, hout, hn, hl⟩ h22' _
    -- after `sub 24 23 9`
    have hm1 : mexecs [.sub 24 23 9] m = Function.update m 24 (k : ℤ) := by
      simp [mexec, h23, h9]
    obtain ⟨m1, hm1d⟩ : ∃ m1, Function.update m 24 (k : ℤ) = m1 := ⟨_, rfl⟩
    have e24 : m1 24 = k := by simp [← hm1d]
    have r1 : ∀ a, a ≠ 24 → m1 a = m a := fun a ha => by rw [← hm1d, Function.update_of_ne ha]
    have hrd := rd_eq (v := 25) (j := 10) (i := 24) (by norm_num) (by norm_num) m1 (by rw [e24]; positivity)
    rw [e24, Int.toNat_natCast] at hrd
    obtain ⟨m2, hm2d⟩ : ∃ m2, mexecs (rd 25 10 24) m1 = m2 := ⟨_, rfl⟩
    rw [hm2d] at hrd
    have r2 : ∀ a, a < 62 → a ≠ 24 → a ≠ 25 → m2 a = m a := by
      intro a h1 h2 h3; rw [hrd]; simp [Function.update_apply, h3, r1 a h2]; omega
    have r2v : m2 25 = m (ad 10 k) := by
      rw [hrd]; simp [r1 _ (show ad 10 k ≠ 24 by have := ad_ge 10 k; omega)]
    have r2f : ∀ a, 64 ≤ a → m2 a = m a := by
      intro a ha; rw [hrd]; simp [Function.update_apply, r1 a (by omega)]; omega
    have hZ64 : 64 ≤ Z := by omega
    refine RQ.str ?_ ?_ (by simp [nbody, rd])
    · rw [nbody, OKs_append, OKs_append, mexecs_append, hm1, hm1d, hm2d]
      refine ⟨⟨⟨⟨by norm_num, by norm_num, by norm_num, hwl _ (by rw [h23, h9]; omega)⟩, trivial⟩,
        OKs_rd (by norm_num) (by norm_num) (by norm_num) _ hW8 (by rw [e24]; positivity)
          (by rw [e24, Int.toNat_natCast]; exact hwl _ (by unfold ad; simp; omega))⟩, ?_⟩
      simp only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_apply]
      simp only [r2 20 (by norm_num) (by norm_num) (by norm_num),
        r2 23 (by norm_num) (by norm_num) (by norm_num), r2 9 (by norm_num) (by norm_num) (by norm_num),
        h20, h23, h9]
      norm_num
      refine ⟨hwl _ ?_, hwl _ ?_, hwl _ ?_, hwl _ ?_⟩ <;> omega
    · rw [nbody, mexecs_append, mexecs_append, hm1, hm1d, hm2d]
      simp only [mexecs_cons, mexecs_nil, mexec]
      have e20 := r2 20 (by norm_num) (by norm_num) (by norm_num)
      have e23 := r2 23 (by norm_num) (by norm_num) (by norm_num)
      have e9 := r2 9 (by norm_num) (by norm_num) (by norm_num)
      have e8 := r2 8 (by norm_num) (by norm_num) (by norm_num)
      rw [h20] at e20; rw [h23] at e23; rw [h9] at e9; rw [h8] at e8
      have eA : ((Z : ℤ) + ((k : ℤ) + 1)).natAbs = Z + (k + 1) := by omega
      have eB : ((Z : ℤ) + ((k : ℤ) + 1) + ((Z : ℤ) + ((k : ℤ) + 1))).natAbs = 2 * (Z + (k + 1)) := by
        omega
      have e22 := r2 22 (by norm_num) (by norm_num) (by norm_num)
      generalize hZk : Z + (k + 1) = A at eA eB ⊢
      have hA : 64 ≤ A := by omega
      clear hrd hm2d hm1 hm1d r1 e24 h22' h0
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, e20, e23, e9, eA, eB]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u hu => ?_, fun j hj1 hj2 hj3 => ?_, fun j hj1 hj2 => ?_⟩,
        e22, trivial⟩
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e9]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e8]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e20]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        push_cast; ring
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ hZ64, hZm]
      · have := ad_ge 10 u
        have hu' : ad 10 u < Z := by unfold ad; omega
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (by omega), hout u hu]
      · by_cases hjk : j = k + 1
        · subst hjk
          rw [hZk]
          simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2v, hout k (by omega)]; rfl
        · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2f _ (by omega), hn j hj1 (by omega) hj3]
      · by_cases hjk : j = k + 1
        · subst hjk
          rw [hZk]
          simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          omega
        · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2f _ (by omega), hl j hj1 (by omega)]


/-! ### Copying the tail of the output -/

def obody : List Instr := [.sub 32 31 9] ++ rd 33 10 32 ++ [.store 31 33, .add 31 31 9]

def CO (Z mo : ℕ) (out : List ℤ) (k : ℕ) (m : Mem) : Prop :=
  m 9 = 1 ∧ m 8 = mo ∧ m 20 = Z ∧ m 31 = ((64 + k : ℕ) : ℤ) ∧ m Z = mo ∧
    (∀ u < mo, 64 + k ≤ u + 1 → m (ad 10 u) = out.getD u 0) ∧
    (∀ j, 64 ≤ j → j < 64 + k → m j = out.getD (j - 1) 0) ∧
    (∀ j, 1 ≤ j → j ≤ 63 → j ≤ mo → m (Z + j) = out.getD (j - 1) 0) ∧
    (∀ j, 1 ≤ j → j ≤ 63 → m (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ))

theorem rq_copyOut {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (out : List ℤ)
    (hbig : 64 * out.length + 4096 ≤ Γ) (m₀ : Mem)
    (h0 : CO (16 * out.length + 96) out.length out 0 m₀) (h30 : m₀ 30 = ((out.length - 63 : ℕ) : ℤ)) :
    RQ W (forLoop 30 9 (Block.straight obody)) m₀
      (fun m => CO (16 * out.length + 96) out.length out (out.length - 63) m)
      ((out.length - 63) * (8 + 3) + 1) := by
  set mo := out.length with hmo
  set Z := 16 * mo + 96 with hZ
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  refine (RQ.for (T := 8) (by norm_num) (by norm_num) (by norm_num) (mo - 63)
    (hwl _ (by simp; omega)) (fun k m => CO Z mo out k m) ?_ ?_ h0 h30 h0.1).mono (fun _ h => h.1) le_rfl
  · intro k m v ⟨h9, h8, h20, h31, hZm, hout, hc, hn, hl⟩
    refine ⟨by rw [Function.update_of_ne (by norm_num), h9], by rw [Function.update_of_ne (by norm_num), h8],
      by rw [Function.update_of_ne (by norm_num), h20], by rw [Function.update_of_ne (by norm_num), h31],
      by rw [Function.update_of_ne (by omega), hZm], fun u hu hk => ?_, fun j h1 h2 => ?_,
      fun j h1 h2 h3 => ?_, fun j h1 h2 => ?_⟩
    · rw [Function.update_of_ne (by have := ad_ge 10 u; omega)]; exact hout u hu hk
    · rw [Function.update_of_ne (by omega)]; exact hc j h1 h2
    · rw [Function.update_of_ne (by omega)]; exact hn j h1 h2 h3
    · rw [Function.update_of_ne (by omega)]; exact hl j h1 h2
  · intro k hk m ⟨h9, h8, h20, h31, hZm, hout, hc, hn, hl⟩ h30' _
    have hm1 : mexecs [.sub 32 31 9] m = Function.update m 32 ((63 + k : ℕ) : ℤ) := by
      simp [mexec, h31, h9]; push_cast; ring
    obtain ⟨m1, hm1d⟩ : ∃ m1, Function.update m 32 ((63 + k : ℕ) : ℤ) = m1 := ⟨_, rfl⟩
    have e32 : m1 32 = ((63 + k : ℕ) : ℤ) := by simp [← hm1d]
    have r1 : ∀ a, a ≠ 32 → m1 a = m a := fun a ha => by rw [← hm1d, Function.update_of_ne ha]
    have hrd := rd_eq (v := 33) (j := 10) (i := 32) (by norm_num) (by norm_num) m1 (by rw [e32]; positivity)
    rw [e32, Int.toNat_natCast] at hrd
    obtain ⟨m2, hm2d⟩ : ∃ m2, mexecs (rd 33 10 32) m1 = m2 := ⟨_, rfl⟩
    rw [hm2d] at hrd
    have r2 : ∀ a, a < 62 → a ≠ 32 → a ≠ 33 → m2 a = m a := by
      intro a h1 h2 h3; rw [hrd]; simp [Function.update_apply, h3, r1 a h2]; omega
    have r2v : m2 33 = m (ad 10 (63 + k)) := by
      rw [hrd]; simp [r1 _ (show ad 10 (63 + k) ≠ 32 by have := ad_ge 10 (63 + k); omega)]
    have r2f : ∀ a, 64 ≤ a → m2 a = m a := by
      intro a ha; rw [hrd]; simp [Function.update_apply, r1 a (by omega)]; omega
    have e31 := r2 31 (by norm_num) (by norm_num) (by norm_num)
    have e9 := r2 9 (by norm_num) (by norm_num) (by norm_num)
    have e8 := r2 8 (by norm_num) (by norm_num) (by norm_num)
    have e20 := r2 20 (by norm_num) (by norm_num) (by norm_num)
    have e30 := r2 30 (by norm_num) (by norm_num) (by norm_num)
    rw [h31] at e31; rw [h9] at e9; rw [h8] at e8; rw [h20] at e20
    have hkm : 64 + k ≤ mo := by omega
    refine RQ.str ?_ ?_ (by simp [obody, rd])
    · rw [obody, OKs_append, OKs_append, mexecs_append, hm1, hm1d, hm2d]
      refine ⟨⟨⟨⟨by norm_num, by norm_num, by norm_num, hwl _ (by rw [h31, h9]; omega)⟩, trivial⟩,
        OKs_rd (by norm_num) (by norm_num) (by norm_num) _ hW8 (by rw [e32]; positivity)
          (by rw [e32, Int.toNat_natCast]; exact hwl _ (by unfold ad; simp; omega))⟩, ?_⟩
      simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, hwl _ ?_⟩
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, e31, e9]
      omega
    · rw [obody, mexecs_append, mexecs_append, hm1, hm1d, hm2d]
      simp only [mexecs_cons, mexecs_nil, mexec]
      have eA : (((64 + k : ℕ) : ℤ)).natAbs = 64 + k := by omega
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, e31, e9, eA]
      clear hrd hm2d hm1 hm1d r1 e32 h0
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u hu hk' => ?_, fun j hj1 hj2 => ?_, fun j hj1 hj2 hj3 => ?_,
        fun j hj1 hj2 => ?_⟩, ?_, trivial⟩
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e9]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e8]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e20]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        omega
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (by omega), hZm]
      · have hne : ad 10 u ≠ 64 + k := by unfold ad; omega
        have h64 := ad_ge 10 u
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (ad_ge 10 u), hout u hu (by omega)]
      · by_cases hjk : j = 64 + k
        · subst hjk
          simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2v, hout _ (by omega) (by omega)]; congr 1; omega
        · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2f _ (by omega), hc j hj1 (by omega)]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (by omega), hn j hj1 hj2 hj3]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (by omega), hl j hj1 hj2]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e30]

/-! ### The final chain through the nodes -/

def chain : ℕ → List Instr
  | 0 => []
  | J + 1 => [.load (J + 1) 0, .add 0 0 0, .load 0 0] ++ chain J

theorem chain_eq (Z : ℕ) (hZ : 64 ≤ Z) : ∀ J, J ≤ 63 → ∀ m : Mem, m 0 = ((Z + J : ℕ) : ℤ) →
    (∀ j, 1 ≤ j → j ≤ J → m (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ)) →
    mexecs (chain J) m 0 = Z ∧ (∀ j, 1 ≤ j → j ≤ J → mexecs (chain J) m j = m (Z + j)) ∧
      (∀ a, J < a → mexecs (chain J) m a = m a)
  | 0, _, m, h0, _ => ⟨by simpa [chain] using h0, fun j h1 h2 => by omega, fun a _ => rfl⟩
  | J + 1, hJ, m, h0, hl => by
    have eA : (m 0).natAbs = Z + (J + 1) := by rw [h0]; omega
    have hm3 : mexecs [.load (J + 1) 0, .add 0 0 0, .load 0 0] m =
        Function.update (Function.update m (J + 1) (m (Z + (J + 1)))) 0 ((Z + J : ℕ) : ℤ) := by
      simp only [mexecs_cons, mexecs_nil, mexec]
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, eA, Function.update_idem]
      have eB : (m 0 + m 0).natAbs = 2 * (Z + (J + 1)) := by rw [h0]; omega
      rw [eB, hl (J + 1) (by omega) le_rfl]
      congr 2
    obtain ⟨m3, hm3d⟩ : ∃ m3, Function.update (Function.update m (J + 1) (m (Z + (J + 1)))) 0
        ((Z + J : ℕ) : ℤ) = m3 := ⟨_, rfl⟩
    have r3 : ∀ a, a ≠ 0 → a ≠ J + 1 → m3 a = m a := fun a h1 h2 => by
      rw [← hm3d, Function.update_of_ne h1, Function.update_of_ne h2]
    obtain ⟨i0, i1, i2⟩ := chain_eq Z hZ J (by omega) m3 (by rw [← hm3d, Function.update_self])
      (fun j h1 h2 => by rw [r3 _ (by omega) (by omega)]; exact hl j h1 (by omega))
    simp only [chain, mexecs_append, hm3, hm3d]
    refine ⟨i0, fun j h1 h2 => ?_, fun a ha => ?_⟩
    · by_cases hj : j = J + 1
      · subst hj; rw [i2 _ (by omega), ← hm3d, Function.update_of_ne (by omega), Function.update_self]
      · rw [i1 j h1 (by omega), r3 _ (by omega) (by omega)]
    · rw [i2 a (by omega), r3 a (by omega) (by omega)]

theorem chain_ok {W : ℕ} (Z : ℕ) (hZ : 64 ≤ Z) (hW : wordLen ((2 * (Z + 63) : ℕ) : ℤ) ≤ W) :
    ∀ J, J ≤ 63 → ∀ m : Mem, m 0 = ((Z + J : ℕ) : ℤ) →
    (∀ j, 1 ≤ j → j ≤ J → m (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ)) → OKs W (chain J) m
  | 0, _, _, _, _ => by simp [chain]
  | J + 1, hJ, m, h0, hl => by
    rw [chain, OKs_append]
    have eA : (m 0).natAbs = Z + (J + 1) := by rw [h0]; omega
    refine ⟨?_, ?_⟩
    · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
      refine ⟨⟨by omega, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num, by norm_num⟩
      rw [Function.update_of_ne (by omega), h0]
      refine le_trans (wordLen_mono ?_) hW; omega
    · have hm3 : mexecs [.load (J + 1) 0, .add 0 0 0, .load 0 0] m =
          Function.update (Function.update m (J + 1) (m (Z + (J + 1)))) 0 ((Z + J : ℕ) : ℤ) := by
        simp only [mexecs_cons, mexecs_nil, mexec]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne, eA, Function.update_idem]
        have eB : (m 0 + m 0).natAbs = 2 * (Z + (J + 1)) := by rw [h0]; omega
        rw [eB, hl (J + 1) (by omega) le_rfl]
        congr 2
      rw [hm3]
      exact chain_ok Z hZ hW J (by omega) _ (by rw [Function.update_self])
        (fun j h1 h2 => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hl j h1 (by omega))


/-! ### The whole epilogue -/

def epiFinal : List Instr := [.const 34 63, .add 0 20 34] ++ chain 63 ++ [.load 0 0]

def epi : Block :=
  (Block.straight epi1).seq ((forLoop 22 9 (Block.straight nbody)).seq
    ((Block.straight [.const 29 63, .sub 30 8 29]).seq
      ((Block.ite 30 Block.skip (Block.straight [.const 30 0])).seq
        ((Block.straight [.const 31 64]).seq ((forLoop 30 9 (Block.straight obody)).seq
          (Block.straight epiFinal))))))

def epiCost (mo : ℕ) : ℕ := 8 + ((63 * (12 + 3) + 1) + (2 + (2 + (1 + (((mo - 63) * (8 + 3) + 1) + 192)))))

theorem chain_length : ∀ J, (chain J).length = 3 * J
  | 0 => rfl
  | J + 1 => by simp [chain, chain_length J]; ring

theorem rq_epi {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (out : List ℤ)
    (hbig : 64 * out.length + 4096 ≤ Γ) (m₀ : Mem) (h8 : m₀ 8 = out.length)
    (hout : ∀ u < out.length, m₀ (ad 10 u) = out.getD u 0) :
    RQ W epi m₀ (fun m => m 0 = out.length ∧ ∀ i < out.length, m (i + 1) = out.getD i 0)
      (epiCost out.length) := by
  set mo := out.length with hmo
  set Z := 16 * mo + 96 with hZ
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  have hZ64 : 64 ≤ Z := by omega
  unfold epi epiCost
  refine RQ.seq (Q₁ := fun m => NI Z mo out 0 m ∧ m 22 = 63) (RQ.str ?_ ?_ (by simp [epi1])) ?_
  · simp only [epi1, OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8]
    refine ⟨⟨by norm_num, wl_small hW8 (by norm_num)⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩,
      ⟨by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩,
      ⟨by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, wl_small hW8 (by norm_num)⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩⟩
  · simp only [epi1, mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8]
    have eZ : ((mo : ℤ) * 16 + 96).natAbs = Z := by omega
    rw [eZ]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u hu => ?_, fun j h1 h2 _ => by omega, fun j h1 h2 => by omega⟩, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]; omega
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]; norm_num
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8]
    · have h64 := ad_ge 10 u
      have hu' : ad 10 u < Z := by unfold ad; omega
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      exact hout u hu
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  intro m1 ⟨hN1, h22⟩
  refine RQ.seq (rq_nodes hW8 hΓ out hbig m1 hN1 h22) fun m2 hN2 => ?_
  obtain ⟨h9, h8', h20, h23, hZm, hout2, hn2, hl2⟩ := hN2
  refine RQ.seq (Q₁ := fun m => m = Function.update (Function.update m2 29 63) 30 ((mo : ℤ) - 63))
    (RQ.str ?_ ?_ le_rfl) ?_
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8']
    exact ⟨⟨by norm_num, wl_small hW8 (by norm_num)⟩, by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩
  · simp only [mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8']
    rfl
  rintro m3 rfl
  refine RQ.seq (Q₁ := fun m => m = Function.update (Function.update m2 29 63) 30 ((mo - 63 : ℕ) : ℤ))
    (RQ.ite (by norm_num) (fun hp => RQ.skip ?_ _) (fun hp => RQ.str ?_ ?_ le_rfl)) ?_
  · simp only [Function.update_self] at hp; congr 1; omega
  · simp [IOK]; omega
  · simp only [Function.update_self] at hp
    simp only [mexecs_cons, mexecs_nil, mexec, Function.update_idem]; congr 1; omega
  rintro m4 rfl
  refine RQ.seq (Q₁ := fun m => CO Z mo out 0 m ∧ m 30 = ((mo - 63 : ℕ) : ℤ))
    (RQ.str (by simp [IOK]; exact wl_small hW8 (by norm_num)) ?_ le_rfl) ?_
  · simp only [mexecs_cons, mexecs_nil, mexec]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u hu _ => ?_, fun j h1 h2 => by omega, fun j h1 h2 h3 => ?_,
      fun j h1 h2 => ?_⟩, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h9]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8']; rfl
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h20]; rfl
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]; norm_num
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hZm
    · have h64 := ad_ge 10 u
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hout2 u hu
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      exact hn2 j h1 h2 h3
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      exact hl2 j h1 h2
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  intro m5 ⟨hC5, h30⟩
  refine RQ.seq (rq_copyOut hW8 hΓ out hbig m5 hC5 h30) fun m6 hC6 => ?_
  obtain ⟨_, _, h20', _, hZm6, _, hc6, hn6, hl6⟩ := hC6
  -- final chain
  have hm7 : mexecs [.const 34 63, .add 0 20 34] m6 =
      Function.update (Function.update m6 34 63) 0 ((Z + 63 : ℕ) : ℤ) := by
    simp only [mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h20']
    push_cast; rfl
  obtain ⟨m7, hm7d⟩ : ∃ m7, Function.update (Function.update m6 34 63) 0 ((Z + 63 : ℕ) : ℤ) = m7 :=
    ⟨_, rfl⟩
  have r7 : ∀ a, a ≠ 0 → a ≠ 34 → m7 a = m6 a := fun a h1 h2 => by
    rw [← hm7d, Function.update_of_ne h1, Function.update_of_ne h2]
  have h70 : m7 0 = ((Z + 63 : ℕ) : ℤ) := by rw [← hm7d, Function.update_self]
  have hl7 : ∀ j, 1 ≤ j → j ≤ 63 → m7 (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ) := fun j h1 h2 => by
    rw [r7 _ (by omega) (by omega)]; exact hl6 j h1 h2
  obtain ⟨c0, c1, c2⟩ := chain_eq Z hZ64 63 le_rfl m7 h70 hl7
  refine RQ.str ?_ ?_ (by simp [epiFinal, chain_length])
  · rw [epiFinal, OKs_append, OKs_append, mexecs_append, hm7, hm7d]
    refine ⟨⟨?_, chain_ok Z hZ64 (hwl _ (by simp; omega)) 63 le_rfl m7 h70 hl7⟩, by simp [IOK]⟩
    simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h20']
    exact ⟨⟨by norm_num, wl_small hW8 (by norm_num)⟩, by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩
  · rw [epiFinal, mexecs_append, mexecs_append, hm7, hm7d]
    simp only [mexecs_cons, mexecs_nil, mexec]
    have e0 : (mexecs (chain 63) m7 0).natAbs = Z := by rw [c0]; simp
    rw [e0, c2 Z (by omega), r7 _ (by omega) (by omega), hZm6]
    refine ⟨by simp; rfl, fun i hi => ?_⟩
    rw [Function.update_of_ne (by omega)]
    by_cases hi63 : i + 1 ≤ 63
    · rw [c1 (i + 1) (by omega) hi63, r7 _ (by omega) (by omega), hn6 (i + 1) (by omega) hi63 (by omega)]
      rfl
    · rw [c2 _ (by omega), r7 _ (by omega) (by omega), hc6 (i + 1) (by omega) (by omega)]
      rfl


/-! ### The prologue from the initial memory -/

theorem rq_pro {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (inp : List ℤ)
    (hL : 2 ≤ inp.length) (hhead : inp.getD 0 0 = ((inp.length - 1 : ℕ) : ℤ))
    (hbig : inp.length ^ 8 + 64 ≤ Γ) :
    RQ W (Block.straight (pro1 ++ saveLoop 62 ++ pro2)) (initMem inp)
      (fun m => CI (inp.length ^ 8) inp 0 m ∧ m 5 = inp.length ∧ m 9 = 1) 200 := by
  set L := inp.length with hLd
  set X := L ^ 8 with hXd
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  have hX64 : 64 ≤ X := by
    have : 2 ^ 8 ≤ L ^ 8 := Nat.pow_le_pow_left hL 8
    omega
  have hXL : 64 + 16 * L + 16 ≤ X := by
    have h1 : L * 2 ^ 7 ≤ L ^ 8 := by
      rw [show L ^ 8 = L * L ^ 7 by ring]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 7)
    omega
  have hL2 : L ^ 2 ≤ X := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hL4 : L ^ 4 ≤ X := Nat.pow_le_pow_right (by omega) (by norm_num)
  have i0 : initMem inp 0 = (L : ℤ) := rfl
  have i1 : initMem inp 1 = ((L - 1 : ℕ) : ℤ) := hhead
  have iS : ∀ a, 1 ≤ a → initMem inp a = inp.getD (a - 1) 0 := by
    intro a ha; obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩; rfl
  -- after `pro1`
  have hp1 : mexecs pro1 (initMem inp) = Function.update (Function.update (Function.update
      (initMem inp) 0 (X : ℤ)) X ((L - 1 : ℕ) : ℤ)) 1 1 := by
    simp only [pro1, mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, Function.update_idem, i0, i1]
    have e : ((L : ℤ) * L * (L * L) * (L * L * (L * L))) = (X : ℤ) := by rw [hXd]; push_cast; ring
    rw [e, Int.natAbs_natCast]
  obtain ⟨m1, hm1⟩ : ∃ m1, Function.update (Function.update (Function.update
      (initMem inp) 0 (X : ℤ)) X ((L - 1 : ℕ) : ℤ)) 1 1 = m1 := ⟨_, rfl⟩
  have m1_0 : m1 0 = X := by rw [← hm1]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have m1_1 : m1 1 = 1 := by rw [← hm1, Function.update_self]
  have m1_X : m1 X = ((L - 1 : ℕ) : ℤ) := by
    rw [← hm1]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have m1_o : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ X → m1 a = initMem inp a := fun a h0 h1 hX => by
    rw [← hm1, Function.update_of_ne h1, Function.update_of_ne hX, Function.update_of_ne h0]
  have hs := saveLoop_eq X hX64 62 le_rfl m1 m1_0 m1_1
  obtain ⟨m2, hm2⟩ : ∃ m2, mexecs (saveLoop 62) m1 = m2 := ⟨_, rfl⟩
  rw [hm2] at hs
  have m2_0 : m2 0 = ((X + 62 : ℕ) : ℤ) := by rw [hs]; simp
  have m2_s : ∀ a, X + 1 ≤ a → a ≤ X + 62 → m2 a = m1 (a - X + 1) := by
    intro a h1 h2; rw [hs]; simp only; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
  have m2_o : ∀ a, a ≠ 0 → (a < X + 1 ∨ X + 62 < a) → m2 a = m1 a := by
    intro a h0 h1; rw [hs]; simp only; rw [if_neg h0, if_neg (by omega)]
  refine RQ.str ?_ ?_ (by simp [pro1, pro2, saveLoop])
  · rw [OKs_append, OKs_append, mexecs_append, hp1, hm1, hm2]
    refine ⟨⟨?_, saveLoop_ok hW8 X hX64 (hwl _ (by simp; omega)) 62 le_rfl m1 m1_0 m1_1⟩, ?_⟩
    · simp only [pro1, OKs_cons, OKs_nil, IOK, mexec, and_true]
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, i0]
      refine ⟨⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩, ⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩,
        ⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by simp; omega⟩
      · have : ((L : ℤ) * L).natAbs = L ^ 2 := by rw [Int.natAbs_mul]; simp; ring
        omega
      · have : ((L : ℤ) * L * (L * L)).natAbs = L ^ 4 := by
          rw [show ((L : ℤ) * L * (L * L)) = ((L ^ 4 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        omega
      · have : ((L : ℤ) * L * (L * L) * (L * L * (L * L))).natAbs = X := by
          rw [show ((L : ℤ) * L * (L * L) * (L * L * (L * L))) = ((X : ℕ) : ℤ) by rw [hXd]; push_cast; ring,
            Int.natAbs_natCast]
        omega
    · simp only [pro2, OKs_cons, OKs_nil, IOK, mexec, and_true]
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, m2_0]
      have eX : ((X + 62 : ℕ) : ℤ) - 62 = X := by push_cast; ring
      rw [eX, Int.natAbs_natCast, m2_o X (by omega) (by omega), m1_X]
      refine ⟨⟨by norm_num, wl_small hW8 (by norm_num)⟩, ⟨by norm_num, by norm_num, by norm_num, hwl _ (by simp; omega)⟩,
        ⟨by norm_num, by norm_num⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩,
        ⟨by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩, ⟨by norm_num, by simp; omega⟩,
        ⟨by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩⟩
  · rw [mexecs_append, mexecs_append, hp1, hm1, hm2]
    simp only [pro2, mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, m2_0]
    have eX : ((X + 62 : ℕ) : ℤ) - 62 = X := by push_cast; ring
    rw [eX, Int.natAbs_natCast, m2_o X (by omega) (by omega), m1_X]
    refine ⟨⟨?_, ?_, fun i hi hk => by omega, fun i hi => ?_⟩, ?_, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · have hs1 : 64 ≤ src X i := by unfold src; split_ifs <;> omega
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      unfold src
      split_ifs with h63
      · by_cases hi0 : i = 0
        · subst hi0; rw [m2_o _ (by omega) (by omega)]; simp [m1_X, ← hhead]
        · rw [m2_s _ (by omega) (by omega), m1_o _ (by omega) (by omega) (by omega), iS _ (by omega)]
          congr 1; omega
      · rw [m2_o _ (by omega) (by omega), m1_o _ (by omega) (by omega) (by omega), iS _ (by omega)]
        rfl
    · push_cast; omega
    · trivial


/-! ### The harness -/

def harness (Body : Block) : Block :=
  (Block.straight (pro1 ++ saveLoop 62 ++ pro2)).seq (copyIn.seq (Body.seq epi))

theorem harness_noRand {Body : Block} (h : Body.NoRand) : (harness Body).NoRand := by
  have hs : ∀ l : List Instr, (∀ d, Instr.rand d ∉ l) → (Block.straight l).NoRand :=
    fun l hl => Block.noRand_straight hl
  have hsave : ∀ t d, Instr.rand d ∉ saveLoop t := by
    intro t d; induction t with
    | zero => simp [saveLoop]
    | succ t ih => simp [saveLoop, ih]
  have hchain : ∀ t d, Instr.rand d ∉ chain t := by
    intro t d; induction t with
    | zero => simp [chain]
    | succ t ih => simp [chain, ih]
  have hrd : ∀ v j i d, Instr.rand d ∉ rd v j i := by intro v j i d; simp [rd]
  refine (hs _ ?_).seq ((noRand_forLoop (((hs _ (by simp)).seq ((Block.NoRand.ite (hs _ (by simp))
    (hs _ (by simp))).seq (hs _ ?_))))).seq (h.seq ?_))
  · intro d; simp [pro1, pro2, hsave]
  · intro d; simp [wr]
  · unfold epi
    refine (hs _ (by simp [epi1])).seq ((noRand_forLoop (hs _ ?_)).seq ((hs _ (by simp)).seq
      ((Block.NoRand.ite Block.noRand_skip (hs _ (by simp))).seq ((hs _ (by simp)).seq
        ((noRand_forLoop (hs _ ?_)).seq (hs _ ?_))))))
    · intro d; simp [nbody, rd]
    · intro d; simp [obody, rd]
    · intro d; simp [epiFinal, hchain]

theorem outputOf_eq {c : Config} {out : List ℤ} (h0 : c.mem 0 = out.length)
    (h : ∀ i < out.length, c.mem (i + 1) = out.getD i 0) : outputOf c = out := by
  unfold outputOf
  rw [h0, Int.toNat_natCast]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [h i h2]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem harness_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (Body : Block) (TB : ℕ)
    (inp out : List ℤ) (hL : 2 ≤ inp.length) (hhead : inp.getD 0 0 = ((inp.length - 1 : ℕ) : ℤ))
    (hinp : ∀ w ∈ inp, w.natAbs ≤ Γ) (hbig : inp.length ^ 8 + 2 * inp.length + 64 ≤ Γ)
    (hbigO : 64 * out.length + 4096 ≤ Γ)
    (hbody : ∀ m₀, (∀ i < inp.length, m₀ (ad 0 i) = inp.getD i 0) →
      RQ W Body m₀ (fun m => m 8 = out.length ∧ ∀ u < out.length, m (ad 10 u) = out.getD u 0) TB) :
    Outputs (harness Body).toProgram blankTape inp out ∧
      CostWithin (harness Body).toProgram blankTape inp
        ((200 + ((inp.length * (11 + 3) + 1) + (TB + epiCost out.length))) * κ W : ℕ) := by
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  have hX : 64 + 16 * inp.length + 16 ≤ inp.length ^ 8 := by
    have h1 : inp.length * 2 ^ 7 ≤ inp.length ^ 8 := by
      rw [show inp.length ^ 8 = inp.length * inp.length ^ 7 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 7)
    omega
  have hR : RQ W (harness Body) (initMem inp)
      (fun m => m 0 = out.length ∧ ∀ i < out.length, m (i + 1) = out.getD i 0)
      (200 + ((inp.length * (11 + 3) + 1) + (TB + epiCost out.length))) := by
    refine RQ.seq (rq_pro hW8 hΓ inp hL hhead (by omega)) fun m1 ⟨hC, h5, h9⟩ => ?_
    refine RQ.seq (RQ.ofHT (ht_copyIn hW8 hΓ _ inp hX (by omega)) ⟨hC, h5, h9⟩) fun m2 hC2 => ?_
    refine RQ.seq (hbody m2 fun i hi => hC2.2.2.1 i hi (by omega)) fun m3 ⟨h8, hout⟩ => ?_
    exact rq_epi hW8 hΓ out hbigO m3 h8 hout
  have hb : Bnd W (initMem inp) := by
    refine ⟨hW8, fun a => ?_⟩
    rcases a with _ | b
    · exact hwl _ (by simp [initMem]; omega)
    · show wordLen (inp.getD b 0) ≤ W
      rcases Nat.lt_or_ge b inp.length with hb | hb
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
        exact hwl _ (hinp _ (List.getElem_mem hb))
      · rw [List.getD_eq_default _ _ hb]; exact hwl _ (by simp)
  obtain ⟨c', ⟨h0, hq⟩, ho, hc⟩ := hR.toProgram hb
  exact ⟨outputOf_eq h0 hq ▸ ho, hc⟩

end SubsetSumPartialMatch.SubsetSum.C32


