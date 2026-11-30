-- Prove2me | Definitions.hex_b4.hex_19.Def_SubsetSumPartialMatch_SubsetSum_PRELib_A
-- name    : SubsetSumPartialMatch_SubsetSum_PRELib_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:13:00.388721+00:00
-- url     : https://prove2.me/theorems/b419cad9-5118-4df1-8ca8-91e7216a26b5
-- title:
--   PRE library A: cost-annotated Hoare logic for the log-cost RAM, subset-sum lists with dedup tables
-- statement:
--   Supporting library for the deterministic preprocessing step of Theorem 2.2 (pp. 10-11). It contains: (1) a Hoare logic with explicit costs for straight-line code, branches and counted loops on the logarithmic-cost RAM, where every memory word stays below a bound $\Gamma$ and each instruction therefore costs at most $(W+2)^2$; (2) a mathematical model of subset-sum lists, namely the set $SS(z,[lo,hi))$ of subset sums together with the invariant `Good` (all distinct sums of a block occur exactly once, each with the bit mask of one witness); (3) the RAM routine `extBlock` and its specification. That routine extends such a list one coordinate at a time and removes duplicates through a direct-address table indexed by $s+X+D$.
-- source:
--   Subset Sum via Partial Match, proof of Theorem 2.2, pp. 10-11 (few-sums case: [AKKN16, Lemma 3.2])

import Mathlib
import Definitions.hex_14.hex_82.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Growth
import Definitions.hex_28.hex_c1.Def_SubsetSumPartialMatch_SubsetSum_Thm22Iface


/-!
# C32 part A: a cost-bounded Hoare logic for deterministic RAM code

All memory words are kept below a word length `W` (`Bnd W`); every instruction then costs at most
`κ W = (W + 2)²`, so costs become instruction counts. Registers are the cells `< 64`; arrays
`j < 16` live at the constant base `64`, element `i` of array `j` at `ad j i = 64 + 16 i + j`.
-/

namespace SubsetSumPartialMatch.SubsetSum.PRE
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

end SubsetSumPartialMatch.SubsetSum.PRE


/-!
# PRE part C: the mathematical model of the dedup list extension
-/

namespace SubsetSumPartialMatch.SubsetSum.PRE
open SubsetSumPartialMatch.SubsetSum

/-- Subset sums of `zz` over index sets `S ⊆ [lo, hi)`. -/
def SS (zz : ℕ → ℤ) (lo hi : ℕ) : Finset ℤ :=
  (Finset.Ico lo hi).powerset.image (fun S => ∑ j ∈ S, zz j)

def stepAcc (zi P : ℤ) (acc : List (ℤ × ℤ)) (e : ℤ × ℤ) : List (ℤ × ℤ) :=
  if (e.1 + zi) ∈ acc.map Prod.fst then acc else acc ++ [(e.1 + zi, e.2 + P)]

def extOne (zi P : ℤ) (L : List (ℤ × ℤ)) : List (ℤ × ℤ) := L.foldl (stepAcc zi P) L

/-- The list holds exactly the subset sums of `[lo, i)`, each once, with a mask of a witness. -/
def Good (zz : ℕ → ℤ) (lo i : ℕ) (L : List (ℤ × ℤ)) : Prop :=
  (L.map Prod.fst).Nodup ∧
  (∀ e ∈ L, ∃ S ⊆ Finset.Ico lo i, e.1 = ∑ j ∈ S, zz j ∧ e.2 = ∑ j ∈ S, (2 : ℤ) ^ j) ∧
  (∀ S ⊆ Finset.Ico lo i, (∑ j ∈ S, zz j) ∈ L.map Prod.fst)

theorem good_init (zz : ℕ → ℤ) (lo : ℕ) : Good zz lo lo [(0, 0)] := by
  refine ⟨by simp, ?_, ?_⟩
  · intro e he
    simp at he; subst he
    exact ⟨∅, by simp, by simp, by simp⟩
  · intro S hS
    simp at hS; subst hS; simp

theorem foldl_stepAcc_sub (zi P : ℤ) : ∀ (l acc : List (ℤ × ℤ)), ∀ e ∈ acc,
    e ∈ l.foldl (stepAcc zi P) acc
  | [], acc, e, he => he
  | x :: l, acc, e, he => by
    simp only [List.foldl_cons]
    apply foldl_stepAcc_sub zi P l
    unfold stepAcc; split_ifs
    · exact he
    · exact List.mem_append_left _ he

theorem foldl_stepAcc_prefix (zi P : ℤ) : ∀ (l acc : List (ℤ × ℤ)),
    acc <+: l.foldl (stepAcc zi P) acc
  | [], acc => List.prefix_refl _
  | x :: l, acc => by
    simp only [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (foldl_stepAcc_prefix zi P l _)
    unfold stepAcc; split_ifs
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

theorem foldl_stepAcc_nodup (zi P : ℤ) : ∀ (l acc : List (ℤ × ℤ)), (acc.map Prod.fst).Nodup →
    ((l.foldl (stepAcc zi P) acc).map Prod.fst).Nodup
  | [], acc, h => h
  | x :: l, acc, h => by
    simp only [List.foldl_cons]
    apply foldl_stepAcc_nodup zi P l
    unfold stepAcc; split_ifs with hx
    · exact h
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hx ha

theorem foldl_stepAcc_mem (zi P : ℤ) : ∀ (l acc : List (ℤ × ℤ)), ∀ e ∈ l.foldl (stepAcc zi P) acc,
    e ∈ acc ∨ ∃ x ∈ l, e = (x.1 + zi, x.2 + P)
  | [], acc, e, he => Or.inl he
  | x :: l, acc, e, he => by
    simp only [List.foldl_cons] at he
    rcases foldl_stepAcc_mem zi P l _ e he with h | ⟨y, hy, rfl⟩
    · unfold stepAcc at h; split_ifs at h
      · exact Or.inl h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr ⟨x, by simp, h⟩
    · exact Or.inr ⟨y, by simp [hy], rfl⟩

theorem foldl_stepAcc_cover (zi P : ℤ) : ∀ (l acc : List (ℤ × ℤ)), ∀ x ∈ l,
    x.1 + zi ∈ (l.foldl (stepAcc zi P) acc).map Prod.fst
  | [], acc, x, hx => by simp at hx
  | y :: l, acc, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have : x.1 + zi ∈ (stepAcc zi P acc x).map Prod.fst := by
        unfold stepAcc; split_ifs with h
        · exact h
        · simp
      obtain ⟨e, he, he1⟩ := List.mem_map.1 this
      exact List.mem_map.2 ⟨e, foldl_stepAcc_sub zi P l _ e he, he1⟩
    · exact foldl_stepAcc_cover zi P l _ x hx

theorem good_ext {zz : ℕ → ℤ} {lo i : ℕ} {L : List (ℤ × ℤ)} (h : Good zz lo i L) (hi : lo ≤ i) :
    Good zz lo (i + 1) (extOne (zz i) ((2 : ℤ) ^ i) L) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsub : Finset.Ico lo i ⊆ Finset.Ico lo (i + 1) := Finset.Ico_subset_Ico le_rfl (by omega)
  refine ⟨foldl_stepAcc_nodup _ _ L L h1, ?_, ?_⟩
  · intro e he
    rcases foldl_stepAcc_mem _ _ L L e he with he | ⟨x, hx, rfl⟩
    · obtain ⟨S, hS, e1, e2⟩ := h2 e he
      exact ⟨S, hS.trans hsub, e1, e2⟩
    · obtain ⟨S, hS, e1, e2⟩ := h2 x hx
      have hiS : i ∉ S := fun hm => by have := hS hm; simp at this
      refine ⟨insert i S, ?_, ?_, ?_⟩
      · intro j hj; rcases Finset.mem_insert.1 hj with rfl | hj
        · simp; omega
        · exact hsub (hS hj)
      · rw [Finset.sum_insert hiS, e1]; ring
      · rw [Finset.sum_insert hiS, e2]; ring
  · intro S hS
    by_cases hiS : i ∈ S
    · have hS' : S.erase i ⊆ Finset.Ico lo i := by
        intro j hj
        have := hS (Finset.mem_of_mem_erase hj)
        have hne := Finset.ne_of_mem_erase hj
        simp at this ⊢; omega
      obtain ⟨x, hx, hx1⟩ := List.mem_map.1 (h3 _ hS')
      have := foldl_stepAcc_cover (zz i) ((2 : ℤ) ^ i) L L x hx
      rw [hx1] at this
      rw [← Finset.sum_erase_add _ _ hiS]
      exact this
    · have hS' : S ⊆ Finset.Ico lo i := by
        intro j hj
        have := hS hj
        have hne : j ≠ i := fun h => hiS (h ▸ hj)
        simp at this ⊢; omega
      obtain ⟨x, hx, hx1⟩ := List.mem_map.1 (h3 _ hS')
      exact List.mem_map.2 ⟨x, foldl_stepAcc_sub _ _ L L x hx, hx1⟩

theorem good_sums {zz : ℕ → ℤ} {lo i : ℕ} {L : List (ℤ × ℤ)} (h : Good zz lo i L) :
    (L.map Prod.fst).toFinset = SS zz lo i := by
  ext s
  simp only [List.mem_toFinset, SS, Finset.mem_image, Finset.mem_powerset]
  constructor
  · intro hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    obtain ⟨S, hS, e1, _⟩ := h.2.1 e he
    exact ⟨S, hS, e1.symm⟩
  · rintro ⟨S, hS, rfl⟩
    exact h.2.2 S hS

theorem good_length {zz : ℕ → ℤ} {lo i : ℕ} {L : List (ℤ × ℤ)} (h : Good zz lo i L) :
    L.length = (SS zz lo i).card := by
  rw [← good_sums h, List.toFinset_card_of_nodup h.1, List.length_map]

/-! ## Cardinality bounds -/

theorem SS_card_le (zz : ℕ → ℤ) (lo hi : ℕ) : (SS zz lo hi).card ≤ 2 ^ (hi - lo) := by
  unfold SS
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_powerset, Nat.card_Ico]

open Pointwise in
theorem SS_card_le_mul (zz : ℕ → ℤ) {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (SS zz lo hi).card ≤ (SS zz lo mid).card * 2 ^ (hi - mid) := by
  have hsub : SS zz lo hi ⊆ SS zz lo mid + SS zz mid hi := by
    intro s hs
    simp only [SS, Finset.mem_image, Finset.mem_powerset] at hs
    obtain ⟨S, hS, rfl⟩ := hs
    rw [Finset.mem_add]
    refine ⟨∑ j ∈ S.filter (· < mid), zz j, ?_, ∑ j ∈ S.filter (fun j => ¬ j < mid), zz j, ?_, ?_⟩
    · simp only [SS, Finset.mem_image, Finset.mem_powerset]
      refine ⟨S.filter (· < mid), fun j hj => ?_, rfl⟩
      simp only [Finset.mem_filter] at hj
      have := hS hj.1; simp at this ⊢; omega
    · simp only [SS, Finset.mem_image, Finset.mem_powerset]
      refine ⟨S.filter (fun j => ¬ j < mid), fun j hj => ?_, rfl⟩
      simp only [Finset.mem_filter] at hj
      have := hS hj.1; simp at this ⊢; omega
    · exact Finset.sum_filter_add_sum_filter_not S (· < mid) zz
  refine (Finset.card_le_card hsub).trans (Finset.card_add_le.trans ?_)
  exact Nat.mul_le_mul_left _ (SS_card_le zz mid hi)

/-! ## The padded instance -/

/-- The instance extended by zeros. -/
def zext {n : ℕ} (z : Fin n → ℤ) (j : ℕ) : ℤ := if h : j < n then z ⟨j, h⟩ else 0

theorem zext_eq_padZ {n : ℕ} (z : Fin n → ℤ) (i : Fin (padLen n)) : padZ z i = zext z i.val := by
  unfold padZ zext; rfl

theorem prefixSums_padZ {n : ℕ} (z : Fin n → ℤ) :
    prefixSums (padZ z) = SS (zext z) 0 (padLen n / 3) := by
  ext s
  simp only [prefixSums, SS, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map ⟨Fin.val, Fin.val_injective⟩, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      have := hS hi; simp at this ⊢; exact this
    · rw [Finset.sum_map]; simp [zext_eq_padZ]
  · rintro ⟨T, hT, rfl⟩
    have hlt : ∀ j ∈ T, j < padLen n := by
      intro j hj; have := hT hj; simp at this
      have : padLen n / 3 ≤ padLen n := Nat.div_le_self _ _
      omega
    refine ⟨Finset.univ.filter (fun i : Fin (padLen n) => i.val ∈ T), ?_, ?_⟩
    · intro i hi; simp at hi ⊢; have := hT hi; simp at this; exact this
    · have : T = (Finset.univ.filter (fun i : Fin (padLen n) => i.val ∈ T)).map
          ⟨Fin.val, Fin.val_injective⟩ := by
        ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hj; exact ⟨⟨j, hlt j hj⟩, hj, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
      conv_rhs => rw [this]
      rw [Finset.sum_map]; simp [zext_eq_padZ]

theorem Nsum_padZ {n : ℕ} (z : Fin n → ℤ) : Nsum (padZ z) = (SS (zext z) 0 (padLen n / 3)).card := by
  unfold Nsum; rw [prefixSums_padZ]

theorem sum_padZ_natAbs {n : ℕ} (z : Fin n → ℤ) :
    ∑ i, (padZ z i).natAbs = ∑ i, (z i).natAbs := by
  have hn : n ≤ padLen n := by unfold padLen; omega
  have e1 : ∑ i, (padZ z i).natAbs = ∑ j ∈ Finset.range (padLen n), (zext z j).natAbs := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (zext z j).natAbs)]
    simp [zext_eq_padZ]
  have e2 : ∑ i, (z i).natAbs = ∑ j ∈ Finset.range n, (zext z j).natAbs := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (zext z j).natAbs)]
    simp [zext]
  rw [e1, e2, ← Finset.sum_range_add_sum_Ico _ hn]
  rw [Finset.sum_eq_zero (s := Finset.Ico n (padLen n)) (fun j hj => by
    simp at hj; simp [zext, show ¬ j < n by omega]), add_zero]

end SubsetSumPartialMatch.SubsetSum.PRE


/-!
# PRE part D: the dedup list extension block
-/

namespace SubsetSumPartialMatch.SubsetSum.PRE
open SubsetSumPartialMatch.SubsetSum

/-! ## Local specs of the array macros -/

theorem rd_spec {v j i : ℕ} (hv : v < 62) (hi : i < 62) (m : Mem) (h0 : 0 ≤ m i) :
    mexecs (rd v j i) m v = m (ad j (m i).toNat) ∧
      Fr [v, 62, 63] [] m (mexecs (rd v j i) m) := by
  rw [rd_eq hv hi m h0]
  refine ⟨by simp, fun a ha _ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
  simp [Function.update_apply, ha.1, ha.2.1, ha.2.2]

theorem wr_spec {j i v : ℕ} (hv : v < 62) (hi : i < 62) (m : Mem) (h0 : 0 ≤ m i) :
    mexecs (wr j i v) m (ad j (m i).toNat) = m v ∧
      ∀ a, a ≠ 62 → a ≠ 63 → a ≠ ad j (m i).toNat → mexecs (wr j i v) m a = m a := by
  rw [wr_eq hv hi m h0]
  refine ⟨by simp, fun a h1 h2 h3 => ?_⟩
  simp [Function.update_apply, h1, h2, h3]

theorem Fr.cells {rs js : List ℕ} {m m' : Mem} (h : Fr rs js m m') {a : ℕ} (ha : a ∉ rs)
    (hj : ∀ j ∈ js, ∀ i, a ≠ ad j i) : m' a = m a := h a ha hj

/-! ## Representation of a list and its table -/

def LRep (jS jM : ℕ) (L : List (ℤ × ℤ)) (m : Mem) : Prop :=
  ∀ k (hk : k < L.length), m (ad jS k) = L[k].1 ∧ m (ad jM k) = L[k].2

/-- Table `jT` holds `mask + 1` at index `sum + Dp` for every entry, and `0` at every other index
`≥ X`. -/
def TRep (jT X : ℕ) (Dp : ℤ) (L : List (ℤ × ℤ)) (m : Mem) : Prop :=
  (∀ e ∈ L, m (ad jT (e.1 + Dp).toNat) = e.2 + 1) ∧
  (∀ k, X ≤ k → (∀ e ∈ L, (e.1 + Dp).toNat ≠ k) → m (ad jT k) = 0)

/-- An entry is a subset sum of `[lo, hi)` with the mask of a witness. -/
def EntOK (zz : ℕ → ℤ) (lo hi : ℕ) (e : ℤ × ℤ) : Prop :=
  ∃ S ⊆ Finset.Ico lo hi, e.1 = ∑ j ∈ S, zz j ∧ e.2 = ∑ j ∈ S, (2 : ℤ) ^ j

theorem sum_two_pow_lt : ∀ (h : ℕ) (S : Finset ℕ), S ⊆ Finset.range h → ∑ j ∈ S, (2 : ℤ) ^ j < 2 ^ h
  | 0, S, hS => by
    have : S = ∅ := Finset.subset_empty.1 (by simpa using hS)
    subst this; simp
  | h + 1, S, hS => by
    have hS' : S.erase h ⊆ Finset.range h := by
      intro j hj
      have := hS (Finset.mem_of_mem_erase hj); have := Finset.ne_of_mem_erase hj
      simp at *; omega
    have ih := sum_two_pow_lt h _ hS'
    have : ∑ j ∈ S, (2 : ℤ) ^ j ≤ ∑ j ∈ S.erase h, (2 : ℤ) ^ j + 2 ^ h := by
      by_cases hh : h ∈ S
      · rw [← Finset.sum_erase_add _ _ hh]
      · rw [Finset.erase_eq_of_notMem hh]; have : (0 : ℤ) < 2 ^ h := by positivity
        linarith
    rw [pow_succ]; linarith

theorem EntOK.mask_nonneg {zz : ℕ → ℤ} {lo hi : ℕ} {e : ℤ × ℤ} (h : EntOK zz lo hi e) : 0 ≤ e.2 := by
  obtain ⟨S, _, _, e2⟩ := h; rw [e2]; positivity

theorem EntOK.mask_lt {zz : ℕ → ℤ} {lo hi : ℕ} {e : ℤ × ℤ} (h : EntOK zz lo hi e) : e.2 < 2 ^ hi := by
  obtain ⟨S, hS, _, e2⟩ := h; rw [e2]
  exact sum_two_pow_lt hi S (hS.trans (fun j hj => by simp at hj ⊢; omega))

theorem EntOK.sum_le {zz : ℕ → ℤ} {lo hi : ℕ} {e : ℤ × ℤ} (h : EntOK zz lo hi e) {Zb : ℤ}
    (hz : ∀ S : Finset ℕ, |∑ j ∈ S, zz j| ≤ Zb) : |e.1| ≤ Zb := by
  obtain ⟨S, _, e1, _⟩ := h; rw [e1]; exact hz S

theorem EntOK.mono {zz : ℕ → ℤ} {lo hi hi' : ℕ} {e : ℤ × ℤ} (h : EntOK zz lo hi e) (hh : hi ≤ hi') :
    EntOK zz lo hi' e := by
  obtain ⟨S, hS, e1, e2⟩ := h
  exact ⟨S, hS.trans (Finset.Ico_subset_Ico le_rfl hh), e1, e2⟩

theorem EntOK.ext {zz : ℕ → ℤ} {lo i : ℕ} {e : ℤ × ℤ} (h : EntOK zz lo i e) (hi : lo ≤ i) :
    EntOK zz lo (i + 1) (e.1 + zz i, e.2 + 2 ^ i) := by
  obtain ⟨S, hS, e1, e2⟩ := h
  have hiS : i ∉ S := fun hm => by have := hS hm; simp at this
  refine ⟨insert i S, ?_, ?_, ?_⟩
  · intro j hj; rcases Finset.mem_insert.1 hj with rfl | hj
    · simp; omega
    · have := hS hj; simp at this ⊢; omega
  · rw [Finset.sum_insert hiS, e1]; ring
  · rw [Finset.sum_insert hiS, e2]; ring

theorem good_entOK {zz : ℕ → ℤ} {lo i : ℕ} {L : List (ℤ × ℤ)} (h : Good zz lo i L) :
    ∀ e ∈ L, EntOK zz lo i e := h.2.1


theorem wl_of {W Γ : ℕ} (hΓ : wordLen (Γ : ℤ) ≤ W) {v : ℤ} (h : |v| ≤ Γ) : wordLen v ≤ W :=
  wordLen_le_of_natAbs_le hΓ (by
    have : ((v.natAbs : ℕ) : ℤ) ≤ Γ := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this)

theorem wl_nat {W Γ : ℕ} (hΓ : wordLen (Γ : ℤ) ≤ W) {v : ℕ} (h : v ≤ Γ) : wordLen (v : ℤ) ≤ W :=
  wordLen_le_of_natAbs_le hΓ (by simpa using h)

theorem fr_nil_reg {rs : List ℕ} {m m' : Mem} (h : Fr rs [] m m') {a : ℕ} (ha : a ∉ rs) :
    m' a = m a := h a ha (by simp)

/-! ## The inner step: try to insert `(s + z_i, M + P)` -/

def seg1 (jS jM jT : ℕ) : List Instr :=
  rd 31 jS 27 ++ rd 32 jM 27 ++ [.add 31 31 28, .add 32 32 23, .add 33 31 18] ++ rd 34 jT 33

theorem seg1_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {jS jM jT : ℕ}
    (hjS : jS < 16) (hjM : jM < 16) (hjT : jT < 16) (m : Mem) (k : ℕ) (h27 : m 27 = k)
    {s M zi P Dp : ℤ} (hs : m (ad jS k) = s) (hM : m (ad jM k) = M) (h28 : m 28 = zi)
    (h23 : m 23 = P) (h18 : m 18 = Dp) (hkey : 0 ≤ s + zi + Dp) (hb1 : 16 * k + 100 ≤ Γ)
    (hb2 : |s + zi| ≤ Γ) (hb3 : |M + P| ≤ Γ) (hb4 : 16 * (s + zi + Dp) + 100 ≤ Γ) :
    OKs W (seg1 jS jM jT) m ∧ mexecs (seg1 jS jM jT) m 31 = s + zi ∧
      mexecs (seg1 jS jM jT) m 32 = M + P ∧ mexecs (seg1 jS jM jT) m 33 = s + zi + Dp ∧
      mexecs (seg1 jS jM jT) m 34 = m (ad jT (s + zi + Dp).toNat) ∧
      Fr [31, 32, 33, 34, 62, 63] [] m (mexecs (seg1 jS jM jT) m) := by
  have hk0 : (0 : ℤ) ≤ m 27 := by rw [h27]; positivity
  obtain ⟨e1, f1⟩ := rd_spec (v := 31) (j := jS) (i := 27) (by norm_num) (by norm_num) m hk0
  set m1 := mexecs (rd 31 jS 27) m with hm1
  rw [h27, Int.toNat_natCast, hs] at e1
  have ok1 := OKs_rd (v := 31) (j := jS) (i := 27) (by norm_num) (by norm_num) hjS m hW8 hk0
    (by rw [h27, Int.toNat_natCast]; exact wl_nat hΓ (by unfold ad; omega))
  have r1 : ∀ a, a ≠ 31 → a ≠ 62 → a ≠ 63 → m1 a = m a := fun a h1 h2 h3 =>
    fr_nil_reg f1 (by simp [h1, h2, h3])
  have h27' : m1 27 = k := by rw [r1 27 (by norm_num) (by norm_num) (by norm_num), h27]
  have hk1 : (0 : ℤ) ≤ m1 27 := by rw [h27']; positivity
  obtain ⟨e2, f2⟩ := rd_spec (v := 32) (j := jM) (i := 27) (by norm_num) (by norm_num) m1 hk1
  set m2 := mexecs (rd 32 jM 27) m1 with hm2
  rw [h27', Int.toNat_natCast, r1 _ (by have := ad_ge jM k; omega) (by have := ad_ge jM k; omega)
    (by have := ad_ge jM k; omega), hM] at e2
  have ok2 := OKs_rd (v := 32) (j := jM) (i := 27) (by norm_num) (by norm_num) hjM m1 hW8 hk1
    (by rw [h27', Int.toNat_natCast]; exact wl_nat hΓ (by unfold ad; omega))
  have r2 : ∀ a, a ≠ 32 → a ≠ 62 → a ≠ 63 → m2 a = m1 a := fun a h1 h2 h3 =>
    fr_nil_reg f2 (by simp [h1, h2, h3])
  have g31 : m2 31 = s := by rw [r2 31 (by norm_num) (by norm_num) (by norm_num), e1]
  have g28 : m2 28 = zi := by
    rw [r2 28 (by norm_num) (by norm_num) (by norm_num), r1 28 (by norm_num) (by norm_num) (by norm_num), h28]
  have g23 : m2 23 = P := by
    rw [r2 23 (by norm_num) (by norm_num) (by norm_num), r1 23 (by norm_num) (by norm_num) (by norm_num), h23]
  have g18 : m2 18 = Dp := by
    rw [r2 18 (by norm_num) (by norm_num) (by norm_num), r1 18 (by norm_num) (by norm_num) (by norm_num), h18]
  set m3 := mexecs [.add 31 31 28, .add 32 32 23, .add 33 31 18] m2 with hm3
  have hm3e : m3 = Function.update (Function.update (Function.update m2 31 (s + zi)) 32 (M + P)) 33
      (s + zi + Dp) := by
    rw [hm3]; simp [mexec, Function.update_apply, g31, g28, g23, g18, e2]
  have ok3 : OKs W [.add 31 31 28, .add 32 32 23, .add 33 31 18] m2 := by
    simp only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_apply]
    simp only [g31, g28, g23, g18, e2]
    norm_num
    exact ⟨wl_of hΓ hb2, wl_of hΓ hb3, wl_of hΓ (by rw [abs_le]; constructor <;> linarith)⟩
  have g33 : m3 33 = s + zi + Dp := by rw [hm3e]; simp
  have hk3 : (0 : ℤ) ≤ m3 33 := by rw [g33]; exact hkey
  obtain ⟨e4, f4⟩ := rd_spec (v := 34) (j := jT) (i := 33) (by norm_num) (by norm_num) m3 hk3
  have ok4 := OKs_rd (v := 34) (j := jT) (i := 33) (by norm_num) (by norm_num) hjT m3 hW8 hk3
    (by rw [g33]; exact wl_nat hΓ (by unfold ad; omega))
  have hseg : seg1 jS jM jT = rd 31 jS 27 ++ (rd 32 jM 27 ++
      ([.add 31 31 28, .add 32 32 23, .add 33 31 18] ++ rd 34 jT 33)) := by
    simp [seg1, List.append_assoc]
  have hfin : mexecs (seg1 jS jM jT) m = mexecs (rd 34 jT 33) m3 := by
    rw [hseg, mexecs_append, mexecs_append, mexecs_append]
  have r3 : ∀ a, a ≠ 31 → a ≠ 32 → a ≠ 33 → a ≠ 62 → a ≠ 63 → m3 a = m a := by
    intro a h1 h2 h3 h4 h5
    rw [hm3e, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1,
      r2 a h2 h4 h5, r1 a h1 h4 h5]
  have hadT : ad jT (s + zi + Dp).toNat ≠ 31 ∧ ad jT (s + zi + Dp).toNat ≠ 32 ∧
      ad jT (s + zi + Dp).toNat ≠ 33 ∧ ad jT (s + zi + Dp).toNat ≠ 62 ∧
      ad jT (s + zi + Dp).toNat ≠ 63 := by
    have := ad_ge jT (s + zi + Dp).toNat; omega
  rw [hfin]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hseg, OKs_append, OKs_append, OKs_append]
    exact ⟨ok1, ok2, ok3, ok4⟩
  · rw [fr_nil_reg f4 (by simp), hm3e]; simp
  · rw [fr_nil_reg f4 (by simp), hm3e]; simp
  · rw [fr_nil_reg f4 (by simp), g33]
  · rw [e4, g33, r3 _ hadT.1 hadT.2.1 hadT.2.2.1 hadT.2.2.2.1 hadT.2.2.2.2]
  · intro a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [fr_nil_reg f4 (by simp [ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2]),
      r3 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2]


def segIns (jS jM jT : ℕ) : List Instr :=
  wr jS 24 31 ++ wr jM 24 32 ++ [.add 35 32 9] ++ wr jT 33 35 ++ [.add 24 24 9]

theorem segIns_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {jS jM jT : ℕ}
    (hjS : jS < 16) (hjM : jM < 16) (hjT : jT < 16) (hSM : jS ≠ jM) (hST : jS ≠ jT) (hMT : jM ≠ jT)
    (m : Mem) (c : ℕ) (h24 : m 24 = c) {s M key : ℤ} (h31 : m 31 = s) (h32 : m 32 = M)
    (h33 : m 33 = key) (h9 : m 9 = 1) (hkey : 0 ≤ key) (hb1 : 16 * c + 100 ≤ Γ)
    (hb3 : |M + 1| ≤ Γ) (hb4 : 16 * key + 100 ≤ Γ) :
    OKs W (segIns jS jM jT) m ∧ mexecs (segIns jS jM jT) m (ad jS c) = s ∧
      mexecs (segIns jS jM jT) m (ad jM c) = M ∧
      mexecs (segIns jS jM jT) m (ad jT key.toNat) = M + 1 ∧
      mexecs (segIns jS jM jT) m 24 = c + 1 ∧
      (∀ a, a ≠ 24 → a ≠ 35 → a ≠ 62 → a ≠ 63 → a ≠ ad jS c → a ≠ ad jM c →
        a ≠ ad jT key.toNat → mexecs (segIns jS jM jT) m a = m a) := by
  have hc0 : (0 : ℤ) ≤ m 24 := by rw [h24]; positivity
  have hne : ∀ j i, ad j i ≠ 24 ∧ ad j i ≠ 31 ∧ ad j i ≠ 32 ∧ ad j i ≠ 33 ∧ ad j i ≠ 35 ∧
      ad j i ≠ 9 ∧ ad j i ≠ 62 ∧ ad j i ≠ 63 := fun j i => by have := ad_ge j i; omega
  obtain ⟨e1, f1⟩ := wr_spec (v := 31) (j := jS) (i := 24) (by norm_num) (by norm_num) m hc0
  have ok1 := OKs_wr (v := 31) (j := jS) (i := 24) (by norm_num) (by norm_num) hjS m hW8 hc0
    (by rw [h24, Int.toNat_natCast]; exact wl_nat hΓ (by unfold ad; omega))
  set m1 := mexecs (wr jS 24 31) m with hm1
  rw [h24, Int.toNat_natCast, h31] at e1
  have r1 : ∀ a, a ≠ 62 → a ≠ 63 → a ≠ ad jS c → m1 a = m a := by
    intro a h1 h2 h3
    exact f1 a h1 h2 (by rw [h24, Int.toNat_natCast]; exact h3)
  have g24 : m1 24 = c := by rw [r1 24 (by norm_num) (by norm_num) (hne _ _).1.symm, h24]
  have hc1 : (0 : ℤ) ≤ m1 24 := by rw [g24]; positivity
  obtain ⟨e2, f2⟩ := wr_spec (v := 32) (j := jM) (i := 24) (by norm_num) (by norm_num) m1 hc1
  have ok2 := OKs_wr (v := 32) (j := jM) (i := 24) (by norm_num) (by norm_num) hjM m1 hW8 hc1
    (by rw [g24, Int.toNat_natCast]; exact wl_nat hΓ (by unfold ad; omega))
  set m2 := mexecs (wr jM 24 32) m1 with hm2
  rw [g24, Int.toNat_natCast, r1 32 (by norm_num) (by norm_num) (hne _ _).2.2.1.symm, h32] at e2
  have r2 : ∀ a, a ≠ 62 → a ≠ 63 → a ≠ ad jM c → m2 a = m1 a := by
    intro a h1 h2 h3
    exact f2 a h1 h2 (by rw [g24, Int.toNat_natCast]; exact h3)
  have g2 : ∀ a, a = 24 ∨ a = 31 ∨ a = 32 ∨ a = 33 ∨ a = 9 → m2 a = m a := by
    intro a ha
    have h64 : a < 62 := by omega
    rw [r2 a (by omega) (by omega) (by have := ad_ge jM c; omega),
      r1 a (by omega) (by omega) (by have := ad_ge jS c; omega)]
  set m3 := mexecs [.add 35 32 9] m2 with hm3
  have hm3e : m3 = Function.update m2 35 (M + 1) := by
    rw [hm3]; simp [mexec, g2 32 (by simp), g2 9 (by simp), h32, h9]
  have ok3 : OKs W [.add 35 32 9] m2 := by
    simp only [OKs_cons, OKs_nil, IOK, and_true]
    rw [g2 32 (by simp), g2 9 (by simp), h32, h9]
    exact ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ hb3⟩
  have g3 : ∀ a, a ≠ 35 → m3 a = m2 a := fun a ha => by rw [hm3e, Function.update_of_ne ha]
  have g33 : m3 33 = key := by rw [g3 33 (by norm_num), g2 33 (by simp), h33]
  have hk3 : (0 : ℤ) ≤ m3 33 := by rw [g33]; exact hkey
  obtain ⟨e4, f4⟩ := wr_spec (v := 35) (j := jT) (i := 33) (by norm_num) (by norm_num) m3 hk3
  have ok4 := OKs_wr (v := 35) (j := jT) (i := 33) (by norm_num) (by norm_num) hjT m3 hW8 hk3
    (by rw [g33]; exact wl_nat hΓ (by unfold ad; omega))
  set m4 := mexecs (wr jT 33 35) m3 with hm4
  rw [g33, hm3e, Function.update_self] at e4
  have r4 : ∀ a, a ≠ 62 → a ≠ 63 → a ≠ ad jT key.toNat → m4 a = m3 a := by
    intro a h1 h2 h3
    exact f4 a h1 h2 (by rw [g33]; exact h3)
  have g4 : m4 24 = c := by
    rw [r4 24 (by norm_num) (by norm_num) (hne _ _).1.symm, g3 24 (by norm_num), g2 24 (by simp), h24]
  have g49 : m4 9 = 1 := by
    rw [r4 9 (by norm_num) (by norm_num) (hne _ _).2.2.2.2.2.1.symm, g3 9 (by norm_num), g2 9 (by simp), h9]
  have ok5 : OKs W [.add 24 24 9] m4 := by
    simp only [OKs_cons, OKs_nil, IOK, and_true]
    rw [g4, g49]
    exact ⟨by norm_num, by norm_num, by norm_num, wl_nat (v := c + 1) hΓ (by omega) |>.trans' (by push_cast; rfl)⟩
  have hm5 : mexecs [.add 24 24 9] m4 = Function.update m4 24 ((c : ℤ) + 1) := by
    simp [mexec, g4, g49]
  have hseg : segIns jS jM jT = wr jS 24 31 ++ (wr jM 24 32 ++ ([.add 35 32 9] ++
      (wr jT 33 35 ++ [.add 24 24 9]))) := by simp [segIns, List.append_assoc]
  have hfin : mexecs (segIns jS jM jT) m = Function.update m4 24 ((c : ℤ) + 1) := by
    rw [hseg, mexecs_append, mexecs_append, mexecs_append, mexecs_append, ← hm5]
  have hadS : ad jS c ≠ ad jM c := by rw [ne_eq, ad_eq_ad hjS hjM]; tauto
  rw [hfin]
  refine ⟨?_, ?_, ?_, ?_, by simp, ?_⟩
  · rw [hseg, OKs_append, OKs_append, OKs_append, OKs_append]
    exact ⟨ok1, ok2, ok3, ok4, ok5⟩
  · rw [Function.update_of_ne (hne _ _).1]
    have hadT : ad jS c ≠ ad jT key.toNat := by rw [ne_eq, ad_eq_ad hjS hjT]; tauto
    rw [r4 _ (hne _ _).2.2.2.2.2.2.1 (hne _ _).2.2.2.2.2.2.2 hadT, g3 _ (hne _ _).2.2.2.2.1,
      r2 _ (hne _ _).2.2.2.2.2.2.1 (hne _ _).2.2.2.2.2.2.2 hadS, e1]
  · rw [Function.update_of_ne (hne _ _).1]
    have hadT : ad jM c ≠ ad jT key.toNat := by rw [ne_eq, ad_eq_ad hjM hjT]; tauto
    rw [r4 _ (hne _ _).2.2.2.2.2.2.1 (hne _ _).2.2.2.2.2.2.2 hadT, g3 _ (hne _ _).2.2.2.2.1, e2]
  · rw [Function.update_of_ne (hne _ _).1, e4]
  · intro a h1 h2 h3 h4 h5 h6 h7
    rw [Function.update_of_ne h1, r4 a h3 h4 h7, g3 a h2, r2 a h3 h4 h6, r1 a h3 h4 h5]


/-! ## Table lemmas -/

theorem toNat_inj_of {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a.toNat = b.toNat) : a = b := by
  omega

theorem tab_pos {jT X : ℕ} {Dp s : ℤ} {L : List (ℤ × ℤ)} {m : Mem} (hT : TRep jT X Dp L m)
    (hL : ∀ e ∈ L, (X : ℤ) ≤ e.1 + Dp) (hs : (X : ℤ) ≤ s + Dp)
    (hv : 0 < m (ad jT (s + Dp).toNat)) : s ∈ L.map Prod.fst := by
  by_contra hn
  have : m (ad jT (s + Dp).toNat) = 0 := by
    refine hT.2 _ (by omega) (fun e he heq => hn ?_)
    have := toNat_inj_of (by have := hL e he; omega) (by omega) heq
    exact List.mem_map.2 ⟨e, he, by linarith⟩
  omega

theorem tab_neg {jT X : ℕ} {Dp s : ℤ} {L : List (ℤ × ℤ)} {m : Mem} (hT : TRep jT X Dp L m)
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hv : m (ad jT (s + Dp).toNat) ≤ 0) : s ∉ L.map Prod.fst := by
  intro hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
  have := hT.1 e he; have := hL e he; omega

theorem tab_get {jT X : ℕ} {Dp : ℤ} {L : List (ℤ × ℤ)} {m : Mem} (hT : TRep jT X Dp L m)
    {e : ℤ × ℤ} (he : e ∈ L) : m (ad jT (e.1 + Dp).toNat) = e.2 + 1 := hT.1 e he

theorem tab_append {jT X : ℕ} {Dp s M : ℤ} {L : List (ℤ × ℤ)} {m m' : Mem} (hj : jT < 16)
    (hT : TRep jT X Dp L m) (hL : ∀ e ∈ L, (X : ℤ) ≤ e.1 + Dp) (hs : (X : ℤ) ≤ s + Dp)
    (hn : s ∉ L.map Prod.fst) (hnew : m' (ad jT (s + Dp).toNat) = M + 1)
    (hsame : ∀ k, k ≠ (s + Dp).toNat → m' (ad jT k) = m (ad jT k)) :
    TRep jT X Dp (L ++ [(s, M)]) m' := by
  refine ⟨fun e he => ?_, fun k hk hne => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · have hne : (e.1 + Dp).toNat ≠ (s + Dp).toNat := by
        intro heq
        have := toNat_inj_of (by have := hL e he; omega) (by omega) heq
        exact hn (List.mem_map.2 ⟨e, he, by linarith⟩)
      rw [hsame _ hne, hT.1 e he]
    · simp at he; subst he; exact hnew
  · have hk' : k ≠ (s + Dp).toNat := fun h => hne (s, M) (by simp) h.symm
    rw [hsame _ hk']
    exact hT.2 k hk (fun e he => hne e (List.mem_append_left _ he))

theorem lrep_append {jS jM : ℕ} {s M : ℤ} {L : List (ℤ × ℤ)} {m m' : Mem}
    (hL : LRep jS jM L m) (hS : m' (ad jS L.length) = s) (hM : m' (ad jM L.length) = M)
    (hsame : ∀ k < L.length, m' (ad jS k) = m (ad jS k) ∧ m' (ad jM k) = m (ad jM k)) :
    LRep jS jM (L ++ [(s, M)]) m' := by
  intro k hk
  simp only [List.length_append, List.length_cons, List.length_nil] at hk
  by_cases hkl : k < L.length
  · rw [List.getElem_append_left hkl, (hsame k hkl).1, (hsame k hkl).2]
    exact hL k hkl
  · have : k = L.length := by omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simp [hS, hM]

/-! ## Partial extension lists -/

def Lk (zi P : ℤ) (L0 : List (ℤ × ℤ)) (k : ℕ) : List (ℤ × ℤ) :=
  (L0.take k).foldl (stepAcc zi P) L0

theorem Lk_succ {zi P : ℤ} {L0 : List (ℤ × ℤ)} {k : ℕ} (hk : k < L0.length) :
    Lk zi P L0 (k + 1) = stepAcc zi P (Lk zi P L0 k) L0[k] := by
  unfold Lk
  rw [List.take_succ, List.foldl_append, List.getElem?_eq_getElem hk]
  rfl

theorem Lk_prefix (zi P : ℤ) (L0 : List (ℤ × ℤ)) (k : ℕ) : L0 <+: Lk zi P L0 k :=
  foldl_stepAcc_prefix zi P _ _

theorem Lk_getElem {zi P : ℤ} {L0 : List (ℤ × ℤ)} {k : ℕ} (hk : k < L0.length) :
    ∃ h : k < (Lk zi P L0 k).length, (Lk zi P L0 k)[k] = L0[k] := by
  have hp := Lk_prefix zi P L0 k
  have hlen := hp.length_le
  exact ⟨by omega, (hp.getElem hk).symm⟩

theorem Lk_full (zi P : ℤ) (L0 : List (ℤ × ℤ)) : Lk zi P L0 L0.length = extOne zi P L0 := by
  unfold Lk extOne; rw [List.take_length]

theorem Lk_zero (zi P : ℤ) (L0 : List (ℤ × ℤ)) : Lk zi P L0 0 = L0 := by
  unfold Lk; simp

theorem Lk_length_le (zi P : ℤ) (L0 : List (ℤ × ℤ)) : ∀ k, (Lk zi P L0 k).length ≤ L0.length + k := by
  intro k
  induction k with
  | zero => rw [Lk_zero]; omega
  | succ k ih =>
    by_cases hk : k < L0.length
    · rw [Lk_succ hk]; unfold stepAcc; split_ifs
      · omega
      · simp; omega
    · unfold Lk at ih ⊢
      rw [List.take_of_length_le (by omega)] at ih ⊢; omega

theorem Lk_entOK {zz : ℕ → ℤ} {lo i : ℕ} (hlo : lo ≤ i) {L0 : List (ℤ × ℤ)}
    (h0 : ∀ e ∈ L0, EntOK zz lo i e) (k : ℕ) :
    ∀ e ∈ Lk (zz i) (2 ^ i) L0 k, EntOK zz lo (i + 1) e := by
  intro e he
  rcases foldl_stepAcc_mem _ _ _ _ e he with he | ⟨x, hx, rfl⟩
  · exact (h0 e he).mono (by omega)
  · exact (h0 x (List.mem_of_mem_take hx)).ext hlo


theorem LRep.congr {jS jM : ℕ} {L : List (ℤ × ℤ)} {m m' : Mem} (h : LRep jS jM L m)
    (hc : ∀ k < L.length, m' (ad jS k) = m (ad jS k) ∧ m' (ad jM k) = m (ad jM k)) :
    LRep jS jM L m' := fun k hk => by rw [(hc k hk).1, (hc k hk).2]; exact h k hk

theorem TRep.congr {jT X : ℕ} {Dp : ℤ} {L : List (ℤ × ℤ)} {m m' : Mem} (h : TRep jT X Dp L m)
    (hc : ∀ k, m' (ad jT k) = m (ad jT k)) : TRep jT X Dp L m' :=
  ⟨fun e he => by rw [hc]; exact h.1 e he, fun k hk hn => by rw [hc]; exact h.2 k hk hn⟩

/-! ## The inner loop body -/

def innerBody (jS jM jT : ℕ) : Block :=
  (Block.straight (seg1 jS jM jT)).seq
    ((Block.ite 34 (Block.straight []) (Block.straight (segIns jS jM jT))).seq
      (Block.straight [.add 27 27 9]))

def innerRegs : List ℕ := [24, 26, 27, 31, 32, 33, 34, 35, 62, 63]

def IInv (jS jM jT X : ℕ) (Dp : ℤ) (zz : ℕ → ℤ) (i : ℕ) (L0 : List (ℤ × ℤ)) (mS : Mem)
    (k : ℕ) (m : Mem) : Prop :=
  m 27 = k ∧ m 24 = (Lk (zz i) (2 ^ i) L0 k).length ∧ LRep jS jM (Lk (zz i) (2 ^ i) L0 k) m ∧
    TRep jT X Dp (Lk (zz i) (2 ^ i) L0 k) m ∧ Fr innerRegs [jS, jM, jT] mS m

theorem inner_step {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {jS jM jT : ℕ}
    (hjS : jS < 16) (hjM : jM < 16) (hjT : jT < 16) (hSM : jS ≠ jM) (hST : jS ≠ jT) (hMT : jM ≠ jT)
    {X : ℕ} {Dp : ℤ} {zz : ℕ → ℤ} {lo i : ℕ} (hlo : lo ≤ i) {L0 : List (ℤ × ℤ)}
    (h0 : ∀ e ∈ L0, EntOK zz lo i e)
    (hB : ∀ e, EntOK zz lo (i + 1) e → (X : ℤ) ≤ e.1 + Dp ∧ 16 * (e.1 + Dp) + 100 ≤ Γ ∧
      |e.1| ≤ Γ ∧ e.2 + 1 ≤ Γ)
    (hlen : 32 * L0.length + 100 ≤ Γ) {mS : Mem} (hS28 : mS 28 = zz i) (hS23 : mS 23 = 2 ^ i)
    (hS18 : mS 18 = Dp) (hS9 : mS 9 = 1) (k : ℕ) (hk : k < L0.length) (m : Mem)
    (hI : IInv jS jM jT X Dp zz i L0 mS k m) :
    RQ W (innerBody jS jM jT) m
      (fun m' => IInv jS jM jT X Dp zz i L0 mS (k + 1) m' ∧ m' 26 = m 26 ∧ m' 9 = 1) 40 := by
  obtain ⟨h27, h24, hL, hT, hF⟩ := hI
  set Lc := Lk (zz i) (2 ^ i) L0 k with hLc
  set x := L0[k] with hx
  have hEc := Lk_entOK hlo h0 k
  have hxE : EntOK zz lo i x := h0 x (List.getElem_mem _)
  have hx' := hxE.ext hlo
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hB _ hx'
  simp only at hb1 hb2 hb3 hb4
  have hreg : ∀ r, r < 64 → r ∉ innerRegs → m r = mS r := fun r h1 h2 => hF.reg h1 h2
  have h28 : m 28 = zz i := by rw [hreg 28 (by norm_num) (by simp [innerRegs]), hS28]
  have h23 : m 23 = 2 ^ i := by rw [hreg 23 (by norm_num) (by simp [innerRegs]), hS23]
  have h18 : m 18 = Dp := by rw [hreg 18 (by norm_num) (by simp [innerRegs]), hS18]
  have h9 : m 9 = 1 := by rw [hreg 9 (by norm_num) (by simp [innerRegs]), hS9]
  obtain ⟨hkc, hxk⟩ := Lk_getElem (zi := zz i) (P := 2 ^ i) hk
  have hxs : m (ad jS k) = x.1 := by rw [(hL k hkc).1, hxk]
  have hxm : m (ad jM k) = x.2 := by rw [(hL k hkc).2, hxk]
  have hlenc := Lk_length_le (zz i) (2 ^ i) L0 k
  have hP0 : (0 : ℤ) ≤ 2 ^ i := by positivity
  have hx20 := hxE.mask_nonneg
  have k1 : 0 ≤ x.1 + zz i + Dp := by have : (0 : ℤ) ≤ X := by positivity
                                      linarith
  have k2 : 16 * k + 100 ≤ Γ := by omega
  have k4 : |x.2 + 2 ^ i| ≤ Γ := by rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨ok1, g31, g32, g33, g34, f1⟩ := seg1_spec hW8 hΓ hjS hjM hjT m k h27 hxs hxm h28 h23 h18
    k1 k2 hb3 k4 hb2
  set m1 := mexecs (seg1 jS jM jT) m with hm1
  have r1 : ∀ a, a ∉ [31, 32, 33, 34, 62, 63] → m1 a = m a := fun a ha => fr_nil_reg f1 ha
  have r1a : ∀ j i, m1 (ad j i) = m (ad j i) := fun j i => r1 _ (by
    have := ad_ge j i; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
  have hentX : ∀ e ∈ Lc, (X : ℤ) ≤ e.1 + Dp := fun e he => (hB e (hEc e he)).1
  have hent2 : ∀ e ∈ Lc, 0 ≤ e.2 := fun e he => (hEc e he).mask_nonneg
  have hlenc' : Lc.length ≤ L0.length + k := Lk_length_le _ _ _ k
  have hcL : Lc.length ≤ 2 * L0.length := by omega
  refine RQ.mono (T := (seg1 jS jM jT).length + (((segIns jS jM jT).length + 1) + 1))
    ?_ (fun _ h => h) (by simp [seg1, segIns, rd, wr])
  refine RQ.seq (Q₁ := fun m' => m' = m1) (RQ.str ok1 rfl le_rfl) fun m1' hm1' => ?_
  subst hm1'
  refine RQ.seq (Q₁ := fun m2 => m2 27 = k ∧ m2 24 = (Lk (zz i) (2 ^ i) L0 (k + 1)).length ∧
      LRep jS jM (Lk (zz i) (2 ^ i) L0 (k + 1)) m2 ∧ TRep jT X Dp (Lk (zz i) (2 ^ i) L0 (k + 1)) m2 ∧
      Fr innerRegs [jS, jM, jT] mS m2 ∧ m2 26 = m 26 ∧ m2 9 = 1) (RQ.ite (by norm_num) ?_ ?_) ?_
  · -- the sum is already present
    intro hpos
    have hpres : x.1 + zz i ∈ Lc.map Prod.fst := tab_pos hT hentX hb1 (by rw [← g34]; exact hpos)
    have hLs : Lk (zz i) (2 ^ i) L0 (k + 1) = Lc := by
      rw [Lk_succ hk]; unfold stepAcc; rw [if_pos hpres]
    refine RQ.str (by simp) ?_ (by simp)
    simp only [mexecs_nil, hLs]
    refine ⟨by rw [r1 27 (by simp), h27], by rw [r1 24 (by simp), h24],
      hL.congr fun k _ => ⟨r1a _ _, r1a _ _⟩, hT.congr fun k => r1a _ _, ?_,
      r1 26 (by simp), by rw [r1 9 (by simp), h9]⟩
    exact hF.trans (f1.mono (fun a ha => by simp at ha; simp [innerRegs]; omega) (by simp))
  · -- the sum is new: append it
    intro hneg
    have habs : x.1 + zz i ∉ Lc.map Prod.fst := tab_neg hT hent2 (by rw [← g34]; exact hneg)
    have hLs : Lk (zz i) (2 ^ i) L0 (k + 1) = Lc ++ [(x.1 + zz i, x.2 + 2 ^ i)] := by
      rw [Lk_succ hk]; unfold stepAcc; rw [if_neg habs]
    have k5 : |x.2 + 2 ^ i + 1| ≤ Γ := by rw [abs_of_nonneg (by linarith)]; linarith
    obtain ⟨ok2, e1, e2, e3, e24, rest⟩ := segIns_spec hW8 hΓ hjS hjM hjT hSM hST hMT m1 Lc.length
      (by rw [r1 24 (by simp), h24]) g31 g32 g33 (by rw [r1 9 (by simp), h9]) k1 (by omega) k5 hb2
    refine RQ.str ok2 ?_ (le_refl _)
    rw [hLs]
    have hne : ∀ a, a = 26 ∨ a = 27 ∨ a = 9 → mexecs (segIns jS jM jT) m1 a = m a := by
      intro a h1
      rw [rest a (by omega) (by omega) (by omega) (by omega) (by have := ad_ge jS Lc.length; omega)
        (by have := ad_ge jM Lc.length; omega) (by have := ad_ge jT (x.1 + zz i + Dp).toNat; omega)]
      exact r1 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
    refine ⟨by rw [hne 27 (by norm_num), h27],
      by rw [e24]; simp, ?_, ?_, ?_, hne 26 (by norm_num),
      by rw [hne 9 (by norm_num), h9]⟩
    · refine lrep_append hL e1 e2 fun k' hk' => ⟨?_, ?_⟩
      · rw [rest _ (by have := ad_ge jS k'; omega) (by have := ad_ge jS k'; omega)
          (by have := ad_ge jS k'; omega) (by have := ad_ge jS k'; omega)
          (by rw [ne_eq, ad_eq_ad hjS hjS]; omega) (by rw [ne_eq, ad_eq_ad hjS hjM]; exact fun h => hSM h.1)
          (by rw [ne_eq, ad_eq_ad hjS hjT]; exact fun h => hST h.1), r1a]
      · rw [rest _ (by have := ad_ge jM k'; omega) (by have := ad_ge jM k'; omega)
          (by have := ad_ge jM k'; omega) (by have := ad_ge jM k'; omega)
          (by rw [ne_eq, ad_eq_ad hjM hjS]; exact fun h => hSM h.1.symm) (by rw [ne_eq, ad_eq_ad hjM hjM]; omega)
          (by rw [ne_eq, ad_eq_ad hjM hjT]; exact fun h => hMT h.1), r1a]
    · refine tab_append hjT hT hentX hb1 habs e3 fun k' hk' => ?_
      rw [rest _ (by have := ad_ge jT k'; omega) (by have := ad_ge jT k'; omega)
          (by have := ad_ge jT k'; omega) (by have := ad_ge jT k'; omega)
          (by rw [ne_eq, ad_eq_ad hjT hjS]; exact fun h => hST h.1.symm) (by rw [ne_eq, ad_eq_ad hjT hjM]; exact fun h => hMT h.1.symm)
          (by rw [ne_eq, ad_eq_ad hjT hjT]; exact fun h => hk' h.2), r1a]
    · refine hF.trans fun a ha hj => ?_
      have hjS' := hj jS (by simp)
      have hjM' := hj jM (by simp)
      have hjT' := hj jT (by simp)
      have ha' : a ≠ 24 ∧ a ≠ 35 ∧ a ≠ 62 ∧ a ≠ 63 ∧ a ≠ 31 ∧ a ≠ 32 ∧ a ≠ 33 ∧ a ≠ 34 := by
        simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha; omega
      rw [rest a ha'.1 ha'.2.1 ha'.2.2.1 ha'.2.2.2.1 (hjS' _) (hjM' _) (hjT' _)]
      exact r1 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
  · -- increment the inner index
    rintro m2 ⟨g27, g24, gL, gT, gF, g26, g9⟩
    refine RQ.str ?_ ?_ (by simp)
    · simp only [OKs_cons, OKs_nil, IOK, and_true]
      rw [g27, g9]
      exact ⟨by norm_num, by norm_num, by norm_num, wl_nat (v := k + 1) hΓ (by omega) |>.trans' (by push_cast; rfl)⟩
    · simp only [mexecs_cons, mexecs_nil, mexec, g27, g9]
      have hu : ∀ j i, Function.update m2 27 ((k : ℤ) + 1) (ad j i) = m2 (ad j i) := fun j i =>
        Function.update_of_ne (by have := ad_ge j i; omega) _ _
      refine ⟨⟨by simp, by rw [Function.update_of_ne (by norm_num)]; exact g24,
        gL.congr fun k _ => ⟨hu _ _, hu _ _⟩, gT.congr fun k => hu _ _,
        gF.trans (Fr.upd_reg (by simp [innerRegs]) _)⟩, ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num), g26]
      · rw [Function.update_of_ne (by norm_num), g9]


/-! ## The inner loop -/

theorem inner_loop {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {jS jM jT : ℕ}
    (hjS : jS < 16) (hjM : jM < 16) (hjT : jT < 16) (hSM : jS ≠ jM) (hST : jS ≠ jT) (hMT : jM ≠ jT)
    {X : ℕ} {Dp : ℤ} {zz : ℕ → ℤ} {lo i : ℕ} (hlo : lo ≤ i) {L0 : List (ℤ × ℤ)}
    (h0 : ∀ e ∈ L0, EntOK zz lo i e)
    (hB : ∀ e, EntOK zz lo (i + 1) e → (X : ℤ) ≤ e.1 + Dp ∧ 16 * (e.1 + Dp) + 100 ≤ Γ ∧
      |e.1| ≤ Γ ∧ e.2 + 1 ≤ Γ)
    (hlen : 32 * L0.length + 100 ≤ Γ) {mS : Mem} (hS28 : mS 28 = zz i) (hS23 : mS 23 = 2 ^ i)
    (hS18 : mS 18 = Dp) (hS9 : mS 9 = 1) (hS27 : mS 27 = 0) (hS24 : mS 24 = L0.length)
    (hS26 : mS 26 = L0.length) (hSL : LRep jS jM L0 mS) (hST' : TRep jT X Dp L0 mS) :
    RQ W (forLoop 26 9 (innerBody jS jM jT)) mS
      (fun m => IInv jS jM jT X Dp zz i L0 mS L0.length m ∧ m 26 = 0 ∧ m 9 = 1)
      (L0.length * (40 + 3) + 1) := by
  refine RQ.for (T := 40) (by norm_num) (by norm_num) (by norm_num) L0.length
    (wl_nat hΓ (by omega)) (fun k m => IInv jS jM jT X Dp zz i L0 mS k m) ?_ ?_ ?_ hS26 hS9
  · intro k m v ⟨h27, h24, hL, hT, hF⟩
    have hu : ∀ j i, Function.update m 26 v (ad j i) = m (ad j i) := fun j i =>
      Function.update_of_ne (by have := ad_ge j i; omega) _ _
    exact ⟨by rw [Function.update_of_ne (by norm_num)]; exact h27,
      by rw [Function.update_of_ne (by norm_num)]; exact h24, hL.congr fun k _ => ⟨hu _ _, hu _ _⟩,
      hT.congr fun k => hu _ _, hF.trans (Fr.upd_reg (by simp [innerRegs]) _)⟩
  · intro k hk m hI _ _
    exact inner_step hW8 hΓ hjS hjM hjT hSM hST hMT hlo h0 hB hlen hS28 hS23 hS18 hS9 k hk m hI
  · refine ⟨hS27, by rw [Lk_zero]; exact hS24, by rw [Lk_zero]; exact hSL, by rw [Lk_zero]; exact hST',
      Fr.refl _ _ _⟩

theorem SS_mono (zz : ℕ → ℤ) {lo i hi : ℕ} (h : i ≤ hi) : SS zz lo i ⊆ SS zz lo hi := by
  intro s hs
  simp only [SS, Finset.mem_image, Finset.mem_powerset] at hs ⊢
  obtain ⟨S, hS, rfl⟩ := hs
  exact ⟨S, hS.trans (Finset.Ico_subset_Ico le_rfl h), rfl⟩


/-! ## The outer loop body: one element -/

def outerBody (jS jM jT : ℕ) : Block :=
  (Block.straight [.sub 29 15 20]).seq
   ((Block.ite 29 (Block.straight ([.add 30 20 9, .add 30 30 9] ++ rd 28 0 30))
      (Block.straight [.const 28 0])).seq
   ((Block.straight [.const 27 0, .const 26 0, .add 26 26 24]).seq
   ((forLoop 26 9 (innerBody jS jM jT)).seq
    (Block.straight [.add 23 23 23, .add 20 20 9]))))

def outerRegs : List ℕ := [20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 62, 63]

def OInv (jS jM jT X : ℕ) (Dp : ℤ) (zz : ℕ → ℤ) (lo i0 : ℕ) (mO : Mem) (k : ℕ) (m : Mem) : Prop :=
  m 20 = ((i0 + k : ℕ) : ℤ) ∧ m 23 = 2 ^ (i0 + k) ∧
  (∃ L, Good zz lo (i0 + k) L ∧ m 24 = L.length ∧ LRep jS jM L m ∧ TRep jT X Dp L m) ∧
  Fr outerRegs [jS, jM, jT] mO m

theorem outer_step {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {jS jM jT : ℕ}
    (hjS : jS < 16) (hjM : jM < 16) (hjT : jT < 16) (hSM : jS ≠ jM) (hST : jS ≠ jT) (hMT : jM ≠ jT)
    (hS0 : jS ≠ 0) (hM0 : jM ≠ 0) (hT0 : jT ≠ 0)
    {X : ℕ} {Dp : ℤ} {zz : ℕ → ℤ} {lo i0 hi n Cmax : ℕ} (hlo : lo ≤ i0)
    (hB : ∀ e, EntOK zz lo hi e → (X : ℤ) ≤ e.1 + Dp ∧ 16 * (e.1 + Dp) + 100 ≤ Γ ∧
      |e.1| ≤ Γ ∧ e.2 + 1 ≤ Γ)
    (hC : (SS zz lo hi).card ≤ Cmax) (hCΓ : 32 * Cmax + 100 ≤ Γ) (hhiΓ : 16 * hi + 200 ≤ Γ)
    (hPΓ : 2 ^ hi ≤ Γ) (hnΓ : n ≤ Γ)
    {mO : Mem} (hO15 : mO 15 = n) (hO18 : mO 18 = Dp) (hO9 : mO 9 = 1)
    (hzz : ∀ i, i < n → mO (ad 0 (i + 2)) = zz i) (hzz0 : ∀ i, n ≤ i → zz i = 0)
    (k : ℕ) (hk : k < hi - i0) (m : Mem) (hI : OInv jS jM jT X Dp zz lo i0 mO k m) :
    RQ W (outerBody jS jM jT) m
      (fun m' => OInv jS jM jT X Dp zz lo i0 mO (k + 1) m' ∧ m' 22 = m 22 ∧ m' 9 = 1)
      (43 * Cmax + 20) := by
  obtain ⟨h20, h23, ⟨L, hG, h24, hL, hT⟩, hF⟩ := hI
  have hreg : ∀ r, r < 64 → r ∉ outerRegs → m r = mO r := fun r h1 h2 => hF.reg h1 h2
  have h15 : m 15 = n := by rw [hreg 15 (by norm_num) (by simp [outerRegs]), hO15]
  have h18 : m 18 = Dp := by rw [hreg 18 (by norm_num) (by simp [outerRegs]), hO18]
  have h9 : m 9 = 1 := by rw [hreg 9 (by norm_num) (by simp [outerRegs]), hO9]
  have hA0 : ∀ i', i' < n → m (ad 0 (i' + 2)) = zz i' := by
    intro i' hi'
    rw [hF _ (by have := ad_ge 0 (i' + 2); simp only [outerRegs, List.mem_cons, List.not_mem_nil,
      or_false, not_or]; omega) (fun j hj i'' => by
      simp at hj; rw [ne_eq, ad_eq_ad (by norm_num) (by omega)]; omega), hzz i' hi']
  set i := i0 + k with hidef
  have hihi : i < hi := by omega
  have hLlen : L.length ≤ Cmax := by
    rw [good_length hG]; exact (Finset.card_le_card (SS_mono zz hihi.le)).trans hC
  have hP2 : (2 : ℤ) ^ i + 2 ^ i ≤ Γ := by
    have : (2 : ℤ) ^ (i + 1) ≤ 2 ^ hi := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((2 ^ hi : ℕ) : ℤ) ≤ Γ := by exact_mod_cast hPΓ
    push_cast at h2; rw [pow_succ] at this; linarith
  refine RQ.mono (T := 1 + ((8 + 1) + (3 + ((L.length * (40 + 3) + 1) + 2)))) ?_ (fun _ h => h)
    (by nlinarith)
  -- d := n - i
  refine RQ.seq (Q₁ := fun m1 => m1 = Function.update m 29 ((n : ℤ) - i)) (RQ.str ?_ ?_ le_rfl)
    fun m1 hm1 => ?_
  · simp only [OKs_cons, OKs_nil, IOK, and_true]
    rw [h15, h20]
    exact ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩
  · simp [mexec, h15, h20]
  subst hm1
  -- read z_i (or 0)
  refine RQ.seq (Q₁ := fun m2 => m2 28 = zz i ∧ Fr [28, 29, 30, 62, 63] [] m m2)
    (RQ.ite (T := 8) (by norm_num) (fun hpos => ?_) (fun hneg => ?_)) fun m2 ⟨g28, gF⟩ => ?_
  · simp only [Function.update_self] at hpos
    have hin : i < n := by omega
    have e30 : mexecs [.add 30 20 9, .add 30 30 9] (Function.update m 29 ((n : ℤ) - i)) =
        Function.update (Function.update m 29 ((n : ℤ) - i)) 30 ((i + 2 : ℕ) : ℤ) := by
      simp [mexec, h20, h9, Function.update_apply]; push_cast; ring
    have ok0 : OKs W [.add 30 20 9, .add 30 30 9] (Function.update m 29 ((n : ℤ) - i)) := by
      simp only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_apply]
      simp only [show (20 : ℕ) ≠ 29 by norm_num, show (9 : ℕ) ≠ 29 by norm_num, if_false, h20, h9,
        show (30 : ℕ) ≠ 29 by norm_num, if_true]
      exact ⟨⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
        by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩
    set mm := Function.update (Function.update m 29 ((n : ℤ) - i)) 30 ((i + 2 : ℕ) : ℤ) with hmm
    have hmm30 : mm 30 = ((i + 2 : ℕ) : ℤ) := by simp [hmm]
    obtain ⟨e1, f1⟩ := rd_spec (v := 28) (j := 0) (i := 30) (by norm_num) (by norm_num) mm
      (by rw [hmm30]; positivity)
    rw [hmm30, Int.toNat_natCast] at e1
    refine RQ.str ?_ ?_ (by simp [rd])
    · rw [OKs_append, e30]
      exact ⟨ok0, OKs_rd (by norm_num) (by norm_num) (by norm_num) mm hW8 (by rw [hmm30]; positivity)
        (by rw [hmm30, Int.toNat_natCast]; exact wl_nat hΓ (by unfold ad; omega))⟩
    · rw [mexecs_append, e30]
      refine ⟨by rw [e1, hmm, Function.update_of_ne (by have := ad_ge 0 (i + 2); omega),
        Function.update_of_ne (by have := ad_ge 0 (i + 2); omega)]; exact hA0 i hin, ?_⟩
      intro a ha _
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
      rw [fr_nil_reg f1 (by simp [ha.1, ha.2.2.2.1, ha.2.2.2.2]), hmm,
        Function.update_of_ne ha.2.2.1, Function.update_of_ne ha.2.1]
  · simp only [Function.update_self] at hneg
    have hin : n ≤ i := by omega
    refine RQ.str (by simp [IOK]; exact wl_nat (v := 0) hΓ (by omega)) ?_ (by simp)
    simp only [mexecs_cons, mexecs_nil, mexec, Function.update_self]
    refine ⟨by rw [hzz0 i hin], fun a ha _ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [Function.update_of_ne ha.1, Function.update_of_ne ha.2.1]
  -- set up the inner loop
  have g2 : ∀ a, a ∉ [28, 29, 30, 62, 63] → m2 a = m a := fun a ha => fr_nil_reg gF ha
  have g2a : ∀ j i', m2 (ad j i') = m (ad j i') := fun j i' => g2 _ (by
    have := ad_ge j i'; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
  refine RQ.seq (Q₁ := fun m3 => m3 = Function.update (Function.update (Function.update m2 27 0) 26 0)
    26 (0 + (L.length : ℤ))) (RQ.str ?_ ?_ le_rfl) fun m3 hm3 => ?_
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_apply]
    simp only [show (24 : ℕ) ≠ 26 by norm_num, show (24 : ℕ) ≠ 27 by norm_num, if_false, if_true,
      g2 24 (by simp), h24]
    exact ⟨⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩,
      by norm_num, by norm_num, by norm_num, by simpa using wl_nat (v := L.length) hΓ (by omega)⟩
  · simp only [mexecs_cons, mexecs_nil, mexec, Function.update_apply]
    simp only [show (24 : ℕ) ≠ 26 by norm_num, show (24 : ℕ) ≠ 27 by norm_num, if_false, if_true,
      g2 24 (by simp), h24]
  subst hm3
  set mS := Function.update (Function.update (Function.update m2 27 0) 26 0) 26 (0 + (L.length : ℤ))
    with hmS
  have gS : ∀ a, a ≠ 26 → a ≠ 27 → mS a = m2 a := fun a h1 h2 => by
    rw [hmS, Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2]
  have gSa : ∀ j i', mS (ad j i') = m (ad j i') := fun j i' => by
    rw [gS _ (by have := ad_ge j i'; omega) (by have := ad_ge j i'; omega), g2a]
  have hEnt : ∀ e ∈ L, EntOK zz lo i e := good_entOK hG
  refine RQ.seq (inner_loop (X := X) (Dp := Dp) (zz := zz) hW8 hΓ hjS hjM hjT hSM hST hMT
    (by omega) hEnt (fun e he => hB e (he.mono (by omega))) (by omega)
    (by rw [gS 28 (by norm_num) (by norm_num), g28])
    (by rw [gS 23 (by norm_num) (by norm_num), g2 23 (by simp), h23])
    (by rw [gS 18 (by norm_num) (by norm_num), g2 18 (by simp), h18])
    (by rw [gS 9 (by norm_num) (by norm_num), g2 9 (by simp), h9])
    (by rw [hmS]; simp) (by rw [gS 24 (by norm_num) (by norm_num), g2 24 (by simp), h24])
    (by rw [hmS]; simp) (hL.congr fun k _ => ⟨gSa _ _, gSa _ _⟩) (hT.congr fun k => gSa _ _))
    fun m4 ⟨⟨g27, g24, gL, gT, gF4⟩, g26, g9⟩ => ?_
  rw [Lk_full] at g24 gL gT
  have hG' := good_ext hG (by omega)
  have g4 : ∀ r, r < 64 → r ∉ innerRegs → m4 r = mS r := fun r h1 h2 => gF4.reg h1 h2
  have g423 : m4 23 = 2 ^ i := by
    rw [g4 23 (by norm_num) (by simp [innerRegs]), gS 23 (by norm_num) (by norm_num),
      g2 23 (by simp), h23]
  have g420 : m4 20 = (i : ℤ) := by
    rw [g4 20 (by norm_num) (by simp [innerRegs]), gS 20 (by norm_num) (by norm_num),
      g2 20 (by simp), h20]
  refine RQ.str ?_ ?_ (by simp)
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_apply]
    simp only [show (20 : ℕ) ≠ 23 by norm_num, show (9 : ℕ) ≠ 23 by norm_num, if_false, g423, g420,
      g9]
    have hP2' : |(2 : ℤ) ^ i + 2 ^ i| ≤ Γ := by rw [abs_of_nonneg (by positivity)]; exact hP2
    exact ⟨⟨by norm_num, by norm_num, by norm_num, wl_of hΓ hP2'⟩, by norm_num, by norm_num, by norm_num,
      wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩
  · have e5 : mexecs [.add 23 23 23, .add 20 20 9] m4 =
        Function.update (Function.update m4 23 (2 ^ i + 2 ^ i)) 20 ((i : ℤ) + 1) := by
      simp only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
        Function.update_of_ne (show (20 : ℕ) ≠ 23 by norm_num),
        Function.update_of_ne (show (9 : ℕ) ≠ 23 by norm_num), g423, g420, g9]
    rw [e5]
    set m5 := Function.update (Function.update m4 23 (2 ^ i + 2 ^ i)) 20 ((i : ℤ) + 1) with hm5
    have g5 : ∀ a, a ≠ 20 → a ≠ 23 → m5 a = m4 a := fun a h1 h2 => by
      rw [hm5, Function.update_of_ne h1, Function.update_of_ne h2]
    have g5a : ∀ j i', m5 (ad j i') = m4 (ad j i') := fun j i' =>
      g5 _ (by have := ad_ge j i'; omega) (by have := ad_ge j i'; omega)
    refine ⟨⟨?_, ?_, ⟨_, hG', by rw [g5 24 (by norm_num) (by norm_num), g24],
      gL.congr fun k _ => ⟨g5a _ _, g5a _ _⟩, gT.congr fun k => g5a _ _⟩, ?_⟩, ?_, ?_⟩
    · rw [hm5, Function.update_self, hidef]; push_cast; ring
    · rw [hm5, Function.update_of_ne (by norm_num), Function.update_self, hidef, ← add_assoc,
        pow_succ]; ring
    · intro a ha hj
      have ha' : a ∉ innerRegs ∧ a ≠ 20 ∧ a ≠ 23 ∧ a ∉ [26, 27] ∧ a ∉ [28, 29, 30, 62, 63] := by
        simp only [outerRegs, innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha ⊢
        omega
      rw [g5 a ha'.2.1 ha'.2.2.1, gF4 a ha'.1 hj]
      rw [gS a (by have := ha'.2.2.2; simp at this; omega) (by have := ha'.2.2.2; simp at this; omega),
        g2 a ha'.2.2.2.2]
      exact hF a ha hj
    · rw [g5 22 (by norm_num) (by norm_num), g4 22 (by norm_num) (by simp [innerRegs]),
        gS 22 (by norm_num) (by norm_num), g2 22 (by simp)]
    · rw [g5 9 (by norm_num) (by norm_num), g9]


/-! ## The extension loop over the elements `i0, …, hi - 1` -/

def extBlock (jS jM jT : ℕ) : Block := forLoop 22 9 (outerBody jS jM jT)

theorem ext_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {jS jM jT : ℕ}
    (hjS : jS < 16) (hjM : jM < 16) (hjT : jT < 16) (hSM : jS ≠ jM) (hST : jS ≠ jT) (hMT : jM ≠ jT)
    (hS0 : jS ≠ 0) (hM0 : jM ≠ 0) (hT0 : jT ≠ 0)
    {X : ℕ} {Dp : ℤ} {zz : ℕ → ℤ} {lo i0 hi n Cmax : ℕ} (hlo : lo ≤ i0)
    (hB : ∀ e, EntOK zz lo hi e → (X : ℤ) ≤ e.1 + Dp ∧ 16 * (e.1 + Dp) + 100 ≤ Γ ∧
      |e.1| ≤ Γ ∧ e.2 + 1 ≤ Γ)
    (hC : (SS zz lo hi).card ≤ Cmax) (hCΓ : 32 * Cmax + 100 ≤ Γ) (hhiΓ : 16 * hi + 200 ≤ Γ)
    (hPΓ : 2 ^ hi ≤ Γ) (hnΓ : n ≤ Γ)
    {m₀ : Mem} (hO15 : m₀ 15 = n) (hO18 : m₀ 18 = Dp) (hO9 : m₀ 9 = 1)
    (hzz : ∀ i, i < n → m₀ (ad 0 (i + 2)) = zz i) (hzz0 : ∀ i, n ≤ i → zz i = 0)
    (h20 : m₀ 20 = i0) (h23 : m₀ 23 = 2 ^ i0) (h22 : m₀ 22 = ((hi - i0 : ℕ) : ℤ))
    (hL0 : ∃ L, Good zz lo i0 L ∧ m₀ 24 = L.length ∧ LRep jS jM L m₀ ∧ TRep jT X Dp L m₀) :
    RQ W (extBlock jS jM jT) m₀
      (fun m => OInv jS jM jT X Dp zz lo i0 m₀ (hi - i0) m ∧ m 22 = 0 ∧ m 9 = 1)
      ((hi - i0) * (43 * Cmax + 20 + 3) + 1) := by
  refine RQ.for (T := 43 * Cmax + 20) (by norm_num) (by norm_num) (by norm_num) (hi - i0)
    (wl_nat hΓ (by omega)) (fun k m => OInv jS jM jT X Dp zz lo i0 m₀ k m) ?_ ?_ ?_ h22 hO9
  · intro k m v ⟨g20, g23, ⟨L, hG, g24, gL, gT⟩, gF⟩
    have hu : ∀ j i, Function.update m 22 v (ad j i) = m (ad j i) := fun j i =>
      Function.update_of_ne (by have := ad_ge j i; omega) _ _
    exact ⟨by rw [Function.update_of_ne (by norm_num)]; exact g20,
      by rw [Function.update_of_ne (by norm_num)]; exact g23,
      ⟨L, hG, by rw [Function.update_of_ne (by norm_num)]; exact g24,
        gL.congr fun k _ => ⟨hu _ _, hu _ _⟩, gT.congr fun k => hu _ _⟩,
      gF.trans (Fr.upd_reg (by simp [outerRegs]) _)⟩
  · intro k hk m hI _ _
    exact outer_step hW8 hΓ hjS hjM hjT hSM hST hMT hS0 hM0 hT0 hlo hB hC hCΓ hhiΓ hPΓ hnΓ
      hO15 hO18 hO9 hzz hzz0 k hk m hI
  · exact ⟨by simpa using h20, by simpa using h23, by simpa using hL0, Fr.refl _ _ _⟩

theorem noRand_innerBody (jS jM jT : ℕ) : (innerBody jS jM jT).NoRand := by
  unfold innerBody
  refine (Block.noRand_straight ?_).seq (((Block.noRand_straight ?_).ite (Block.noRand_straight ?_)).seq
    (Block.noRand_straight ?_)) <;> simp [seg1, segIns, rd, wr]

theorem noRand_extBlock (jS jM jT : ℕ) : (extBlock jS jM jT).NoRand := by
  unfold extBlock outerBody
  refine noRand_forLoop ((Block.noRand_straight ?_).seq (((Block.noRand_straight ?_).ite
    (Block.noRand_straight ?_)).seq ((Block.noRand_straight ?_).seq
    ((noRand_forLoop (noRand_innerBody jS jM jT)).seq (Block.noRand_straight ?_))))) <;> simp [rd]

end SubsetSumPartialMatch.SubsetSum.PRE


