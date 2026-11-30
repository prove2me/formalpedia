-- Prove2me | Definitions.hex_be.hex_6f.Def_SubsetSumPartialMatch_SubsetSum_PIPELib_B
-- name    : SubsetSumPartialMatch_SubsetSum_PIPELib_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:57:10.379975+00:00
-- url     : https://prove2.me/theorems/be6f103a-4e0c-4854-9b3c-470f30153d5f
-- title:
--   Pipeline library II: prologue, input copy, black-box call of the first stage
-- statement:
--   Code blocks with proved specifications for the logarithmic-cost RAM that start the composed program of one attempt.
--
--   1. **Prologue.** With input of $L$ words, cell $0$ is set to $K = 32L+32$, the register area (cells $4$–$31$) is saved above the input, and cell $4$ holds the constant $1$.
--
--   2. **Input copy.** The input words are copied into memory frame $1$ (addresses $(i+1)K+1$) at cost $O\big((L+40)(\log K + V)\big)$, $V$ the maximal bit length of an input word.
--
--   3. **First stage.** A deterministic program $E$ that outputs $o_E$ on the input with cost at most $T_E$ is simulated inside frame $1$; afterwards frame $1$ holds the memory image of $E$'s halting configuration (in particular $o_E$ in output format), every value has bit length at most (input bit length) $+T_E$, and all frames $j\ge 2$ are still zero. The cost is $O\big((\log K)(L+V) + (\log K)T_E\big)$.
--
--   4. **Copying $o_E$.** The output of $E$, held in frame $1$, is copied into frame $2$ in the input format of the second stage, at cost $O\big((|o_E|+1)(\log K + \log|o_E|) + \mathrm{bits}(o_E)\big)$.
--
--   **Formalization Note** The simulation uses the black-box simulation `spec_simBlock` of RAMLib_Sim with the register triple $(0,5,6)$.
-- source:
--   Proof infrastructure for the composition of the two stages of one attempt in the proof of Theorem 2.2 (p. 14: an attempt draws h, generates the surviving records by Lemma 2.7, and runs Lemma 2.8), mission 'Subset Sum via Partial Match'; RAM model: platform definition SubsetSumPartialMatch_SubsetSum_RAM (logarithmic-cost RAM, Cook--Reckhow 1973). Built on SubsetSumPartialMatch_SubsetSum_RAMLib_{Core,Growth,Sim,Util}.

import Mathlib
import Definitions.hex_56.hex_0b.Def_SubsetSumPartialMatch_SubsetSum_PIPELib_A


/-! PIPE part B: black-box call with cell bounds, prologue, input copy, call of `E`. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem spec_callN {R : SimRegs} {K j : ℕ} (hR : R.OK K) (ω : ℕ → Bool) {Q : Program}
    (hQ : Deterministic Q) {inp out : List ℤ} {T : ℕ}
    (ho : Outputs Q blankTape inp out) (hc : CostWithin Q blankTape inp T) :
    Spec ω (simBlock R Q)
      (fun c => c.mem R.rK = K ∧ c.mem R.rJ = j ∧ ∀ n, c.mem (frameAddr K j n) = initMem inp n)
      (fun c c' => c'.coins = c.coins ∧
        (∃ qm : ℕ → ℤ, Agree R K j c.mem c'.mem qm ∧ outputOf ⟨0, qm, 0, 0⟩ = out ∧
          ∀ a, wordLen (qm a) ≤ wordLen (initMem inp a) + T) ∧
        c'.cost ≤ c.cost + 200 * R.W K j * T) := by
  obtain ⟨t, hhalt, hout, hcost⟩ := outputs_costWithin ho hc
  have hT : (runFor Q blankTape inp t).cost ≤ T := by exact_mod_cast hcost
  refine (spec_simBlock hR ω hQ (initConfig inp) rfl t hhalt).conseq (fun c _ h => h) ?_
  intro c c' _ _ _ ⟨hco, hag, hcost'⟩
  have h0 : (initConfig inp).cost = 0 := rfl
  refine ⟨hco, ⟨_, hag, hout, fun a => ?_⟩, ?_⟩
  · have hg := Reaches.wordLen_le (P := Q) (ω := blankTape) (c := initConfig inp) ⟨t, rfl⟩ a
    rw [h0, add_zero] at hg
    have : ((step Q blankTape)^[t] (initConfig inp)).cost ≤ T := hT
    exact le_trans hg (by simpa [initConfig] using this)
  · rw [h0, mul_zero, add_zero] at hcost'
    have : 200 * R.W K j * ((step Q blankTape)^[t] (initConfig inp)).cost ≤ 200 * R.W K j * T :=
      Nat.mul_le_mul_left _ hT
    omega

def saveStep (k : ℕ) : List Instr := [.add 0 0 4, .store 0 k]

def saveIs (m : ℕ) : List Instr := (List.range' 5 m).flatMap saveStep

theorem saveIs_succ (m : ℕ) : saveIs (m + 1) = saveIs m ++ saveStep (5 + m) := by
  simp [saveIs, List.range'_concat]

theorem save_exec (ω : ℕ → Bool) (m : ℕ) (hm : m ≤ 27) (c : Config) (A0 Wv : ℕ)
    (h0 : c.mem 0 = A0) (h4 : c.mem 4 = 1) (hA : 32 ≤ A0)
    (hWv : ∀ i < 27, wordLen (c.mem (5 + i)) ≤ Wv) :
    (execs (saveIs m) ω c).mem 0 = A0 + m ∧
    (∀ i < m, (execs (saveIs m) ω c).mem (A0 + 1 + i) = c.mem (5 + i)) ∧
    (∀ x, x ≠ 0 → (x ≤ A0 ∨ A0 + m < x) → (execs (saveIs m) ω c).mem x = c.mem x) ∧
    (execs (saveIs m) ω c).coins = c.coins ∧
    (execs (saveIs m) ω c).cost ≤ c.cost + m * (40 + 2 * wordLen ((A0 + 27 : ℕ) : ℤ) + Wv) := by
  induction m with
  | zero => simp [saveIs, h0]
  | succ m ih =>
    obtain ⟨E0, E1, E2, E3, E4⟩ := ih (by omega)
    rw [saveIs_succ, execs_append]
    set c' := execs (saveIs m) ω c
    have r4 : c'.mem 4 = 1 := by rw [E2 4 (by norm_num) (by omega), h4]
    have rk : c'.mem (5 + m) = c.mem (5 + m) := E2 _ (by omega) (by omega)
    have e1 : ((A0 : ℤ) + m + 1).natAbs = A0 + 1 + m := by omega
    have n0 : A0 + 1 + m ≠ 0 := by omega
    refine ⟨?_, fun i hi => ?_, fun x hx0 hx => ?_, ?_, ?_⟩
    · simp [saveStep, execs, exec, Config.write, E0, r4, Function.update_apply, n0]; omega
    · simp only [saveStep, execs, exec, Config.write, E0, r4]
      by_cases him : i = m
      · subst him; simp [Function.update_apply, e1, rk, n0]
      · have : A0 + 1 + i ≠ A0 + 1 + m := by omega
        simp [Function.update_apply, e1, this, show A0 + 1 + i ≠ 0 by omega]
        rw [if_neg him]; exact E1 i (by omega)
    · simp only [saveStep, execs, exec, Config.write, E0, r4]
      have : x ≠ A0 + 1 + m := by omega
      simp [Function.update_apply, e1, this, hx0]
      exact E2 x hx0 (by omega)
    · simp [saveStep, execs, exec, Config.write, E3]
    · simp only [saveStep, execs, exec, Config.write, E0, r4]
      simp [Function.update_apply, e1, n0, rk]
      have w1 : wordLen ((A0 : ℤ) + m) ≤ wordLen ((A0 + 27 : ℕ) : ℤ) := wordLen_mono (by omega)
      have w2 : wordLen ((A0 : ℤ) + m + 1) ≤ wordLen ((A0 + 27 : ℕ) : ℤ) := wordLen_mono (by omega)
      have w3 := hWv m (by omega)
      have a0 := adrLen_le_6 (d := 0) (by norm_num); have a4 := adrLen_le_6 (d := 4) (by norm_num)
      have a5 := adrLen_le_6 (d := 5 + m) (by omega)
      have : (m + 1) * (40 + 2 * wordLen ((A0 + 27 : ℕ) : ℤ) + Wv) =
        m * (40 + 2 * wordLen ((A0 + 27 : ℕ) : ℤ) + Wv) + (40 + 2 * wordLen ((A0 + 27 : ℕ) : ℤ) + Wv) := by ring
      push_cast at w1 w2 this E4 ⊢
      omega

def normPre : List Instr :=
  [.add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .store 0 4, .const 4 1]

def normPost : List Instr := [.const 31 5, .add 10 0 31, .mul 12 2 3, .add 12 12 4, .const 31 28,
  .sub 22 0 31, .const 23 4, .const 24 1, .const 25 0, .const 26 0, .const 14 28, .const 16 0]

theorem normPre_exec (ω : ℕ → Bool) (c : Config) (L0 : ℕ) (h0 : c.mem 0 = L0) (hL : 1 ≤ L0) :
    (execs normPre ω c).mem = Function.update (Function.update (Function.update c.mem 0
      ((32 * L0 : ℕ) : ℤ)) (32 * L0) (c.mem 4)) 4 1 ∧
    (execs normPre ω c).coins = c.coins ∧
    (execs normPre ω c).cost ≤ c.cost + 200 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) +
      wordLen (c.mem 4) := by
  have e : ((L0 : ℤ) + L0 + (L0 + L0) + (L0 + L0 + (L0 + L0)) + (L0 + L0 + (L0 + L0) +
      (L0 + L0 + (L0 + L0))) + (L0 + L0 + (L0 + L0) + (L0 + L0 + (L0 + L0)) + (L0 + L0 + (L0 + L0) +
      (L0 + L0 + (L0 + L0))))) = ((32 * L0 : ℕ) : ℤ) := by push_cast; ring
  have n4 : 32 * L0 ≠ 4 := by omega
  have n0 : 32 * L0 ≠ 0 := by omega
  have na : (32 * (L0 : ℤ)).natAbs = 32 * L0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [normPre, execs, exec, Config.write, h0]
    simp [Function.update_apply, e, n4, n0, na]
  · simp [normPre, execs, exec, Config.write]
  · simp only [normPre, execs, exec, Config.write, h0]
    simp [Function.update_apply, e, n4, n0, na]
    have b : ∀ x : ℕ, x ≤ 32 * L0 + 32 → wordLen (x : ℤ) ≤ wordLen ((32 * L0 + 32 : ℕ) : ℤ) :=
      fun x hx => wl_nat_le hx
    have w1 := b L0 (by omega); have w2 := b (2 * L0) (by omega); have w3 := b (4 * L0) (by omega)
    have w4 := b (8 * L0) (by omega); have w5 := b (16 * L0) (by omega)
    have w6 := b (32 * L0) (by omega)
    push_cast at w1 w2 w3 w4 w5 w6
    have a0 := adrLen_le_6 (d := 0) (by norm_num); have a4 := adrLen_le_6 (d := 4) (by norm_num)
    have : ((2 : ℤ) * L0) = L0 + L0 := by ring
    have : ((4 : ℤ) * L0) = L0 + L0 + (L0 + L0) := by ring
    have : ((8 : ℤ) * L0) = L0 + L0 + (L0 + L0) + (L0 + L0 + (L0 + L0)) := by ring
    have : ((16 : ℤ) * L0) = L0 + L0 + (L0 + L0) + (L0 + L0 + (L0 + L0)) + (L0 + L0 + (L0 + L0) +
      (L0 + L0 + (L0 + L0))) := by ring
    simp_all only
    have := one_le_wordLen ((32 * (L0 : ℤ) + 32))
    omega


def pro0 : List Instr := normPre ++ saveIs 27 ++ [.const 31 5, .add 0 0 31]

theorem pro0_nonJump : ∀ i ∈ pro0, i.NonJump := by
  intro i hi
  simp only [pro0, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · simp only [normPre, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with h | h | h | h | h | h | h <;> subst h <;> trivial
  · simp only [saveIs, List.mem_flatMap, saveStep, List.mem_cons, List.mem_nil_iff, or_false] at hi
    obtain ⟨k, -, h | h⟩ := hi <;> subst h <;> trivial
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with h | h <;> subst h <;> trivial

/-- State after the prologue: `cell 0 = K = 32 L + 32`, `cell 4 = 1`, cells `1..3` untouched,
the input words `4..31` saved at `32 L + (k - 4)`, all other cells `≥ 32` untouched. -/
def P0 (inp : List ℤ) (c : Config) : Prop :=
  c.mem 0 = ((32 * inp.length + 32 : ℕ) : ℤ) ∧ c.mem 4 = 1 ∧
    (∀ i, 1 ≤ i → i ≤ 3 → c.mem i = initMem inp i) ∧
    (∀ i < 28, c.mem (32 * inp.length + i) = initMem inp (4 + i)) ∧
    (∀ x, 32 ≤ x → (x < 32 * inp.length ∨ 32 * inp.length + 28 ≤ x) → c.mem x = initMem inp x)

theorem pro0_exec (ω : ℕ → Bool) (inp : List ℤ) (hL : 2 ≤ inp.length) (V : ℕ)
    (hV : ∀ i, wordLen (initMem inp i) ≤ V) (c : Config) (hc : c.mem = initMem inp) :
    P0 inp (execs pro0 ω c) ∧ (execs pro0 ω c).coins = c.coins ∧
    (execs pro0 ω c).cost ≤ c.cost + 400 * wordLen ((32 * inp.length + 32 : ℕ) : ℤ) + 28 * V +
      1200 := by
  set L := inp.length with hLdef
  have h0 : c.mem 0 = L := by rw [hc]; rfl
  obtain ⟨M1, O1, C1⟩ := normPre_exec ω c L h0 (by omega)
  set c1 := execs normPre ω c
  have c1_0 : c1.mem 0 = ((32 * L : ℕ) : ℤ) := by
    rw [M1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
  have c1_4 : c1.mem 4 = 1 := by rw [M1, Function.update_self]
  have c1_x : ∀ x, x ≠ 0 → x ≠ 4 → x ≠ 32 * L → c1.mem x = c.mem x := by
    intro x a b d
    rw [M1, Function.update_of_ne b, Function.update_of_ne d, Function.update_of_ne a]
  have c1_A : c1.mem (32 * L) = c.mem 4 := by
    rw [M1, Function.update_of_ne (by omega), Function.update_self]
  obtain ⟨S0, S1, S2, S3, S4⟩ := save_exec ω 27 le_rfl c1 (32 * L) V c1_0 c1_4 (by omega)
    (fun i hi => by rw [c1_x _ (by omega) (by omega) (by omega), hc]; exact hV _)
  set c2 := execs (saveIs 27) ω c1
  have hexe : execs pro0 ω c = execs [.const 31 5, .add 0 0 31] ω c2 := by
    simp only [pro0, execs_append]; rfl
  have c2_31 : c2.mem 31 = c1.mem 31 := S2 31 (by omega) (by omega)
  have e3 : (execs [.const 31 5, .add 0 0 31] ω c2).mem =
      Function.update (Function.update c2.mem 31 5) 0 (c2.mem 0 + 5) := by
    simp only [execs_cons, execs_nil, exec, Config.write, Function.update_self,
      Function.update_of_ne (show (0 : ℕ) ≠ 31 by decide)]
  have k3 : (execs [.const 31 5, .add 0 0 31] ω c2).cost ≤ c2.cost + 50 +
      wordLen ((32 * L + 32 : ℕ) : ℤ) := by
    simp only [execs_cons, execs_nil, exec, Config.write, Function.update_self,
      Function.update_of_ne (show (0 : ℕ) ≠ 31 by decide), S0]
    have w1 : wordLen (((32 * L : ℕ) : ℤ) + 27) ≤ wordLen ((32 * L + 32 : ℕ) : ℤ) :=
      wordLen_mono (by omega)
    have w1' : wordLen (((32 * L : ℕ) : ℤ) + ((27 : ℕ) : ℤ)) ≤ wordLen ((32 * L + 32 : ℕ) : ℤ) :=
      wordLen_mono (by omega)
    have w5 : wordLen (5 : ℤ) = 4 := by decide
    have a31 : adrLen 31 ≤ 6 := adrLen_le_6 (by norm_num)
    have a0 : adrLen 0 ≤ 6 := adrLen_le_6 (by norm_num)
    omega
  have hc2 : ∀ x, x ≠ 0 → x ≠ 31 → (execs pro0 ω c).mem x = c2.mem x := by
    intro x a b
    rw [hexe, e3, Function.update_of_ne a, Function.update_of_ne b]
  refine ⟨⟨?_, ?_, fun i h1 h3 => ?_, fun i hi => ?_, fun x hx hx' => ?_⟩, ?_, ?_⟩
  · rw [hexe, e3, Function.update_self, S0]; push_cast; ring
  · rw [hc2 4 (by decide) (by decide), S2 4 (by decide) (by omega), c1_4]
  · rw [hc2 i (by omega) (by omega), S2 i (by omega) (by omega),
      c1_x i (by omega) (by omega) (by omega), hc]
  · rw [hc2 _ (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [Nat.add_zero, S2 _ (by omega) (by omega), c1_A, hc]
    · have := S1 (i - 1) (by omega)
      rw [show 32 * L + 1 + (i - 1) = 32 * L + i by omega] at this
      rw [this, c1_x _ (by omega) (by omega) (by omega), hc, show 5 + (i - 1) = 4 + i by omega]
  · rw [hc2 x (by omega) (by omega), S2 x (by omega) (by omega),
      c1_x x (by omega) (by omega) (by omega), hc]
  · rw [hexe]; simp only [execs_cons, execs_nil, exec, Config.write]; rw [S3, O1]
  · rw [hexe]
    have w1 : wordLen ((32 * L + 27 : ℕ) : ℤ) ≤ wordLen ((32 * L + 32 : ℕ) : ℤ) := wl_nat_le (by omega)
    have w2 : wordLen (c.mem 4) ≤ V := by rw [hc]; exact hV 4
    have : 27 * (40 + 2 * wordLen ((32 * L + 27 : ℕ) : ℤ) + V) ≤
        1080 + 54 * wordLen ((32 * L + 32 : ℕ) : ℤ) + 27 * V := by nlinarith
    have := le_trans k3 (Nat.add_le_add_right (Nat.add_le_add_right S4 _) _)
    omega

/-! ## Copying the input into frame 1 -/

def Base (K : ℕ) (c₀ c : Config) : Prop :=
  c.mem 0 = K ∧ c.mem 4 = 1 ∧ c.coins = c₀.coins ∧
    ∀ x, (1 ≤ x ∧ x ≤ 3 ∨ 32 ≤ x) → (∀ i, x ≠ frameAddr K 1 i) → c.mem x = c₀.mem x

def Fk (K : ℕ) (inp : List ℤ) (c₀ : Config) (k : ℕ) (c : Config) : Prop :=
  (∀ i < k, c.mem (frameAddr K 1 i) = initMem inp i) ∧
    ∀ i, k ≤ i → c.mem (frameAddr K 1 i) = c₀.mem (frameAddr K 1 i)

theorem frameAddr_add_mul (K j k i : ℕ) : frameAddr K j k + i * K = frameAddr K j (k + i) := by
  unfold frameAddr; ring

theorem wl_frameAddr_le' (K j i : ℕ) (hj : j ≤ K) (hi : i + 1 ≤ K) :
    wordLen ((frameAddr K j i : ℕ) : ℤ) ≤ 3 * wordLen (K : ℤ) := by
  have h1 : frameAddr K j i ≤ K * K + K := by
    unfold frameAddr; nlinarith
  have h2 := wordLen_mul_le_add (K : ℤ) (K : ℤ)
  have h3 := wordLen_add_le ((K : ℤ) * K) (K : ℤ)
  have h4 : wordLen ((frameAddr K j i : ℕ) : ℤ) ≤ wordLen ((K : ℤ) * K + K) :=
    wordLen_mono (by push_cast; rw [show ((K : ℤ) * K + K).natAbs = K * K + K by
      rw [show ((K : ℤ) * K + K) = ((K * K + K : ℕ) : ℤ) by push_cast; ring]; rfl]; omega)
  omega

theorem stage_copy (ω : ℕ → Bool) (inp : List ℤ) (K k src n Vw : ℕ) (c₀ : Config)
    (hK : 32 ≤ K) (hkn : k + n + 1 ≤ K) (hsrc : (1 ≤ src ∧ src + n ≤ 4) ∨ (32 ≤ src ∧ src + n ≤ K))
    (hVw : ∀ i, wordLen (initMem inp i) ≤ Vw) :
    Spec ω pcopy
      (fun c => Base K c₀ c ∧ Fk K inp c₀ k c ∧ c.mem 11 = src ∧ c.mem 12 = frameAddr K 1 k ∧
        c.mem 14 = n ∧ c.mem 15 = 1 ∧ ∀ i < n, c.mem (src + i) = initMem inp (k + i))
      (fun c c' => Base K c₀ c' ∧ Fk K inp c₀ (k + n) c' ∧
        c'.cost ≤ c.cost + n * (200 + 12 * wordLen (K : ℤ) + 2 * Vw) + 20) := by
  have hF : ∀ i, K ≤ frameAddr K 1 i := fun i => le_frameAddr K 1 i
  have hP := spec_pcopy ω K src 1 (frameAddr K 1 k) n (by omega) (by have := hF k; omega)
    (fun i hi => by omega) (fun i hi i' hi' => by have := hF (k + i'); rw [← frameAddr_add_mul] at this; omega)
  refine hP.conseq ?_ ?_
  · rintro c _ ⟨⟨h0, h4, -, -⟩, -, h11, h12, h14, h15, -⟩
    exact ⟨h0, h4, h11, h12, h14, h15⟩
  rintro c c' _ _ ⟨⟨h0, h4, hco, hfr⟩, hFk, -, -, -, -, hsv⟩ ⟨hcp, hkept, hco', hcost⟩
  have hdst : ∀ i, frameAddr K 1 k + i * K = frameAddr K 1 (k + i) := frameAddr_add_mul K 1 k
  have notdst : ∀ x, x < K → ∀ i < n, x ≠ frameAddr K 1 k + i * K := fun x hx i _ => by
    have := hF (k + i); rw [hdst]; omega
  refine ⟨⟨?_, ?_, hco'.trans hco, fun x hx hxf => ?_⟩, ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hkept 0 (by decide) (by decide) (by decide) (by decide) (notdst 0 (by omega)), h0]
  · rw [hkept 4 (by decide) (by decide) (by decide) (by decide) (notdst 4 (by omega)), h4]
  · rw [hkept x (by omega) (by omega) (by omega) (by omega) (fun i _ => by rw [hdst]; exact hxf _)]
    exact hfr x hx hxf
  · rcases Nat.lt_or_ge i k with h | h
    · have hne : ∀ i' < n, frameAddr K 1 i ≠ frameAddr K 1 k + i' * K := fun i' _ e => by
        rw [hdst] at e; have := frameAddr_inj (by omega) e; omega
      have := hF i
      rw [hkept _ (by omega) (by omega) (by omega) (by omega) hne]; exact hFk.1 i h
    · have := hcp (i - k) (by omega)
      rw [hdst, show k + (i - k) = i by omega] at this
      rw [this, Nat.mul_one, hsv (i - k) (by omega), show k + (i - k) = i by omega]
  · have hne : ∀ i' < n, frameAddr K 1 i ≠ frameAddr K 1 k + i' * K := fun i' _ e => by
      rw [hdst] at e; have := frameAddr_inj (by omega) e; omega
    have := hF i
    rw [hkept _ (by omega) (by omega) (by omega) (by omega) hne]; exact hFk.2 i (by omega)
  · have hwK : wordLen ((src + n * 1 : ℕ) : ℤ) ≤ wordLen (K : ℤ) := wl_nat_le (by omega)
    have hwF : wordLen ((frameAddr K 1 k + n * K : ℕ) : ℤ) ≤ 3 * wordLen (K : ℤ) := by
      rw [hdst]; exact wl_frameAddr_le' K 1 (k + n) (by omega) hkn
    have hwn : wordLen (n : ℤ) ≤ wordLen (K : ℤ) := wl_nat_le (by omega)
    have hsum : ∑ i ∈ Finset.range n, 2 * wordLen (c.mem (src + i * 1)) ≤ n * (2 * Vw) := by
      have : ∀ i ∈ Finset.range n, 2 * wordLen (c.mem (src + i * 1)) ≤ 2 * Vw := fun i hi => by
        rw [Nat.mul_one, hsv i (Finset.mem_range.mp hi)]; have := hVw (k + i); omega
      have := Finset.sum_le_sum this
      simpa [mul_comm] using this
    have a14 : adrLen 14 ≤ 6 := adrLen_le_6 (by norm_num)
    have a4 : adrLen 4 ≤ 6 := adrLen_le_6 (by norm_num)
    have e1 : wordLen ((1 : ℕ) : ℤ) = 2 := by decide
    have hc : pcopyC K src 1 (frameAddr K 1 k) n + loopCost 14 4 n ≤
        200 + 12 * wordLen (K : ℤ) := by
      unfold pcopyC loopCost; omega
    have := Nat.mul_le_mul_left n hc
    have : n * (200 + 12 * wordLen (K : ℤ)) + n * (2 * Vw) =
      n * (200 + 12 * wordLen (K : ℤ) + 2 * Vw) := by ring
    omega

def s1a : List Instr := [.const 16 32, .div 16 0 16, .sub 16 16 4, .add 17 0 4, .store 17 16]
def s1b : List Instr := [.const 11 1, .add 12 0 0, .add 12 12 4, .const 14 3, .const 15 1]
def s1c : List Instr := [.const 16 32, .sub 11 0 16, .add 12 0 0, .add 12 12 12, .add 12 12 0,
  .add 12 12 4, .const 14 28, .const 15 1]
def s1d : List Instr := [.const 11 32, .const 16 33, .mul 12 0 16, .add 12 12 4, .const 16 32,
  .div 14 0 16, .sub 14 14 4, .const 15 1]


theorem a6 {d : ℕ} (h : d < 32) : adrLen d ≤ 6 := adrLen_le_6 h

theorem s1a_exec (ω : ℕ → Bool) (c : Config) (L K : ℕ) (hK : K = 32 * L + 32) (h0 : c.mem 0 = (K : ℤ))
    (h4 : c.mem 4 = 1) :
    (execs s1a ω c).mem (frameAddr K 1 0) = L ∧
    (∀ x, x ≠ 16 → x ≠ 17 → x ≠ frameAddr K 1 0 → (execs s1a ω c).mem x = c.mem x) ∧
    (execs s1a ω c).coins = c.coins ∧
    (execs s1a ω c).cost ≤ c.cost + 100 + 20 * wordLen (K : ℤ) := by
  subst hK
  have hF : frameAddr (32 * L + 32) 1 0 = 32 * L + 33 := by unfold frameAddr; ring
  rw [hF]
  have e1 : ((32 * L + 32 : ℕ) : ℤ) / 32 - 1 = L := by push_cast; omega
  have e2 : (((32 * L + 32 : ℕ) : ℤ) + 1).natAbs = 32 * L + 33 := by omega
  simp only [s1a, execs_cons, execs_nil, exec, Config.write, Function.update_self,
    Function.update_of_ne (show (0 : ℕ) ≠ 16 by decide), Function.update_of_ne (show (16 : ℕ) ≠ 17 by decide),
    Function.update_of_ne (show (4 : ℕ) ≠ 16 by decide), Function.update_of_ne (show (0 : ℕ) ≠ 17 by decide),
    Function.update_of_ne (show (4 : ℕ) ≠ 17 by decide), h0, h4, e1, e2]
  refine ⟨by simp, fun x a b d => by simp [Function.update_apply, a, b, d], trivial, ?_⟩
  have w32 : wordLen (32 : ℤ) = 7 := by decide
  have wL : wordLen ((L : ℤ) + 1) ≤ wordLen ((32 * L + 32 : ℕ) : ℤ) := wordLen_mono (by omega)
  have wL' : wordLen (L : ℤ) ≤ wordLen ((32 * L + 32 : ℕ) : ℤ) := wordLen_mono (by omega)
  have wK1 : wordLen (((32 * L + 32 : ℕ) : ℤ) + 1) ≤ wordLen ((32 * L + 32 : ℕ) : ℤ) + 2 := by
    have := wordLen_add_le ((32 * L + 32 : ℕ) : ℤ) 1; simpa using this
  have e3 : ((32 * L + 32 : ℕ) : ℤ) / 32 = L + 1 := by push_cast; omega
  rw [e3]
  have := a6 (d := 16) (by norm_num); have := a6 (d := 17) (by norm_num)
  have := a6 (d := 0) (by norm_num); have := a6 (d := 4) (by norm_num)
  simp only [wordLen_one]
  nlinarith

theorem regs_exec_cost (D x : ℕ) (hx : x ≤ D) : x ≤ D := hx

theorem s1b_exec (ω : ℕ → Bool) (c : Config) (K : ℕ) (h0 : c.mem 0 = K) (h4 : c.mem 4 = 1) :
    (execs s1b ω c).mem 11 = 1 ∧ (execs s1b ω c).mem 12 = frameAddr K 1 1 ∧
    (execs s1b ω c).mem 14 = 3 ∧ (execs s1b ω c).mem 15 = 1 ∧
    (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 14 → x ≠ 15 → (execs s1b ω c).mem x = c.mem x) ∧
    (execs s1b ω c).coins = c.coins ∧
    (execs s1b ω c).cost ≤ c.cost + 100 + 10 * wordLen (K : ℤ) := by
  simp only [s1b, execs_cons, execs_nil, exec, Config.write, Function.update_self,
    Function.update_apply, h0, h4, frameAddr]
  simp only [show (0 : ℕ) = 11 ↔ False by decide, show (12 : ℕ) = 11 ↔ False by decide,
    show (4 : ℕ) = 11 ↔ False by decide, show (14 : ℕ) = 11 ↔ False by decide,
    show (15 : ℕ) = 11 ↔ False by decide, show (14 : ℕ) = 12 ↔ False by decide,
    show (15 : ℕ) = 12 ↔ False by decide, show (15 : ℕ) = 14 ↔ False by decide,
    show (11 : ℕ) = 12 ↔ False by decide, show (11 : ℕ) = 14 ↔ False by decide,
    show (11 : ℕ) = 15 ↔ False by decide, show (12 : ℕ) = 14 ↔ False by decide,
    show (12 : ℕ) = 15 ↔ False by decide, show (14 : ℕ) = 15 ↔ False by decide,
    show (0 : ℕ) = 12 ↔ False by decide, show (4 : ℕ) = 12 ↔ False by decide, if_false, if_true, h0, h4]
  refine ⟨(by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), fun x a b d e => by simp [a, b, d, e], trivial, ?_⟩
  have w2 := wordLen_add_le (K : ℤ) (K : ℤ)
  have := a6 (d := 11) (by norm_num); have := a6 (d := 12) (by norm_num)
  have := a6 (d := 0) (by norm_num); have := a6 (d := 4) (by norm_num)
  have := a6 (d := 14) (by norm_num); have := a6 (d := 15) (by norm_num)
  have w3 : wordLen (3 : ℤ) = 3 := by decide
  simp only [wordLen_one]
  omega

theorem s1c_exec (ω : ℕ → Bool) (c : Config) (L K : ℕ) (hK : K = 32 * L + 32) (h0 : c.mem 0 = (K : ℤ))
    (h4 : c.mem 4 = 1) :
    (execs s1c ω c).mem 11 = ((32 * L : ℕ) : ℤ) ∧
    (execs s1c ω c).mem 12 = frameAddr K 1 4 ∧
    (execs s1c ω c).mem 14 = 28 ∧ (execs s1c ω c).mem 15 = 1 ∧
    (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 14 → x ≠ 15 → x ≠ 16 → (execs s1c ω c).mem x = c.mem x) ∧
    (execs s1c ω c).coins = c.coins ∧
    (execs s1c ω c).cost ≤ c.cost + 200 + 20 * wordLen (K : ℤ) := by
  subst hK
  simp only [s1c, execs_cons, execs_nil, exec, Config.write, Function.update_self,
    Function.update_apply, h0, h4, frameAddr]
  simp only [show (0 : ℕ) = 4 ↔ False by decide, show (0 : ℕ) = 11 ↔ False by decide, show (0 : ℕ) = 12 ↔ False by decide, show (0 : ℕ) = 14 ↔ False by decide, show (0 : ℕ) = 15 ↔ False by decide, show (0 : ℕ) = 16 ↔ False by decide, show (4 : ℕ) = 0 ↔ False by decide, show (4 : ℕ) = 11 ↔ False by decide, show (4 : ℕ) = 12 ↔ False by decide, show (4 : ℕ) = 14 ↔ False by decide, show (4 : ℕ) = 15 ↔ False by decide, show (4 : ℕ) = 16 ↔ False by decide, show (11 : ℕ) = 0 ↔ False by decide, show (11 : ℕ) = 4 ↔ False by decide, show (11 : ℕ) = 12 ↔ False by decide, show (11 : ℕ) = 14 ↔ False by decide, show (11 : ℕ) = 15 ↔ False by decide, show (11 : ℕ) = 16 ↔ False by decide, show (12 : ℕ) = 0 ↔ False by decide, show (12 : ℕ) = 4 ↔ False by decide, show (12 : ℕ) = 11 ↔ False by decide, show (12 : ℕ) = 14 ↔ False by decide, show (12 : ℕ) = 15 ↔ False by decide, show (12 : ℕ) = 16 ↔ False by decide, show (14 : ℕ) = 0 ↔ False by decide, show (14 : ℕ) = 4 ↔ False by decide, show (14 : ℕ) = 11 ↔ False by decide, show (14 : ℕ) = 12 ↔ False by decide, show (14 : ℕ) = 15 ↔ False by decide, show (14 : ℕ) = 16 ↔ False by decide, show (15 : ℕ) = 0 ↔ False by decide, show (15 : ℕ) = 4 ↔ False by decide, show (15 : ℕ) = 11 ↔ False by decide, show (15 : ℕ) = 12 ↔ False by decide, show (15 : ℕ) = 14 ↔ False by decide, show (15 : ℕ) = 16 ↔ False by decide, show (16 : ℕ) = 0 ↔ False by decide, show (16 : ℕ) = 4 ↔ False by decide, show (16 : ℕ) = 11 ↔ False by decide, show (16 : ℕ) = 12 ↔ False by decide, show (16 : ℕ) = 14 ↔ False by decide, show (16 : ℕ) = 15 ↔ False by decide, if_false, if_true, h0, h4]
  refine ⟨(by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), fun x a b d e f => by simp [a, b, d, e, f],
    trivial, ?_⟩
  set K := ((32 * L + 32 : ℕ) : ℤ) with hK
  have w2 := wordLen_add_le K K
  have w4 : wordLen (K + K + (K + K)) ≤ wordLen K + 4 := by
    have := wordLen_mul_le_add 4 K
    rw [show K + K + (K + K) = 4 * K by ring]; have h4' : wordLen (4 : ℤ) = 4 := by decide
    omega
  have w5 : wordLen (K + K + (K + K) + K) ≤ wordLen K + 4 := by
    have := wordLen_mul_le_add 5 K
    rw [show K + K + (K + K) + K = 5 * K by ring]; have h4' : wordLen (5 : ℤ) = 4 := by decide
    omega
  have w6 := wordLen_add_le (K + K + (K + K) + K) 1
  have w7 : wordLen (K - 32) ≤ wordLen K := wordLen_mono (by omega)
  have := a6 (d := 11) (by norm_num); have := a6 (d := 12) (by norm_num)
  have := a6 (d := 0) (by norm_num); have := a6 (d := 4) (by norm_num)
  have := a6 (d := 14) (by norm_num); have := a6 (d := 15) (by norm_num)
  have := a6 (d := 16) (by norm_num)
  have : wordLen (32 : ℤ) = 7 := by decide
  have : wordLen (28 : ℤ) = 6 := by decide
  simp only [wordLen_one] at *
  omega

theorem s1d_exec (ω : ℕ → Bool) (c : Config) (L K : ℕ) (hK : K = 32 * L + 32) (h0 : c.mem 0 = (K : ℤ))
    (h4 : c.mem 4 = 1) :
    (execs s1d ω c).mem 11 = 32 ∧
    (execs s1d ω c).mem 12 = frameAddr K 1 32 ∧
    (execs s1d ω c).mem 14 = L ∧ (execs s1d ω c).mem 15 = 1 ∧
    (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 14 → x ≠ 15 → x ≠ 16 → (execs s1d ω c).mem x = c.mem x) ∧
    (execs s1d ω c).coins = c.coins ∧
    (execs s1d ω c).cost ≤ c.cost + 200 + 20 * wordLen (K : ℤ) := by
  subst hK
  simp only [s1d, execs_cons, execs_nil, exec, Config.write, Function.update_self,
    Function.update_apply, h0, h4, frameAddr]
  simp only [show (0 : ℕ) = 4 ↔ False by decide, show (0 : ℕ) = 11 ↔ False by decide, show (0 : ℕ) = 12 ↔ False by decide, show (0 : ℕ) = 14 ↔ False by decide, show (0 : ℕ) = 15 ↔ False by decide, show (0 : ℕ) = 16 ↔ False by decide, show (4 : ℕ) = 0 ↔ False by decide, show (4 : ℕ) = 11 ↔ False by decide, show (4 : ℕ) = 12 ↔ False by decide, show (4 : ℕ) = 14 ↔ False by decide, show (4 : ℕ) = 15 ↔ False by decide, show (4 : ℕ) = 16 ↔ False by decide, show (11 : ℕ) = 0 ↔ False by decide, show (11 : ℕ) = 4 ↔ False by decide, show (11 : ℕ) = 12 ↔ False by decide, show (11 : ℕ) = 14 ↔ False by decide, show (11 : ℕ) = 15 ↔ False by decide, show (11 : ℕ) = 16 ↔ False by decide, show (12 : ℕ) = 0 ↔ False by decide, show (12 : ℕ) = 4 ↔ False by decide, show (12 : ℕ) = 11 ↔ False by decide, show (12 : ℕ) = 14 ↔ False by decide, show (12 : ℕ) = 15 ↔ False by decide, show (12 : ℕ) = 16 ↔ False by decide, show (14 : ℕ) = 0 ↔ False by decide, show (14 : ℕ) = 4 ↔ False by decide, show (14 : ℕ) = 11 ↔ False by decide, show (14 : ℕ) = 12 ↔ False by decide, show (14 : ℕ) = 15 ↔ False by decide, show (14 : ℕ) = 16 ↔ False by decide, show (15 : ℕ) = 0 ↔ False by decide, show (15 : ℕ) = 4 ↔ False by decide, show (15 : ℕ) = 11 ↔ False by decide, show (15 : ℕ) = 12 ↔ False by decide, show (15 : ℕ) = 14 ↔ False by decide, show (15 : ℕ) = 16 ↔ False by decide, show (16 : ℕ) = 0 ↔ False by decide, show (16 : ℕ) = 4 ↔ False by decide, show (16 : ℕ) = 11 ↔ False by decide, show (16 : ℕ) = 12 ↔ False by decide, show (16 : ℕ) = 14 ↔ False by decide, show (16 : ℕ) = 15 ↔ False by decide, if_false, if_true, h0, h4]
  have e3 : ((32 * L + 32 : ℕ) : ℤ) / 32 = L + 1 := by push_cast; omega
  rw [e3]
  refine ⟨(by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), fun x a b d e f => by simp [a, b, d, e, f],
    trivial, ?_⟩
  set K := ((32 * L + 32 : ℕ) : ℤ) with hK
  have w1 := wordLen_mul_le_add K 33
  have w2 := wordLen_add_le (K * 33) 1
  have m1 := wordLen_mul_le K 33
  have m2 := wordLen_mul_le K 32
  have wd : wordLen (K / 32) ≤ wordLen K := wordLen_div_le K 32
  rw [e3] at wd
  have := a6 (d := 11) (by norm_num); have := a6 (d := 12) (by norm_num)
  have := a6 (d := 0) (by norm_num); have := a6 (d := 4) (by norm_num)
  have := a6 (d := 14) (by norm_num); have := a6 (d := 15) (by norm_num)
  have := a6 (d := 16) (by norm_num)
  have : wordLen (32 : ℤ) = 7 := by decide
  have : wordLen (33 : ℤ) = 7 := by decide
  simp only [wordLen_one, show wordLen (33 : ℤ) = 7 by decide, show wordLen (32 : ℤ) = 7 by decide] at *
  omega

theorem spec_seq' {ω : ℕ → Bool} {B₁ B₂ : Block} {P Q R : Config → Prop}
    (h₁ : Spec ω B₁ P (fun _ c' => Q c')) (h₂ : Spec ω B₂ Q (fun _ c' => R c')) :
    Spec ω (B₁.seq B₂) P (fun _ c' => R c') :=
  (spec_seq h₁ h₂ (fun _ _ _ _ _ h => h)).conseq (fun _ _ h => h)
    (fun _ _ _ _ _ ⟨_, _, _, h⟩ => h)

theorem spec_straight' {ω : ℕ → Bool} (is : List Instr) (hnj : ∀ i ∈ is, i.NonJump)
    {P Q : Config → Prop} (h : ∀ c, P c → Q { execs is ω c with pc := 0 }) :
    Spec ω (Block.straight is) P (fun _ c' => Q c') :=
  (spec_straight ω is hnj).conseq (fun _ _ _ => trivial) (fun c c' _ _ hP e => by rw [e]; exact h c hP)

def inCopy : Block := (S1 s1a).seq (((S1 s1b).seq pcopy).seq (((S1 s1c).seq pcopy).seq
  ((S1 s1d).seq pcopy)))

theorem inCopy_noRand : inCopy.NoRand := by
  unfold inCopy
  refine (Block.noRand_straight (by simp [s1a])).seq
    (((Block.noRand_straight (by simp [s1b])).seq pcopy_noRand).seq
    (((Block.noRand_straight (by simp [s1c])).seq pcopy_noRand).seq
      ((Block.noRand_straight (by simp [s1d])).seq pcopy_noRand)))

def inCost (L D V : ℕ) : ℕ := (L + 40) * (500 + 40 * D + 2 * V)

theorem spec_inCopy (ω : ℕ → Bool) (inp : List ℤ) (hL : 2 ≤ inp.length) (V : ℕ)
    (hV : ∀ i, wordLen (initMem inp i) ≤ V) (c₀ : Config) (hP0 : P0 inp c₀) :
    Spec ω inCopy (fun c => c = c₀)
      (fun _ c' => Base (32 * inp.length + 32) c₀ c' ∧
        Fk (32 * inp.length + 32) inp c₀ (32 + inp.length) c' ∧
        c'.cost ≤ c₀.cost + inCost inp.length (wordLen ((32 * inp.length + 32 : ℕ) : ℤ)) V) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = inp.length := ⟨_, rfl⟩
  rw [← hLdef] at hL ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * L + 32 := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨D, hD⟩ : ∃ D, D = wordLen (K : ℤ) := ⟨_, rfl⟩
  rw [← hD]
  obtain ⟨p0, p4, p13, psave, pfar⟩ := hP0
  rw [← hLdef, ← hK] at p0
  rw [← hLdef] at psave pfar
  have hFK : ∀ i, K ≤ frameAddr K 1 i := fun i => le_frameAddr K 1 i
  have hDL : wordLen ((L : ℕ) : ℤ) ≤ D := by rw [hD]; exact wl_nat_le (by omega)
  -- stage a
  have stA : Spec ω (S1 s1a) (fun c => c = c₀) (fun _ c' => Base K c₀ c' ∧ Fk K inp c₀ 1 c' ∧
      c'.cost ≤ c₀.cost + (100 + 20 * D)) := by
    refine spec_straight' s1a (by simp [s1a, Instr.NonJump]) ?_
    intro c hc; rw [hc]
    obtain ⟨a0, akept, aco, acost⟩ := s1a_exec ω c₀ L K hK p0 p4
    have hne : ∀ i, 1 ≤ i → frameAddr K 1 i ≠ frameAddr K 1 0 := fun i hi e => by
      have := frameAddr_inj (by omega) e; omega
    refine ⟨⟨?_, ?_, aco, fun x hx hxf => ?_⟩, ⟨fun i hi => ?_, fun i hi => ?_⟩, by
      show (execs s1a ω c₀).cost ≤ _; omega⟩
    · show (execs s1a ω c₀).mem 0 = K
      rw [akept 0 (by decide) (by decide) (by have := hFK 0; omega), p0]
    · show (execs s1a ω c₀).mem 4 = 1
      rw [akept 4 (by decide) (by decide) (by have := hFK 0; omega), p4]
    · exact akept x (by omega) (by omega) (hxf 0)
    · have : i = 0 := by omega
      subst this; show (execs s1a ω c₀).mem _ = _; rw [a0, hLdef]; rfl
    · show (execs s1a ω c₀).mem _ = _
      have := hFK i
      exact akept _ (by omega) (by omega) (hne i hi)
  -- generic: straight setup preserving Base and Fk
  have keep : ∀ (is : List Instr) (k : ℕ) (c : Config),
      Base K c₀ c → Fk K inp c₀ k c →
      (∀ x, 32 ≤ x → (execs is ω c).mem x = c.mem x) →
      (∀ x, 1 ≤ x → x ≤ 4 → (execs is ω c).mem x = c.mem x) →
      (execs is ω c).mem 0 = c.mem 0 → (execs is ω c).coins = c.coins →
      Base K c₀ (execs is ω c) ∧ Fk K inp c₀ k (execs is ω c) := by
    intro is k c ⟨b0, b4, bco, bfr⟩ ⟨f1, f2⟩ h32 hlow h0' hco'
    refine ⟨⟨by rw [h0', b0], by rw [hlow 4 (by norm_num) le_rfl, b4], hco'.trans bco,
      fun x hx hxf => ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
    · rcases hx with hx | hx
      · rw [hlow x hx.1 (by omega)]; exact bfr x (Or.inl hx) hxf
      · rw [h32 x hx]; exact bfr x (Or.inr hx) hxf
    · rw [h32 _ (by have := hFK i; omega)]; exact f1 i hi
    · rw [h32 _ (by have := hFK i; omega)]; exact f2 i hi
  have hVw := hV
  -- stage b
  have stB : Spec ω ((S1 s1b).seq pcopy)
      (fun c => Base K c₀ c ∧ Fk K inp c₀ 1 c ∧ c.cost ≤ c₀.cost + (100 + 20 * D))
      (fun _ c' => Base K c₀ c' ∧ Fk K inp c₀ 4 c' ∧
        c'.cost ≤ c₀.cost + (100 + 20 * D) + (100 + 10 * D) +
          (3 * (200 + 12 * D + 2 * V) + 20)) := by
    refine spec_seq' (Q := fun c => (Base K c₀ c ∧ Fk K inp c₀ 1 c ∧ c.mem 11 = (1 : ℕ) ∧
        c.mem 12 = frameAddr K 1 1 ∧ c.mem 14 = (3 : ℕ) ∧ c.mem 15 = 1 ∧
        ∀ i < 3, c.mem (1 + i) = initMem inp (1 + i)) ∧
        c.cost ≤ c₀.cost + (100 + 20 * D) + (100 + 10 * D)) ?_ ?_
    · refine spec_straight' s1b (by simp [s1b, Instr.NonJump]) ?_
      rintro c ⟨hB, hF, hc⟩
      obtain ⟨b11, b12, b14, b15, bk, bco, bcost⟩ := s1b_exec ω c K hB.1 hB.2.1
      have hk := keep s1b 1 c hB hF (fun x hx => bk x (by omega) (by omega) (by omega) (by omega))
        (fun x h1 h4 => bk x (by omega) (by omega) (by omega) (by omega))
        (bk 0 (by decide) (by decide) (by decide) (by decide)) bco
      refine ⟨⟨hk.1, hk.2, b11, b12, b14, b15, fun i hi => ?_⟩, by simp only; omega⟩
      show (execs s1b ω c).mem _ = _
      rw [hk.1.2.2.2 _ (Or.inl ⟨by omega, by omega⟩) (fun j => by have := hFK j; omega)]
      exact p13 _ (by omega) (by omega)
    · refine (stage_copy ω inp K 1 1 3 V c₀ (by omega) (by omega) (Or.inl ⟨le_rfl, le_rfl⟩) hVw).conseq
        (fun c _ h => h.1) ?_
      rintro c c' _ _ ⟨_, hc⟩ ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩
  -- stage c
  have stC : ∀ X : ℕ, Spec ω ((S1 s1c).seq pcopy)
      (fun c => Base K c₀ c ∧ Fk K inp c₀ 4 c ∧ c.cost ≤ c₀.cost + X)
      (fun _ c' => Base K c₀ c' ∧ Fk K inp c₀ 32 c' ∧
        c'.cost ≤ c₀.cost + X + (200 + 20 * D) + (28 * (200 + 12 * D + 2 * V) + 20)) := by
    intro X
    refine spec_seq' (Q := fun c => (Base K c₀ c ∧ Fk K inp c₀ 4 c ∧ c.mem 11 = (32 * L : ℕ) ∧
        c.mem 12 = frameAddr K 1 4 ∧ c.mem 14 = (28 : ℕ) ∧ c.mem 15 = 1 ∧
        ∀ i < 28, c.mem (32 * L + i) = initMem inp (4 + i)) ∧
        c.cost ≤ c₀.cost + X + (200 + 20 * D)) ?_ ?_
    · refine spec_straight' s1c (by simp [s1c, Instr.NonJump]) ?_
      rintro c ⟨hB, hF, hc⟩
      obtain ⟨b11, b12, b14, b15, bk, bco, bcost⟩ := s1c_exec ω c L K hK hB.1 hB.2.1
      have hk := keep s1c 4 c hB hF (fun x hx => bk x (by omega) (by omega) (by omega) (by omega) (by omega))
        (fun x h1 h4 => bk x (by omega) (by omega) (by omega) (by omega) (by omega))
        (bk 0 (by decide) (by decide) (by decide) (by decide) (by decide)) bco
      refine ⟨⟨hk.1, hk.2, b11, b12, b14, b15, fun i hi => ?_⟩, by rw [← hD] at bcost; simp only; omega⟩
      show (execs s1c ω c).mem _ = _
      rw [hk.1.2.2.2 _ (Or.inr (by omega)) (fun j => by have := hFK j; omega)]
      exact psave i hi
    · refine (stage_copy ω inp K 4 (32 * L) 28 V c₀ (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩) hV).conseq (fun c _ h => h.1) ?_
      rintro c c' _ _ ⟨_, hc⟩ ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [← hD] at h3; omega⟩
  -- stage d
  have stD : ∀ X : ℕ, Spec ω ((S1 s1d).seq pcopy)
      (fun c => Base K c₀ c ∧ Fk K inp c₀ 32 c ∧ c.cost ≤ c₀.cost + X)
      (fun _ c' => Base K c₀ c' ∧ Fk K inp c₀ (32 + L) c' ∧
        c'.cost ≤ c₀.cost + X + (200 + 20 * D) + (L * (200 + 12 * D + 2 * V) + 20)) := by
    intro X
    refine spec_seq' (Q := fun c => (Base K c₀ c ∧ Fk K inp c₀ 32 c ∧ c.mem 11 = (32 : ℕ) ∧
        c.mem 12 = frameAddr K 1 32 ∧ c.mem 14 = L ∧ c.mem 15 = 1 ∧
        ∀ i < L, c.mem (32 + i) = initMem inp (32 + i)) ∧
        c.cost ≤ c₀.cost + X + (200 + 20 * D)) ?_ ?_
    · refine spec_straight' s1d (by simp [s1d, Instr.NonJump]) ?_
      rintro c ⟨hB, hF, hc⟩
      obtain ⟨b11, b12, b14, b15, bk, bco, bcost⟩ := s1d_exec ω c L K hK hB.1 hB.2.1
      have hk := keep s1d 32 c hB hF (fun x hx => bk x (by omega) (by omega) (by omega) (by omega) (by omega))
        (fun x h1 h4 => bk x (by omega) (by omega) (by omega) (by omega) (by omega))
        (bk 0 (by decide) (by decide) (by decide) (by decide) (by decide)) bco
      refine ⟨⟨hk.1, hk.2, b11, b12, b14, b15, fun i hi => ?_⟩, by rw [← hD] at bcost; simp only; omega⟩
      show (execs s1d ω c).mem _ = _
      rw [hk.1.2.2.2 _ (Or.inr (by omega)) (fun j => by have := hFK j; omega)]
      exact pfar _ (by omega) (Or.inl (by omega))
    · refine (stage_copy ω inp K 32 32 L V c₀ (by omega) (by omega)
        (Or.inr ⟨le_rfl, by omega⟩) hV).conseq (fun c _ h => h.1) ?_
      rintro c c' _ _ ⟨_, hc⟩ ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [← hD] at h3; omega⟩
  have stC' := (stC ((100 + 20 * D) + (100 + 10 * D) + (3 * (200 + 12 * D + 2 * V) + 20))).conseq
    (pre' := fun c => Base K c₀ c ∧ Fk K inp c₀ 4 c ∧ c.cost ≤ c₀.cost + (100 + 20 * D) +
      (100 + 10 * D) + (3 * (200 + 12 * D + 2 * V) + 20))
    (fun c _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩) (fun _ _ _ _ _ h => h)
  have stD' := (stD ((100 + 20 * D) + (100 + 10 * D) + (3 * (200 + 12 * D + 2 * V) + 20) +
    (200 + 20 * D) + (28 * (200 + 12 * D + 2 * V) + 20))).conseq
    (pre' := fun c => Base K c₀ c ∧ Fk K inp c₀ 32 c ∧ c.cost ≤ c₀.cost +
      ((100 + 20 * D) + (100 + 10 * D) + (3 * (200 + 12 * D + 2 * V) + 20)) +
      (200 + 20 * D) + (28 * (200 + 12 * D + 2 * V) + 20))
    (fun c _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩) (fun _ _ _ _ _ h => h)
  refine (spec_seq' stA (spec_seq' stB (spec_seq' stC' stD'))).conseq (fun _ _ h => h) ?_
  rintro c c' _ _ _ ⟨h1, h2, h3⟩
  refine ⟨h1, h2, le_trans h3 ?_⟩
  unfold inCost
  have : (L + 40) * (500 + 40 * D + 2 * V) = 500 * L + 40 * (L * D) + 2 * (L * V) + 20000 +
    1600 * D + 80 * V := by ring
  have : L * (200 + 12 * D + 2 * V) = 200 * L + 12 * (L * D) + 2 * (L * V) := by ring
  omega

end PIPE
end SubsetSumPartialMatch.SubsetSum


/-! PIPE part C: the front part (prologue, input copy, call of `E`). -/

namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def simR : SimRegs := ⟨0, 5, 6⟩

theorem simR_OK {K : ℕ} (hK : 32 ≤ K) : simR.OK K := by
  unfold SimRegs.OK simR; simp only; omega

theorem simR_W_le (K j : ℕ) (hj : j ≤ 3) : simR.W K j ≤ wordLen (K : ℤ) + 25 := by
  unfold SimRegs.W simR; simp only
  have : wordLen (j : ℤ) ≤ 3 := le_trans (wl_nat_le hj) (by decide)
  have : adrLen (6 + 5) ≤ 6 := adrLen_le_6 (by norm_num)
  have : adrLen 0 ≤ 6 := adrLen_le_6 (by norm_num)
  have : adrLen 5 ≤ 6 := adrLen_le_6 (by norm_num)
  omega

theorem initMem_zero (inp : List ℤ) (x : ℕ) (hx : inp.length < x) : initMem inp x = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  show inp.getD y 0 = 0
  rw [List.getD_eq_default _ _ (by omega)]

theorem frameAddr_ne_frame {K j j' i i' : ℕ} (hj : j < K) (hj' : j' < K) (h : j ≠ j') :
    frameAddr K j i ≠ frameAddr K j' i' := fun e => h ((frameAddr_eq_iff hj hj').1 e).1

def setJ (j : ℕ) : List Instr := [.const 5 (j : ℤ)]

def FRONT (E : Program) : Block :=
  (S1 pro0).seq (inCopy.seq ((S1 (setJ 1)).seq (simBlock simR E)))

theorem FRONT_noRand (E : Program) : (FRONT E).NoRand :=
  (Block.noRand_straight (by simp [pro0, normPre, saveIs, saveStep])).seq (inCopy_noRand.seq
    ((Block.noRand_straight (by simp [setJ])).seq (simBlock_noRand _ _)))

/-- The state after `FRONT`: `E`'s final memory sits in frame 1, frames `≥ 2` are blank. -/
def FrontPost (inp oE : List ℤ) (NE : ℕ) (c' : Config) : Prop :=
  c'.mem 0 = ((32 * inp.length + 32 : ℕ) : ℤ) ∧ c'.mem 4 = 1 ∧ c'.mem 1 = initMem inp 1 ∧
    (∃ qm : ℕ → ℤ, (∀ i, c'.mem (frameAddr (32 * inp.length + 32) 1 i) = qm i) ∧
      outputOf ⟨0, qm, 0, 0⟩ = oE ∧ ∀ a, wordLen (qm a) ≤ wordLen (initMem inp a) + NE) ∧
    ∀ j, 2 ≤ j → j < 32 * inp.length + 32 → ∀ i,
      c'.mem (frameAddr (32 * inp.length + 32) j i) = 0

def frontCost (L D V NE : ℕ) : ℕ := 400 * D + 28 * V + 1300 + inCost L D V + 200 * (D + 25) * NE

theorem spec_front (ω : ℕ → Bool) (E : Program) (hE : Deterministic E) (inp oE : List ℤ)
    (hL : 2 ≤ inp.length) (V NE : ℕ) (hV : ∀ i, wordLen (initMem inp i) ≤ V)
    (ho : Outputs E blankTape inp oE) (hc : CostWithin E blankTape inp NE) :
    Spec ω (FRONT E) (fun c => c.mem = initMem inp)
      (fun c c' => FrontPost inp oE NE c' ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + frontCost inp.length (wordLen ((32 * inp.length + 32 : ℕ) : ℤ)) V NE) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = inp.length := ⟨_, rfl⟩
  rw [← hLdef] at hL ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * L + 32 := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨D, hD⟩ : ∃ D, D = wordLen (K : ℤ) := ⟨_, rfl⟩
  rw [← hD]
  unfold FRONT FrontPost
  rw [← hLdef, ← hK]
  refine Spec.of_forall fun cI _ hcI => ?_
  have st0 := spec_straight' (ω := ω) pro0 pro0_nonJump (P := fun c => c = cI)
    (Q := fun c' => P0 inp c' ∧ c'.coins = cI.coins ∧ c'.cost ≤ cI.cost + (400 * D + 28 * V + 1200))
    (by
      intro c hc; rw [hc]
      obtain ⟨h1, h2, h3⟩ := pro0_exec ω inp (by omega) V hV cI hcI
      rw [← hLdef, ← hK, ← hD] at h3
      beta_reduce
      generalize execs pro0 ω cI = e at h1 h2 h3 ⊢
      have h3' : e.cost ≤ cI.cost + (400 * D + 28 * V + 1200) := le_trans h3 (le_of_eq (by ring))
      exact ⟨h1, h2, h3'⟩)
  have st1 : Spec ω inCopy (fun c => P0 inp c ∧ c.coins = cI.coins ∧
      c.cost ≤ cI.cost + (400 * D + 28 * V + 1200))
      (fun _ c' => (∃ c₀, P0 inp c₀ ∧ Base K c₀ c' ∧ Fk K inp c₀ (32 + L) c') ∧
        c'.coins = cI.coins ∧ c'.cost ≤ cI.cost + (400 * D + 28 * V + 1200) + inCost L D V) := by
    refine Spec.of_forall fun c₀ _ ⟨hP, hco, hcost⟩ => ?_
    have := spec_inCopy ω inp (by omega) V hV c₀ hP
    rw [← hLdef, ← hK, ← hD] at this
    refine this.conseq (fun _ _ h => h) ?_
    rintro c c' _ _ rfl ⟨h1, h2, h3⟩
    exact ⟨⟨c, hP, h1, h2⟩, h1.2.2.1.trans hco, by omega⟩
  have st2 := spec_straight' (ω := ω) (setJ 1) (by simp [setJ, Instr.NonJump])
    (P := fun c => (∃ c₀, P0 inp c₀ ∧ Base K c₀ c ∧ Fk K inp c₀ (32 + L) c) ∧
        c.coins = cI.coins ∧ c.cost ≤ cI.cost + (400 * D + 28 * V + 1200) + inCost L D V)
    (Q := fun c => ((∃ c₀, P0 inp c₀ ∧ Base K c₀ c ∧ Fk K inp c₀ (32 + L) c) ∧ c.mem 5 = 1) ∧
        c.coins = cI.coins ∧ c.cost ≤ cI.cost + (400 * D + 28 * V + 1200) + inCost L D V + 20)
    (by
      rintro c ⟨⟨c₀, hP, ⟨b0, b4, bco, bfr⟩, ⟨f1, f2⟩⟩, hco, hcost⟩
      have hm : ∀ x, x ≠ 5 → (execs (setJ 1) ω c).mem x = c.mem x := fun x hx => by
        simp [setJ, execs, exec, Config.write, Function.update_of_ne hx]
      have hF : ∀ i, K ≤ frameAddr K 1 i := fun i => le_frameAddr K 1 i
      refine ⟨⟨⟨c₀, hP, ⟨?_, ?_, ?_, fun x hx hxf => ?_⟩, ⟨fun i hi => ?_, fun i hi => ?_⟩⟩, ?_⟩, ?_, ?_⟩
      · show (execs (setJ 1) ω c).mem 0 = _; rw [hm 0 (by decide), b0]
      · show (execs (setJ 1) ω c).mem 4 = _; rw [hm 4 (by decide), b4]
      · show (execs (setJ 1) ω c).coins = _; simp [setJ, execs, exec, Config.write, bco]
      · show (execs (setJ 1) ω c).mem x = _; rw [hm x (by omega)]; exact bfr x hx hxf
      · show (execs (setJ 1) ω c).mem _ = _; rw [hm _ (by have := hF i; omega)]; exact f1 i hi
      · show (execs (setJ 1) ω c).mem _ = _; rw [hm _ (by have := hF i; omega)]; exact f2 i hi
      · show (execs (setJ 1) ω c).mem 5 = _; simp [setJ, execs, exec, Config.write]
      · show (execs (setJ 1) ω c).coins = _; simp [setJ, execs, exec, Config.write, hco]
      · show (execs (setJ 1) ω c).cost ≤ _
        simp only [setJ, execs, exec, Config.write]
        have : adrLen 5 ≤ 6 := adrLen_le_6 (by norm_num)
        simp only [Nat.cast_one, wordLen_one]
        omega)
  have hRK := simR_OK (K := K) (by omega)
  have st3 : Spec ω (simBlock simR E)
      (fun c => ((∃ c₀, P0 inp c₀ ∧ Base K c₀ c ∧ Fk K inp c₀ (32 + L) c) ∧ c.mem 5 = 1) ∧
        c.coins = cI.coins ∧ c.cost ≤ cI.cost + (400 * D + 28 * V + 1200) + inCost L D V + 20)
      (fun _ c' => (c'.mem 0 = (K : ℤ) ∧ c'.mem 4 = 1 ∧ c'.mem 1 = initMem inp 1 ∧
        (∃ qm : ℕ → ℤ, (∀ i, c'.mem (frameAddr K 1 i) = qm i) ∧
          outputOf ⟨0, qm, 0, 0⟩ = oE ∧ ∀ a, wordLen (qm a) ≤ wordLen (initMem inp a) + NE) ∧
        ∀ j, 2 ≤ j → j < K → ∀ i, c'.mem (frameAddr K j i) = 0) ∧ c'.coins = cI.coins ∧
        c'.cost ≤ cI.cost + frontCost L D V NE) := by
    refine Spec.of_forall fun c₁ _ ⟨⟨⟨c₀, hP, ⟨b0, b4, bco, bfr⟩, ⟨f1, f2⟩⟩, h5⟩, hco, hcost⟩ => ?_
    obtain ⟨p0, p4, p13, psave, pfar⟩ := hP
    rw [← hLdef, ← hK] at p0
    rw [← hLdef] at psave pfar
    have hF : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr K j i
    have hz : ∀ j i, j < K → (j ≠ 1 ∨ 32 + L ≤ i) → c₁.mem (frameAddr K j i) = 0 := by
      intro j i hj hji
      have hz0 : c₀.mem (frameAddr K j i) = 0 := by
        rw [pfar _ (by have := hF j i; omega) (Or.inr (by have := hF j i; omega))]
        exact initMem_zero inp _ (by have := hF j i; omega)
      by_cases hj1 : j = 1
      · subst hj1; rw [f2 i (by omega)]; exact hz0
      · rw [bfr _ (Or.inr (by have := hF j i; omega))
          (fun i' => frameAddr_ne_frame hj (by omega) hj1)]; exact hz0
    have hin : ∀ n, c₁.mem (frameAddr K 1 n) = initMem inp n := by
      intro n
      rcases Nat.lt_or_ge n (32 + L) with h | h
      · exact f1 n h
      · rw [hz 1 n (by omega) (Or.inr h), initMem_zero inp n (by omega)]
    have hc' := spec_callN (j := 1) hRK ω hE ho hc
    refine hc'.conseq ?_ ?_
    · rintro c _ rfl
      exact ⟨b0, by simpa [simR] using h5, hin⟩
    rintro c c' _ _ rfl ⟨hco', ⟨qm, ⟨hag1, hag2⟩, hout, hwl⟩, hcost'⟩
    have keep : ∀ a, (a < 6 ∨ 11 ≤ a) → (∀ n, a ≠ frameAddr K 1 n) → c'.mem a = c.mem a :=
      fun a h1 h2 => hag2 a (by unfold SimRegs.NotScr simR; simpa using h1) h2
    have nf : ∀ a, a < K → ∀ n, a ≠ frameAddr K 1 n := fun a ha n => by have := hF 1 n; omega
    refine ⟨⟨by rw [keep 0 (by omega) (nf 0 (by omega)), b0],
      by rw [keep 4 (by omega) (nf 4 (by omega)), b4],
      by rw [keep 1 (by omega) (nf 1 (by omega)), bfr 1 (Or.inl ⟨le_rfl, by omega⟩) (nf 1 (by omega)),
        p13 1 le_rfl (by omega)],
      ⟨qm, hag1, hout, hwl⟩, fun j hj2 hjK i => ?_⟩, hco'.trans hco, ?_⟩
    · rw [keep _ (Or.inr (by have := hF j i; omega)) (fun n => frameAddr_ne_frame hjK (by omega)
        (by omega)), hz j i hjK (Or.inl (by omega))]
    · have hW := simR_W_le K 1 (by norm_num)
      rw [← hD] at hW
      have : 200 * simR.W K 1 * NE ≤ 200 * (D + 25) * NE :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW)
      unfold frontCost
      omega
  refine (spec_seq' st0 (spec_seq' st1 (spec_seq' st2 st3))).conseq (fun c _ h => h) ?_
  rintro c c' _ _ rfl ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩


end PIPE
end SubsetSumPartialMatch.SubsetSum


/-! PIPE part D: copying `E`'s output into frame 2. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace PIPE
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem qm_initMem {qm : ℕ → ℤ} {out : List ℤ} (h : outputOf ⟨0, qm, 0, 0⟩ = out)
    (h0 : 0 ≤ qm 0) (i : ℕ) (hi : i ≤ out.length) : qm i = initMem out i := by
  obtain ⟨hl, hc⟩ := outputOf_cells h
  rcases i with _ | i
  · show qm 0 = (out.length : ℤ); omega
  · rw [hc i (by omega)]; show _ = out.getD i 0; rw [List.getD_eq_getElem _ _ (by omega)]

def cpA : List Instr := [.add 24 16 4]
def cpB : List Instr := [.const 25 0, .add 14 24 25, .add 11 0 4, .const 26 2, .add 12 0 26,
  .add 15 0 25]

def COPYE : Block := (S1 cpA).seq (Block.ite 24 ((S1 cpB).seq pcopy) Block.skip)

theorem COPYE_noRand : COPYE.NoRand :=
  (Block.noRand_straight (by simp [cpA])).seq (((Block.noRand_straight (by simp [cpB])).seq
    pcopy_noRand).ite Block.noRand_skip)

theorem cpB_exec (ω : ℕ → Bool) (c : Config) (K : ℕ) (h0 : c.mem 0 = K) (h4 : c.mem 4 = 1) :
    (execs cpB ω c).mem 14 = c.mem 24 ∧ (execs cpB ω c).mem 11 = frameAddr K 1 0 ∧
    (execs cpB ω c).mem 12 = frameAddr K 2 0 ∧ (execs cpB ω c).mem 15 = K ∧
    (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 14 → x ≠ 15 → x ≠ 25 → x ≠ 26 → (execs cpB ω c).mem x = c.mem x) ∧
    (execs cpB ω c).coins = c.coins ∧
    (execs cpB ω c).cost ≤ c.cost + 200 + 10 * wordLen (K : ℤ) + wordLen (c.mem 24) := by
  simp only [cpB, execs_cons, execs_nil, exec, Config.write, Function.update_self,
    Function.update_apply, h0, h4, frameAddr]
  simp only [show (0 : ℕ) = 25 ↔ False by decide, show (24 : ℕ) = 25 ↔ False by decide,
    show (14 : ℕ) = 25 ↔ False by decide, show (11 : ℕ) = 25 ↔ False by decide,
    show (12 : ℕ) = 25 ↔ False by decide, show (15 : ℕ) = 25 ↔ False by decide,
    show (0 : ℕ) = 14 ↔ False by decide, show (4 : ℕ) = 14 ↔ False by decide,
    show (0 : ℕ) = 11 ↔ False by decide, show (4 : ℕ) = 11 ↔ False by decide,
    show (0 : ℕ) = 26 ↔ False by decide, show (26 : ℕ) = 11 ↔ False by decide,
    show (26 : ℕ) = 14 ↔ False by decide, show (26 : ℕ) = 25 ↔ False by decide,
    show (0 : ℕ) = 12 ↔ False by decide, show (25 : ℕ) = 12 ↔ False by decide,
    show (25 : ℕ) = 11 ↔ False by decide, show (25 : ℕ) = 14 ↔ False by decide,
    show (26 : ℕ) = 12 ↔ False by decide, show (14 : ℕ) = 11 ↔ False by decide,
    show (14 : ℕ) = 12 ↔ False by decide, show (11 : ℕ) = 12 ↔ False by decide,
    show (0 : ℕ) = 15 ↔ False by decide, show (25 : ℕ) = 15 ↔ False by decide,
    show (14 : ℕ) = 15 ↔ False by decide, show (11 : ℕ) = 15 ↔ False by decide,
    show (12 : ℕ) = 15 ↔ False by decide, show (26 : ℕ) = 15 ↔ False by decide,
    show (11 : ℕ) = 14 ↔ False by decide, show (12 : ℕ) = 14 ↔ False by decide,
    show (24 : ℕ) = 14 ↔ False by decide, show (24 : ℕ) = 11 ↔ False by decide,
    show (24 : ℕ) = 12 ↔ False by decide, show (24 : ℕ) = 15 ↔ False by decide,
    show (24 : ℕ) = 26 ↔ False by decide, show (0 : ℕ) = 24 ↔ False by decide,
    show (12 : ℕ) = 11 ↔ False by decide, show (15 : ℕ) = 11 ↔ False by decide, show (4 : ℕ) = 25 ↔ False by decide,
    show (15 : ℕ) = 12 ↔ False by decide, show (15 : ℕ) = 14 ↔ False by decide,
    show (12 : ℕ) = 26 ↔ False by decide, show (14 : ℕ) = 26 ↔ False by decide,
    show (11 : ℕ) = 26 ↔ False by decide, show (25 : ℕ) = 26 ↔ False by decide,
    if_false, if_true, h0, h4]
  refine ⟨(by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), (by first | trivial | rfl | (push_cast; ring) | simp | omega), fun x a b d e f g => by simp [a, b, d, e, f, g],
    trivial, ?_⟩
  have w1 := wordLen_add_le (K : ℤ) 1
  have w2 := wordLen_add_le (K : ℤ) 2
  have := a6 (d := 11) (by norm_num); have := a6 (d := 12) (by norm_num)
  have := a6 (d := 0) (by norm_num); have := a6 (d := 4) (by norm_num)
  have := a6 (d := 14) (by norm_num); have := a6 (d := 15) (by norm_num)
  have := a6 (d := 24) (by norm_num); have := a6 (d := 25) (by norm_num)
  have := a6 (d := 26) (by norm_num)
  have : wordLen (2 : ℤ) = 3 := by decide
  simp only [wordLen_one, wordLen_zero, add_zero] at *
  omega

def CopyKept (K : ℕ) (c₀ c : Config) : Prop :=
  ∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 24 → x ≠ 25 → x ≠ 26 →
    (∀ i, x ≠ frameAddr K 2 i) → c.mem x = c₀.mem x

def copyCost (m Λ WoE W0 : ℕ) : ℕ := 400 + 4 * W0 + (m + 1) * (150 + 9 * Λ) + 12 * Λ + 2 * WoE + 2 * m

theorem wl_frame_le (K j i : ℕ) (hj : j ≤ K) :
    wordLen ((frameAddr K j i : ℕ) : ℤ) ≤ wordLen ((i + 2 : ℕ) : ℤ) + wordLen (K : ℤ) := by
  have h1 : frameAddr K j i ≤ (i + 2) * K := by unfold frameAddr; nlinarith
  have h2 := wordLen_mul_le_add ((i + 2 : ℕ) : ℤ) (K : ℤ)
  have h3 : wordLen ((frameAddr K j i : ℕ) : ℤ) ≤ wordLen (((i + 2 : ℕ) : ℤ) * (K : ℤ)) :=
    wordLen_mono (by rw [← Nat.cast_mul]; simp only [Int.natAbs_natCast]; exact h1)
  omega

theorem spec_COPYE (ω : ℕ → Bool) (K : ℕ) (hK : 32 ≤ K) (qm : ℕ → ℤ) (oE : List ℤ)
    (hout : outputOf ⟨0, qm, 0, 0⟩ = oE) (Λ W0 : ℕ)
    (hΛ : wordLen (K : ℤ) + wordLen ((oE.length + 3 : ℕ) : ℤ) ≤ Λ) (hW0 : wordLen (qm 0) ≤ W0)
    (c₀ : Config) (h0 : c₀.mem 0 = K) (h4 : c₀.mem 4 = 1) (h16 : c₀.mem 16 = qm 0)
    (hf1 : ∀ i, c₀.mem (frameAddr K 1 i) = qm i) (hf2 : ∀ i, c₀.mem (frameAddr K 2 i) = 0) :
    Spec ω COPYE (fun c => c = c₀)
      (fun _ c' => (∀ i, c'.mem (frameAddr K 2 i) = initMem oE i) ∧ CopyKept K c₀ c' ∧
        c'.coins = c₀.coins ∧ c'.cost ≤ c₀.cost + copyCost oE.length Λ (wordsLen oE) W0) := by
  set m := oE.length with hm
  obtain ⟨hl, hcell⟩ := outputOf_cells hout
  have hF : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr K j i
  -- the first instruction
  set c₁ := { execs cpA ω c₀ with pc := 0 } with hc₁
  have m₁ : c₁.mem = Function.update c₀.mem 24 (qm 0 + 1) := by
    simp [c₁, cpA, execs, exec, Config.write, h16, h4]
  have k₁ : c₁.cost ≤ c₀.cost + W0 + 30 := by
    simp only [c₁, cpA, execs, exec, Config.write, h16, h4]
    have := a6 (d := 24) (by norm_num); have := a6 (d := 16) (by norm_num)
    have := a6 (d := 4) (by norm_num)
    simp only [wordLen_one]; omega
  have o₁ : c₁.coins = c₀.coins := by simp [c₁, cpA, execs, exec, Config.write]
  have st1 : Spec ω (S1 cpA) (fun c => c = c₀) (fun _ c' => c' = c₁) :=
    spec_straight' cpA (by simp [cpA, Instr.NonJump]) (fun c hc => by rw [hc])
  have kept₁ : ∀ x, x ≠ 24 → c₁.mem x = c₀.mem x := fun x hx => by
    rw [m₁, Function.update_of_ne hx]
  have w24 : wordLen (c₁.mem 24) ≤ W0 + 2 := by
    rw [m₁, Function.update_self]
    have := wordLen_add_le (qm 0) 1; simp only [wordLen_one] at this; omega
  -- the copy branch
  have hB1 : Spec ω ((S1 cpB).seq pcopy) (fun c => c = c₁.tick (testCost 24 c₁) ∧ 0 < c₁.mem 24)
      (fun _ c' => (∀ i, c'.mem (frameAddr K 2 i) = initMem oE i) ∧ CopyKept K c₀ c' ∧
        c'.coins = c₀.coins ∧ c'.cost ≤ c₀.cost + copyCost m Λ (wordsLen oE) W0) := by
    refine Spec.of_forall fun c₂ _ ⟨hc₂, hpos⟩ => ?_
    have hq0 : qm 0 = m := by
      rw [m₁, Function.update_self] at hpos; omega
    obtain ⟨b14, b11, b12, b15, bk, bco, bcost⟩ := cpB_exec ω c₂ K
      (by rw [hc₂]; simp [kept₁ 0 (by decide), h0]) (by rw [hc₂]; simp [kept₁ 4 (by decide), h4])
    have hP := spec_pcopy ω K (frameAddr K 1 0) K (frameAddr K 2 0) (m + 1) (by omega)
      (by have := hF 2 0; omega) (fun i _ => by have := hF 1 0; omega)
      (fun i _ i' _ => by
        rw [frameAddr_add_mul, frameAddr_add_mul]; exact frameAddr_ne_frame (by omega) (by omega) (by decide))
    refine (spec_seq' (spec_straight' cpB (by simp [cpB, Instr.NonJump])
      (P := fun c => c = c₂) (Q := fun c => c = { execs cpB ω c₂ with pc := 0 })
      (fun c hc => by rw [hc])) ?_)
    refine hP.conseq ?_ ?_
    · rintro c _ rfl
      refine ⟨by rw [bk 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hc₂]; simp [kept₁ 0 (by decide), h0],
        by rw [bk 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hc₂]; simp [kept₁ 4 (by decide), h4],
        b11, b12, ?_, b15⟩
      show (execs cpB ω c₂).mem 14 = _
      rw [b14, hc₂]; simp [m₁, hq0]
    rintro c c' _ _ hc ⟨hcp, hkp, hco, hcost⟩
    have hcm : c.mem = (execs cpB ω c₂).mem := by rw [hc]
    have hcc : c.cost = (execs cpB ω c₂).cost := by rw [hc]
    have hcco : c.coins = (execs cpB ω c₂).coins := by rw [hc]
    have hsrc : ∀ k, frameAddr K 1 0 + k * K = frameAddr K 1 k := fun k => by
      rw [frameAddr_add_mul]; simp
    have hdst : ∀ k, frameAddr K 2 0 + k * K = frameAddr K 2 k := fun k => by
      rw [frameAddr_add_mul]; simp
    have hc2mem : ∀ x, x ≠ 24 → c₂.mem x = c₀.mem x := fun x hx => by rw [hc₂]; exact kept₁ x hx
    refine ⟨fun i => ?_, fun x a1 a2 a3 a4 a5 a6' a7 a8 a9 => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge i (m + 1) with hi | hi
      · have := hcp i hi
        rw [hdst, hsrc] at this
        show c'.mem _ = _
        rw [this, hcm, bk _ (by have := hF 1 i; omega) (by have := hF 1 i; omega) (by have := hF 1 i; omega)
          (by have := hF 1 i; omega) (by have := hF 1 i; omega) (by have := hF 1 i; omega),
          hc2mem _ (by have := hF 1 i; omega), hf1]
        exact qm_initMem hout (by omega) i (by omega)
      · rw [hkp _ (by have := hF 2 i; omega) (by have := hF 2 i; omega) (by have := hF 2 i; omega)
          (by have := hF 2 i; omega) (fun k hk => by
            rw [hdst]; intro e; have := frameAddr_inj (by omega) e; omega), hcm,
          bk _ (by have := hF 2 i; omega) (by have := hF 2 i; omega) (by have := hF 2 i; omega)
          (by have := hF 2 i; omega) (by have := hF 2 i; omega) (by have := hF 2 i; omega),
          hc2mem _ (by have := hF 2 i; omega), hf2, initMem_zero oE i (by omega)]
    · rw [hkp x a1 a2 a3 a4 (fun k _ => by rw [hdst]; exact a9 k), hcm, bk x a1 a2 a4 a5 a7 a8,
        hc2mem x a6']
    · rw [hco, hcco, bco, hc₂]; simp [o₁]
    · have hsum : ∑ k ∈ Finset.range (m + 1), 2 * wordLen (c.mem (frameAddr K 1 0 + k * K)) ≤
          2 * Λ + 2 * (wordsLen oE + m) := by
        have e1 : ∀ k, c.mem (frameAddr K 1 0 + k * K) = qm k := fun k => by
          rw [hsrc, hcm, bk _ (by have := hF 1 k; omega) (by have := hF 1 k; omega)
            (by have := hF 1 k; omega) (by have := hF 1 k; omega) (by have := hF 1 k; omega)
            (by have := hF 1 k; omega), hc2mem _ (by have := hF 1 k; omega), hf1]
        simp only [e1]
        rw [Finset.sum_range_succ']
        have hs := sum_range_wordLen_getD_le oE m
        have : ∑ k ∈ Finset.range m, 2 * wordLen (qm (k + 1)) =
            2 * ∑ k ∈ Finset.range m, wordLen (oE.getD k 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hcell k (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk)]
        have w0 : wordLen (qm 0) ≤ Λ := by
          rw [hq0]; have := wl_nat_le (show m ≤ m + 3 by omega); omega
        omega
      have hpc : pcopyC K (frameAddr K 1 0) K (frameAddr K 2 0) (m + 1) + loopCost 14 4 (m + 1) ≤
          150 + 9 * Λ := by
        unfold pcopyC loopCost
        rw [hsrc, hdst]
        have := wl_frame_le K 1 (m + 1) (by omega)
        have := wl_frame_le K 2 (m + 1) (by omega)
        have := wl_nat_le (show m + 1 ≤ m + 3 by omega)
        have := wl_nat_le (show m + 1 + 2 ≤ m + 3 by omega)
        have := a6 (d := 14) (by norm_num); have := a6 (d := 4) (by norm_num)
        omega
      have := Nat.mul_le_mul_left (m + 1) hpc
      have hc2 : c₂.cost ≤ c₀.cost + 2 * W0 + 50 := by
        rw [hc₂]; simp only [Config.tick_cost, testCost]
        have := a6 (d := 24) (by norm_num); omega
      have hb : c.cost ≤ c₂.cost + 200 + 10 * wordLen (K : ℤ) + wordLen (c₂.mem 24) := by
        rw [hcc]; exact bcost
      have e24 : c₂.mem 24 = c₁.mem 24 := by rw [hc₂]; rfl
      have : wordLen (c₂.mem 24) ≤ W0 + 2 := by rw [e24]; exact w24
      have a14 := a6 (d := 14) (by norm_num)
      unfold copyCost
      omega
  have hI := spec_ite (ω := ω) (r := 24) hB1 (spec_skip ω) (pre := fun c => c = c₁)
    (fun c _ hc hp => ⟨by rw [hc], by rw [← hc]; exact hp⟩) (fun _ _ _ _ => trivial)
  refine spec_seq' st1 (hI.conseq (fun _ _ h => h) ?_)
  rintro c c' _ _ rfl (⟨_, h⟩ | ⟨hle, c₂, _, rfl, rfl⟩)
  · exact h
  have hq0 : qm 0 < 0 := by rw [m₁, Function.update_self] at hle; omega
  have hm0 : m = 0 := by omega
  refine ⟨fun i => ?_, fun x a1 a2 a3 a4 a5 a6' a7 a8 a9 => ?_, by simp [o₁], ?_⟩
  · simp only [Config.tick_mem]
    rw [kept₁ _ (by have := hF 2 i; omega), hf2]
    rcases i with _ | i
    · show (0 : ℤ) = (oE.length : ℤ); omega
    · exact (initMem_zero oE _ (by omega)).symm
  · simp only [Config.tick_mem]; exact kept₁ x a6'
  · simp only [Config.tick_cost, testCost]
    have := a6 (d := 24) (by norm_num)
    unfold copyCost
    have : 0 ≤ (m + 1) * (150 + 9 * Λ) := Nat.zero_le _
    omega

end PIPE
end SubsetSumPartialMatch.SubsetSum


