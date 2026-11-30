-- Prove2me | Definitions.hex_93.hex_1d.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Core
-- name    : SubsetSumPartialMatch_SubsetSum_RAMLib_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:21:03.780898+00:00
-- url     : https://prove2.me/theorems/931d5d0d-b86d-4027-8ff0-13c0c4b0d938
-- title:
--   RAM library I: run algebra and Hoare triples for code blocks
-- statement:
--   Run algebra and relocatable code blocks with Hoare triples for the logarithmic-cost RAM.
--
--   Let $P$ be a program, $\omega$ a random tape, and write $c \to_P c'$ when the configuration $c'$ is reached from $c$ by finitely many machine steps (`Reaches`). This file proves the basic facts about runs: halted configurations are fixed points of a step, the charged cost never decreases, runs compose, and the predicates `Outputs` and `CostWithin` can be read off from any reached halted configuration.
--
--   A **block** is a code fragment that can be placed at any base address $b$: it has a fixed length $\ell$ and a code list $\mathrm{code}(b)$ of length $\ell$ whose jump targets are computed from $b$. For a precondition $\mathrm{pre}$ and a relation $\mathrm{post}$ on configurations, the triple
--   $$\{\mathrm{pre}\}\ B\ \{\mathrm{post}\}$$
--   (`Spec ω B pre post`) means: for every program $P$ containing $B$ at base $b$ and every configuration $c$ satisfying $\mathrm{pre}$, the run started at $c$ with program counter $b$ reaches a configuration $c'$ with program counter $b+\ell$ such that $\mathrm{post}(c,c')$. Because the postcondition relates the initial and final configurations, it records memory contents, coins used and charged cost.
--
--   The file provides the triple of a single non-jump instruction, of straight-line code (evaluated by `execs`), of sequential composition, of the conditional `if mem[r] > 0 then B₁ else B₂`, and of the loop `while mem[r] > 0 do B`, proved with an invariant and a natural-number measure that strictly decreases in each iteration. A closed block becomes a program (`Block.toProgram`); from a triple whose precondition holds at the initial configuration one obtains `Outputs` and `CostWithin` for that program, and blocks without coin-toss instructions yield deterministic programs.
--
--   These tools let later results describe concrete algorithms as structured programs and prove their output and their logarithmic cost by composing triples instead of reasoning about raw program counters.
--
--   **Formalization Note** Configurations in triples are normalized to program counter $0$; the actual counter is supplied by the base address. The tick operation `c.tick k` adds $k$ to the charged cost.
-- source:
--   Library for the logarithmic-cost random access machine defined in the platform definition SubsetSumPartialMatch_SubsetSum_RAM (mission 'Subset Sum via Partial Match'). Cost model: S. A. Cook and R. A. Reckhow, Time bounded random access machines, J. Comput. System Sci. 7 (1973) 354-375, Section 2 (logarithmic cost criterion); Hoare-style program reasoning after C. A. R. Hoare, An axiomatic basis for computer programming, CACM 12 (1969) 576-580.

import Mathlib
import Definitions.hex_0d.hex_a7.Def_SubsetSumPartialMatch_SubsetSum_RAM

/-!
# RAM library, part 1: run algebra and structured code blocks

Reusable reasoning tools for the logarithmic-cost RAM of
`Definitions.Def_SubsetSumPartialMatch_SubsetSum_RAM`.

* Run algebra: `Reaches`, halted configurations are fixed points, cost is monotone, and
  `Outputs` / `CostWithin` from a reached halted configuration.
* Relocatable code blocks (`Block`) and Hoare triples with cost (`Spec`): configurations inside
  specifications are *normalized* (program counter `0`); a block placed at base address `b`
  runs from `pc = b` to `pc = b + len`.
* Combinators `Block.seq`, `Block.ite` (if a cell is positive), `Block.while`, with their rules,
  primitive instruction blocks, and the wrapper `Block.toProgram`.
-/

namespace SubsetSumPartialMatch.SubsetSum


/-! ## Run algebra -/

/-- `c'` is reached from `c` by some number of machine steps. -/
def Reaches (P : Program) (ω : ℕ → Bool) (c c' : Config) : Prop :=
  ∃ t, (step P ω)^[t] c = c'

theorem Reaches.refl (P : Program) (ω : ℕ → Bool) (c : Config) : Reaches P ω c c := ⟨0, rfl⟩

theorem Reaches.trans {P : Program} {ω : ℕ → Bool} {c₁ c₂ c₃ : Config}
    (h₁ : Reaches P ω c₁ c₂) (h₂ : Reaches P ω c₂ c₃) : Reaches P ω c₁ c₃ := by
  obtain ⟨t₁, rfl⟩ := h₁
  obtain ⟨t₂, rfl⟩ := h₂
  exact ⟨t₂ + t₁, by rw [Function.iterate_add_apply]⟩

theorem Reaches.single {P : Program} {ω : ℕ → Bool} {c c' : Config} (h : step P ω c = c') :
    Reaches P ω c c' := ⟨1, by simpa using h⟩

theorem Reaches.step_left {P : Program} {ω : ℕ → Bool} {c c' : Config}
    (h : Reaches P ω (step P ω c) c') : Reaches P ω c c' :=
  (Reaches.single rfl).trans h

/-- A halted configuration is a fixed point of `step`. -/
theorem step_of_halted {P : Program} {ω : ℕ → Bool} {c : Config} (h : Halted P c) :
    step P ω c = c := by
  unfold step
  rw [List.getElem?_eq_none h]

theorem iterate_of_halted {P : Program} {ω : ℕ → Bool} {c : Config} (h : Halted P c) (t : ℕ) :
    (step P ω)^[t] c = c :=
  Function.iterate_fixed (step_of_halted h) t

/-- One step on a program location holding the instruction `i` executes `i`. -/
theorem step_of_get {P : Program} {ω : ℕ → Bool} {c : Config} {i : Instr}
    (h : P[c.pc]? = some i) : step P ω c = exec i ω c := by
  unfold step; rw [h]

/-- Executing an instruction never decreases the charged cost. -/
theorem cost_le_exec (i : Instr) (ω : ℕ → Bool) (c : Config) : c.cost ≤ (exec i ω c).cost := by
  cases i <;> simp [exec, Config.write] <;> omega

theorem cost_le_step (P : Program) (ω : ℕ → Bool) (c : Config) :
    c.cost ≤ (step P ω c).cost := by
  unfold step
  cases P[c.pc]? with
  | none => exact le_rfl
  | some i => exact cost_le_exec i ω c

theorem cost_le_iterate (P : Program) (ω : ℕ → Bool) (c : Config) (t : ℕ) :
    c.cost ≤ ((step P ω)^[t] c).cost := by
  induction t generalizing c with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (cost_le_step P ω c).trans (ih _)

theorem Reaches.cost_le {P : Program} {ω : ℕ → Bool} {c c' : Config} (h : Reaches P ω c c') :
    c.cost ≤ c'.cost := by
  obtain ⟨t, rfl⟩ := h; exact cost_le_iterate P ω c t

theorem runFor_add (P : Program) (ω : ℕ → Bool) (input : List ℤ) (t s : ℕ) :
    runFor P ω input (t + s) = (step P ω)^[s] (runFor P ω input t) := by
  unfold runFor; rw [add_comm, Function.iterate_add_apply]

/-- Once halted, the run stays put. -/
theorem runFor_of_halted {P : Program} {ω : ℕ → Bool} {input : List ℤ} {t t' : ℕ}
    (h : Halted P (runFor P ω input t)) (ht : t ≤ t') :
    runFor P ω input t' = runFor P ω input t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [runFor_add, iterate_of_halted h]

theorem outputs_of_reaches {P : Program} {ω : ℕ → Bool} {input out : List ℤ} {c : Config}
    (hr : Reaches P ω (initConfig input) c) (hh : Halted P c) (ho : outputOf c = out) :
    Outputs P ω input out := by
  obtain ⟨t, rfl⟩ := hr; exact ⟨t, hh, ho⟩

theorem costWithin_of_reaches {P : Program} {ω : ℕ → Bool} {input : List ℤ} {c : Config}
    {T : ℝ} (hr : Reaches P ω (initConfig input) c) (hh : Halted P c) (hc : (c.cost : ℝ) ≤ T) :
    CostWithin P ω input T := by
  obtain ⟨t, rfl⟩ := hr; exact ⟨t, hh, hc⟩

theorem CostWithin.mono {P : Program} {ω : ℕ → Bool} {input : List ℤ} {T T' : ℝ}
    (h : CostWithin P ω input T) (hT : T ≤ T') : CostWithin P ω input T' := by
  obtain ⟨t, h1, h2⟩ := h; exact ⟨t, h1, h2.trans hT⟩

/-- `Outputs` and `CostWithin` are witnessed by one and the same halted configuration. -/
theorem outputs_costWithin {P : Program} {ω : ℕ → Bool} {input out : List ℤ} {T : ℝ}
    (ho : Outputs P ω input out) (hc : CostWithin P ω input T) :
    ∃ t, Halted P (runFor P ω input t) ∧ outputOf (runFor P ω input t) = out ∧
      ((runFor P ω input t).cost : ℝ) ≤ T := by
  obtain ⟨t₁, h₁, o₁⟩ := ho
  obtain ⟨t₂, h₂, c₂⟩ := hc
  refine ⟨max t₁ t₂, ?_, ?_, ?_⟩
  · rw [runFor_of_halted h₁ (le_max_left _ _)]; exact h₁
  · rw [runFor_of_halted h₁ (le_max_left _ _)]; exact o₁
  · rw [runFor_of_halted h₂ (le_max_right _ _)]; exact c₂

/-- The output of a run is unique. -/
theorem Outputs.unique {P : Program} {ω : ℕ → Bool} {input out out' : List ℤ}
    (h : Outputs P ω input out) (h' : Outputs P ω input out') : out = out' := by
  obtain ⟨t₁, h₁, o₁⟩ := h
  obtain ⟨t₂, h₂, o₂⟩ := h'
  rw [← o₁, ← o₂, ← runFor_of_halted h₁ (le_max_left t₁ t₂),
    ← runFor_of_halted h₂ (le_max_right t₁ t₂)]

/-! ## Normalized configurations -/

/-- Add `k` to the charged cost. -/
def Config.tick (c : Config) (k : ℕ) : Config := { c with cost := c.cost + k }

@[simp] theorem Config.tick_pc (c : Config) (k : ℕ) : (c.tick k).pc = c.pc := rfl
@[simp] theorem Config.tick_mem (c : Config) (k : ℕ) : (c.tick k).mem = c.mem := rfl
@[simp] theorem Config.tick_coins (c : Config) (k : ℕ) : (c.tick k).coins = c.coins := rfl
@[simp] theorem Config.tick_cost (c : Config) (k : ℕ) : (c.tick k).cost = c.cost + k := rfl

/-- The charge of testing cell `r` (by `jumpPos`). -/
def testCost (r : ℕ) (c : Config) : ℕ := 1 + adrLen r + wordLen (c.mem r)

/-- Instructions that are not jumps: they move to the next location. -/
def Instr.NonJump : Instr → Prop
  | .jump _ => False
  | .jumpPos _ _ => False
  | _ => True

theorem exec_setpc (i : Instr) (hi : i.NonJump) (ω : ℕ → Bool) (c : Config) (b : ℕ) :
    exec i ω { c with pc := b } = { exec i ω c with pc := b + 1 } := by
  cases i <;> simp_all [Instr.NonJump, exec, Config.write]

theorem exec_pc (i : Instr) (hi : i.NonJump) (ω : ℕ → Bool) (c : Config) :
    (exec i ω c).pc = c.pc + 1 := by
  cases i <;> simp_all [Instr.NonJump, exec, Config.write]

/-! ## Code blocks -/

/-- A relocatable code block: its code may depend on the base address where it is placed
(for jump targets), but not its length. -/
structure Block where
  len : ℕ
  code : ℕ → List Instr
  code_len : ∀ b, (code b).length = len

/-- The program `P` holds the block `B` at base address `b`. -/
def CodeAt (P : Program) (b : ℕ) (B : Block) : Prop :=
  ∀ i < B.len, P[b + i]? = (B.code b)[i]?

/-- Hoare triple with cost. All configurations in `pre`/`post` are normalized (`pc = 0`).
For every program holding `B` at `b`, from every normalized `c` satisfying `pre`, the run started
at `pc = b` reaches `pc = b + B.len` in a configuration `c'` (normalized) with `post c c'`. -/
def Spec (ω : ℕ → Bool) (B : Block) (pre : Config → Prop) (post : Config → Config → Prop) :
    Prop :=
  ∀ P b, CodeAt P b B → ∀ c : Config, c.pc = 0 → pre c →
    ∃ c' : Config, c'.pc = 0 ∧ Reaches P ω { c with pc := b } { c' with pc := b + B.len } ∧
      post c c'

theorem Spec.conseq {ω : ℕ → Bool} {B : Block} {pre pre' : Config → Prop}
    {post post' : Config → Config → Prop} (h : Spec ω B pre post)
    (hpre : ∀ c, c.pc = 0 → pre' c → pre c)
    (hpost : ∀ c c', c.pc = 0 → c'.pc = 0 → pre' c → post c c' → post' c c') :
    Spec ω B pre' post' := by
  intro P b hP c hc hpc
  obtain ⟨c', h1, h2, h3⟩ := h P b hP c hc (hpre c hc hpc)
  exact ⟨c', h1, h2, hpost c c' hc h1 hpc h3⟩

/-- Strengthen a triple by assuming a fact about the start configuration. -/
theorem Spec.of_forall {ω : ℕ → Bool} {B : Block} {pre : Config → Prop}
    {post : Config → Config → Prop}
    (h : ∀ c₀, c₀.pc = 0 → pre c₀ → Spec ω B (fun c => c = c₀) post) : Spec ω B pre post := by
  intro P b hP c hc hpc
  exact h c hc hpc P b hP c hc rfl

theorem Block.code_get (B : Block) (b i : ℕ) (hi : i < B.len) :
    ∃ x, (B.code b)[i]? = some x := by
  rw [List.getElem?_eq_getElem (by rw [B.code_len]; exact hi)]; exact ⟨_, rfl⟩

/-! ### Single instructions -/

/-- A block consisting of one non-jump instruction. -/
def Block.instr (i : Instr) : Block := ⟨1, fun _ => [i], fun _ => rfl⟩

/-- A single non-jump instruction executes on the normalized configuration. -/
theorem spec_instr (ω : ℕ → Bool) (i : Instr) (hi : i.NonJump) :
    Spec ω (Block.instr i) (fun _ => True) (fun c c' => c' = { exec i ω c with pc := 0 }) := by
  intro P b hP c hc _
  refine ⟨{ exec i ω c with pc := 0 }, rfl, ?_, rfl⟩
  have hget : P[b]? = some i := by simpa [Block.instr] using hP 0 (by simp [Block.instr])
  apply Reaches.single
  rw [step_of_get (c := { c with pc := b }) hget, exec_setpc i hi]
  rfl

/-! ### Sequencing -/

/-- Run `B₁` then `B₂`. -/
def Block.seq (B₁ B₂ : Block) : Block where
  len := B₁.len + B₂.len
  code b := B₁.code b ++ B₂.code (b + B₁.len)
  code_len b := by simp [B₁.code_len, B₂.code_len]

theorem CodeAt.seq_left {P : Program} {b : ℕ} {B₁ B₂ : Block} (h : CodeAt P b (B₁.seq B₂)) :
    CodeAt P b B₁ := by
  intro i hi
  rw [h i (by simp [Block.seq]; omega)]
  simp only [Block.seq]
  rw [List.getElem?_append_left (by rw [B₁.code_len]; exact hi)]

theorem CodeAt.seq_right {P : Program} {b : ℕ} {B₁ B₂ : Block} (h : CodeAt P b (B₁.seq B₂)) :
    CodeAt P (b + B₁.len) B₂ := by
  intro i hi
  rw [add_assoc, h (B₁.len + i) (by simp [Block.seq]; omega)]
  simp only [Block.seq]
  rw [List.getElem?_append_right (by rw [B₁.code_len]; omega), B₁.code_len]
  simp

theorem spec_seq {ω : ℕ → Bool} {B₁ B₂ : Block} {pre₁ pre₂ : Config → Prop}
    {post₁ post₂ : Config → Config → Prop} (h₁ : Spec ω B₁ pre₁ post₁) (h₂ : Spec ω B₂ pre₂ post₂)
    (hmid : ∀ c c', c.pc = 0 → c'.pc = 0 → pre₁ c → post₁ c c' → pre₂ c') :
    Spec ω (B₁.seq B₂) pre₁ (fun c c'' => ∃ c', c'.pc = 0 ∧ post₁ c c' ∧ post₂ c' c'') := by
  intro P b hP c hc hpre
  obtain ⟨c₁, hc₁, hr₁, hp₁⟩ := h₁ P b hP.seq_left c hc hpre
  obtain ⟨c₂, hc₂, hr₂, hp₂⟩ :=
    h₂ P (b + B₁.len) hP.seq_right c₁ hc₁ (hmid c c₁ hc hc₁ hpre hp₁)
  refine ⟨c₂, hc₂, hr₁.trans ?_, c₁, hc₁, hp₁, hp₂⟩
  simpa [Block.seq, add_assoc] using hr₂

/-- The empty block. -/
def Block.skip : Block := ⟨0, fun _ => [], fun _ => rfl⟩

theorem spec_skip (ω : ℕ → Bool) : Spec ω Block.skip (fun _ => True) (fun c c' => c' = c) := by
  intro P b _ c hc _
  refine ⟨c, hc, ?_, rfl⟩
  simpa [Block.skip] using Reaches.refl P ω { c with pc := b }

/-! ### Locating sub-blocks -/

theorem CodeAt.of_append {P : Program} {b : ℕ} {B : Block} (h : CodeAt P b B) (X : Block)
    (pre suf : List Instr) (b' : ℕ) (hcode : B.code b = pre ++ X.code b' ++ suf)
    (hb' : b' = b + pre.length) : CodeAt P b' X := by
  subst hb'
  intro i hi
  have hlen : pre.length + i < B.len := by
    rw [← B.code_len b, hcode]; simp [X.code_len]; omega
  have := h (pre.length + i) hlen
  rw [add_assoc, this, hcode, List.append_assoc,
    List.getElem?_append_right (by omega), List.getElem?_append_left (by rw [X.code_len]; omega)]
  simp

theorem CodeAt.instr_of_append {P : Program} {b : ℕ} {B : Block} (h : CodeAt P b B)
    (i : Instr) (pre suf : List Instr) (hcode : B.code b = pre ++ [i] ++ suf) :
    P[b + pre.length]? = some i := by
  have hlen : pre.length < B.len := by
    rw [← B.code_len b, hcode]; simp
  rw [h _ hlen, hcode, List.append_assoc, List.getElem?_append_right (by omega)]
  simp

/-! ### Conditional -/

/-- `if mem[r] > 0 then B₁ else B₂`. Layout: `jumpPos r L₁; B₂; jump E; L₁: B₁; E:`. -/
def Block.ite (r : ℕ) (B₁ B₂ : Block) : Block where
  len := B₁.len + B₂.len + 2
  code b := [Instr.jumpPos r (b + B₂.len + 2)] ++ B₂.code (b + 1) ++
    [Instr.jump (b + B₁.len + B₂.len + 2)] ++ B₁.code (b + B₂.len + 2)
  code_len b := by simp [B₁.code_len, B₂.code_len]; omega

theorem spec_ite {ω : ℕ → Bool} {r : ℕ} {B₁ B₂ : Block} {pre pre₁ pre₂ : Config → Prop}
    {post₁ post₂ : Config → Config → Prop} (h₁ : Spec ω B₁ pre₁ post₁) (h₂ : Spec ω B₂ pre₂ post₂)
    (hp₁ : ∀ c, c.pc = 0 → pre c → 0 < c.mem r → pre₁ (c.tick (testCost r c)))
    (hp₂ : ∀ c, c.pc = 0 → pre c → c.mem r ≤ 0 → pre₂ (c.tick (testCost r c))) :
    Spec ω (Block.ite r B₁ B₂) pre (fun c c' =>
      (0 < c.mem r ∧ post₁ (c.tick (testCost r c)) c') ∨
      (c.mem r ≤ 0 ∧ ∃ c₂, c₂.pc = 0 ∧ post₂ (c.tick (testCost r c)) c₂ ∧ c' = c₂.tick 1)) := by
  intro P b hP c hc hpre
  have hl2 := B₂.code_len (b + 1)
  have hjp : P[b]? = some (Instr.jumpPos r (b + B₂.len + 2)) := by
    simpa using hP.instr_of_append _ [] (B₂.code (b + 1) ++
      [Instr.jump (b + B₁.len + B₂.len + 2)] ++ B₁.code (b + B₂.len + 2)) (by simp [Block.ite])
  by_cases hr : 0 < c.mem r
  · have hP1 : CodeAt P (b + B₂.len + 2) B₁ :=
      hP.of_append B₁ ([Instr.jumpPos r (b + B₂.len + 2)] ++ B₂.code (b + 1) ++
      [Instr.jump (b + B₁.len + B₂.len + 2)]) [] _ (by simp [Block.ite]) (by simp [hl2]; omega)
    obtain ⟨c', hc', hr', hp'⟩ := h₁ P _ hP1 (c.tick (testCost r c)) (by simp [hc])
      (hp₁ c hc hpre hr)
    refine ⟨c', hc', ?_, Or.inl ⟨hr, hp'⟩⟩
    apply Reaches.step_left
    rw [step_of_get hjp]
    have e1 : exec (Instr.jumpPos r (b + B₂.len + 2)) ω { c with pc := b } =
        { c.tick (testCost r c) with pc := b + B₂.len + 2 } := by
      simp [exec, hr, Config.tick, testCost]
    rw [e1]
    convert hr' using 2
    simp [Block.ite]; omega
  · push Not at hr
    have hP2 : CodeAt P (b + 1) B₂ :=
      hP.of_append B₂ [Instr.jumpPos r (b + B₂.len + 2)]
        ([Instr.jump (b + B₁.len + B₂.len + 2)] ++ B₁.code (b + B₂.len + 2)) _
        (by simp [Block.ite]) (by simp)
    have hjmp : P[b + 1 + B₂.len]? = some (Instr.jump (b + B₁.len + B₂.len + 2)) := by
      have := hP.instr_of_append (Instr.jump (b + B₁.len + B₂.len + 2))
        ([Instr.jumpPos r (b + B₂.len + 2)] ++ B₂.code (b + 1))
        (B₁.code (b + B₂.len + 2)) (by simp [Block.ite])
      have hidx : b + 1 + B₂.len =
          b + ([Instr.jumpPos r (b + B₂.len + 2)] ++ B₂.code (b + 1)).length := by
        simp [hl2]; omega
      rw [hidx]; exact this
    obtain ⟨c₂, hc₂, hr₂, hp₂'⟩ := h₂ P _ hP2 (c.tick (testCost r c)) (by simp [hc])
      (hp₂ c hc hpre hr)
    refine ⟨c₂.tick 1, by simp [hc₂], ?_, Or.inr ⟨hr, c₂, hc₂, hp₂', rfl⟩⟩
    apply Reaches.step_left
    rw [step_of_get hjp]
    have e1 : exec (Instr.jumpPos r (b + B₂.len + 2)) ω { c with pc := b } =
        { c.tick (testCost r c) with pc := b + 1 } := by
      simp [exec, Config.tick, testCost, not_lt.mpr hr]
    rw [e1]
    refine hr₂.trans (Reaches.single ?_)
    rw [step_of_get hjmp]
    simp [exec, Config.tick, Block.ite]; omega

/-! ### While loops -/

/-- `while mem[r] > 0 do B`. Layout: `L: jumpPos r (L+2); jump E; B; jump L; E:`. -/
def Block.while (r : ℕ) (B : Block) : Block where
  len := B.len + 3
  code b := [Instr.jumpPos r (b + 2), Instr.jump (b + B.len + 3)] ++ B.code (b + 2) ++
    [Instr.jump b]
  code_len b := by simp [B.code_len]

/-- The while rule. `Inv c₀ c` is a loop invariant relative to the start configuration `c₀`,
`μ c₀ c` a decreasing measure. The body is specified from the configuration right after a
successful test (charged `testCost`), and must re-establish the invariant after the backward jump
(charged `1`). On exit the final configuration is `cf` after a failed test and the exit jump. -/
theorem spec_while {ω : ℕ → Bool} {r : ℕ} {B : Block} (pre : Config → Prop)
    (Inv : Config → Config → Prop) (μ : Config → Config → ℕ)
    (hinit : ∀ c, c.pc = 0 → pre c → Inv c c)
    (hbody : ∀ c₀ c, c.pc = 0 → Inv c₀ c → 0 < c.mem r →
      Spec ω B (fun c₁ => c₁ = c.tick (testCost r c))
        (fun _ c₂ => Inv c₀ (c₂.tick 1) ∧ μ c₀ (c₂.tick 1) < μ c₀ c)) :
    Spec ω (Block.while r B) pre (fun c₀ c' =>
      ∃ cf, cf.pc = 0 ∧ Inv c₀ cf ∧ cf.mem r ≤ 0 ∧ c' = (cf.tick (testCost r cf)).tick 1) := by
  intro P b hP c₀ hc₀ hpre
  have hl := B.code_len (b + 2)
  have hjp : P[b]? = some (Instr.jumpPos r (b + 2)) := by
    simpa using hP.instr_of_append _ [] ([Instr.jump (b + B.len + 3)] ++ B.code (b + 2) ++
      [Instr.jump b]) (by simp [Block.while])
  have hje : P[b + 1]? = some (Instr.jump (b + B.len + 3)) := by
    simpa using hP.instr_of_append _ [Instr.jumpPos r (b + 2)] (B.code (b + 2) ++
      [Instr.jump b]) (by simp [Block.while])
  have hjb : P[b + 2 + B.len]? = some (Instr.jump b) := by
    have := hP.instr_of_append (Instr.jump b) ([Instr.jumpPos r (b + 2), Instr.jump (b + B.len + 3)] ++
      B.code (b + 2)) [] (by simp [Block.while])
    have hidx : b + 2 + B.len =
        b + ([Instr.jumpPos r (b + 2), Instr.jump (b + B.len + 3)] ++ B.code (b + 2)).length := by
      simp [hl]; omega
    rw [hidx]; exact this
  have hPB : CodeAt P (b + 2) B :=
    hP.of_append B [Instr.jumpPos r (b + 2), Instr.jump (b + B.len + 3)] [Instr.jump b] _
      (by simp [Block.while]) (by simp)
  suffices H : ∀ m, ∀ c, c.pc = 0 → Inv c₀ c → μ c₀ c ≤ m → ∃ cf, cf.pc = 0 ∧
      Reaches P ω { c with pc := b } { (cf.tick (testCost r cf)).tick 1 with pc := b + B.len + 3 }
      ∧ Inv c₀ cf ∧ cf.mem r ≤ 0 by
    obtain ⟨cf, h1, h2, h3, h4⟩ := H _ c₀ hc₀ (hinit c₀ hc₀ hpre) le_rfl
    refine ⟨_, by simp [h1], ?_, cf, h1, h3, h4, rfl⟩
    simpa [Block.while, add_assoc] using h2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hc hinv hμ
    by_cases hr : 0 < c.mem r
    · obtain ⟨c₂, hc₂, hr₂, hinv₂, hμ₂⟩ := hbody c₀ c hc hinv hr P (b + 2) hPB
        (c.tick (testCost r c)) (by simp [hc]) rfl
      obtain ⟨cf, h1, h2, h3, h4⟩ := ih (μ c₀ (c₂.tick 1)) (by omega) (c₂.tick 1)
        (by simp [hc₂]) hinv₂ le_rfl
      refine ⟨cf, h1, ?_, h3, h4⟩
      apply Reaches.step_left
      rw [step_of_get hjp]
      have e1 : exec (Instr.jumpPos r (b + 2)) ω { c with pc := b } =
          { c.tick (testCost r c) with pc := b + 2 } := by
        simp [exec, Config.tick, testCost, hr]
      rw [e1]
      refine hr₂.trans (Reaches.step_left ?_)
      rw [step_of_get hjb]
      convert h2 using 1
      simp [exec, Config.tick]
    · push Not at hr
      refine ⟨c, hc, ?_, hinv, hr⟩
      apply Reaches.step_left
      rw [step_of_get hjp]
      have e1 : exec (Instr.jumpPos r (b + 2)) ω { c with pc := b } =
          { c.tick (testCost r c) with pc := b + 1 } := by
        simp [exec, Config.tick, testCost, not_lt.mpr hr]
      rw [e1]
      apply Reaches.single
      rw [step_of_get hje]
      simp [exec, Config.tick]

/-! ### Closed programs -/

/-- The program consisting of a block placed at address `0`. -/
def Block.toProgram (B : Block) : Program := B.code 0

theorem Block.codeAt_toProgram (B : Block) : CodeAt B.toProgram 0 B := by
  intro i _; simp [Block.toProgram]

@[simp] theorem Block.toProgram_length (B : Block) : B.toProgram.length = B.len := B.code_len 0

@[simp] theorem outputOf_setpc (c : Config) (p : ℕ) : outputOf { c with pc := p } = outputOf c :=
  rfl

/-- Running a closed block from the initial configuration: it halts in a configuration with
the block's postcondition. -/
theorem spec_toProgram {ω : ℕ → Bool} {B : Block} {pre : Config → Prop}
    {post : Config → Config → Prop} (h : Spec ω B pre post) (input : List ℤ)
    (hpre : pre (initConfig input)) :
    ∃ c', c'.pc = 0 ∧ post (initConfig input) c' ∧
      Outputs B.toProgram ω input (outputOf c') ∧ CostWithin B.toProgram ω input c'.cost := by
  obtain ⟨c', hc', hr, hp⟩ := h B.toProgram 0 B.codeAt_toProgram (initConfig input) rfl hpre
  have hr' : Reaches B.toProgram ω (initConfig input) { c' with pc := B.len } := by
    simpa [initConfig] using hr
  have hh : Halted B.toProgram { c' with pc := B.len } := by simp [Halted]
  exact ⟨c', hc', hp, outputs_of_reaches hr' hh rfl, costWithin_of_reaches hr' hh le_rfl⟩

/-! ### Determinism -/

/-- A block whose code never contains a coin toss, at any base. -/
def Block.NoRand (B : Block) : Prop := ∀ b d, Instr.rand d ∉ B.code b

theorem Block.NoRand.toProgram {B : Block} (h : B.NoRand) : Deterministic B.toProgram :=
  fun d => h 0 d

theorem Block.noRand_instr {i : Instr} (h : ∀ d, i ≠ Instr.rand d) : (Block.instr i).NoRand := by
  intro b d hd; simp [Block.instr] at hd; exact h d hd.symm

theorem Block.NoRand.seq {B₁ B₂ : Block} (h₁ : B₁.NoRand) (h₂ : B₂.NoRand) :
    (B₁.seq B₂).NoRand := by
  intro b d hd; simp only [Block.seq, List.mem_append] at hd
  rcases hd with hd | hd; exacts [h₁ _ _ hd, h₂ _ _ hd]

theorem Block.NoRand.ite {r : ℕ} {B₁ B₂ : Block} (h₁ : B₁.NoRand) (h₂ : B₂.NoRand) :
    (Block.ite r B₁ B₂).NoRand := by
  intro b d hd; simp only [Block.ite, List.mem_append, List.mem_singleton] at hd
  rcases hd with ((hd | hd) | hd) | hd
  · cases hd
  · exact h₂ _ _ hd
  · cases hd
  · exact h₁ _ _ hd

theorem Block.NoRand.while {r : ℕ} {B : Block} (h : B.NoRand) : (Block.while r B).NoRand := by
  intro b d hd; simp only [Block.while, List.mem_append, List.mem_cons, List.mem_singleton,
    List.not_mem_nil] at hd
  rcases hd with ((hd | hd | hd) | hd) | hd <;> first | exact h _ _ hd | simp_all

theorem Block.noRand_skip : Block.skip.NoRand := by intro b d hd; simp [Block.skip] at hd


end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum

/-! ## Straight-line code -/

/-- Execute a list of instructions in order (meaningful for non-jump instructions). -/
def execs : List Instr → (ℕ → Bool) → Config → Config
  | [], _, c => c
  | i :: is, ω, c => execs is ω (exec i ω c)

@[simp] theorem execs_nil (ω : ℕ → Bool) (c : Config) : execs [] ω c = c := rfl
@[simp] theorem execs_cons (i : Instr) (is : List Instr) (ω : ℕ → Bool) (c : Config) :
    execs (i :: is) ω c = execs is ω (exec i ω c) := rfl

theorem execs_setpc (is : List Instr) (h : ∀ i ∈ is, i.NonJump) (ω : ℕ → Bool) (c : Config)
    (p : ℕ) : execs is ω { c with pc := p } = { execs is ω c with pc := p + is.length } := by
  induction is generalizing c p with
  | nil => simp
  | cons i is ih =>
    simp only [execs_cons]
    rw [exec_setpc i (h i (by simp)), ih (fun j hj => h j (by simp [hj]))]
    have e : (exec i ω c) = { exec i ω c with pc := (exec i ω c).pc } := rfl
    rw [e, ih (fun j hj => h j (by simp [hj]))]
    simp; omega

/-- A straight-line block of non-jump instructions. -/
def Block.straight (is : List Instr) : Block := ⟨is.length, fun _ => is, fun _ => rfl⟩

theorem reaches_execs {P : Program} {ω : ℕ → Bool} (is : List Instr)
    (h : ∀ i ∈ is, i.NonJump) (b : ℕ) (hP : ∀ k < is.length, P[b + k]? = is[k]?)
    (c : Config) (hc : c.pc = b) : Reaches P ω c (execs is ω c) := by
  induction is generalizing b c with
  | nil => exact Reaches.refl P ω c
  | cons i is ih =>
    have hget : P[c.pc]? = some i := by rw [hc]; simpa using hP 0 (by simp)
    apply Reaches.step_left
    rw [step_of_get hget]
    apply ih (fun j hj => h j (by simp [hj])) (b + 1)
    · intro k hk
      have := hP (k + 1) (by simp; omega)
      rw [show b + 1 + k = b + (k + 1) by omega, this]; simp
    · rw [exec_pc i (h i (by simp)), hc]

theorem spec_straight (ω : ℕ → Bool) (is : List Instr) (h : ∀ i ∈ is, i.NonJump) :
    Spec ω (Block.straight is) (fun _ => True)
      (fun c c' => c' = { execs is ω c with pc := 0 }) := by
  intro P b hP c hc _
  refine ⟨_, rfl, ?_, rfl⟩
  have := reaches_execs (ω := ω) is h b (fun k hk => hP k hk) { c with pc := b } rfl
  rw [execs_setpc is h] at this
  simpa [Block.straight] using this

theorem Block.noRand_straight {is : List Instr} (h : ∀ d, Instr.rand d ∉ is) :
    (Block.straight is).NoRand := fun _ d => h d

/-- A single non-jump instruction as an explicit configuration update, normalized. -/
theorem spec_instr_eq (ω : ℕ → Bool) (i : Instr) (hi : i.NonJump) :
    Spec ω (Block.instr i) (fun _ => True)
      (fun c c' => c'.mem = (exec i ω c).mem ∧ c'.coins = (exec i ω c).coins ∧
        c'.cost = (exec i ω c).cost) :=
  (spec_instr ω i hi).conseq (fun _ _ _ => trivial) (fun c c' _ _ _ h => by subst h; simp)

end SubsetSumPartialMatch.SubsetSum


