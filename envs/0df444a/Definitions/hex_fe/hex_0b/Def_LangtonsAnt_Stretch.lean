-- Prove2me | Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
-- name    : LangtonsAnt_Stretch
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:33.548013+00:00
-- url     : https://prove2.me/theorems/fe0b394d-ce08-5055-adc7-189d81831bbc
-- title:
--   Langton's ant — Stretch definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Stretch.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Single-corridor leveling, seam stretching (`stretch` and `stretchN`), forward/backward crossing lemmas, and the single-corridor Insertion Theorem.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Stretch`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma

/-
Stretching (`proofs/langtons_ant/two_black_cells.md`, Section 3).

A *leveling* is a vector `u` together with a level function on the cells that the translation
by `u` raises by 4; for a highway with drift `u = (2 e₁, 2 e₂)` the level is `e₁ x + e₂ y`.
`stretch L s σ` moves everything on the levels `≥ s` (the cells and, if it is there, the ant)
by `u` and fills the gap with a copy of the four levels below the seam `s`.
`stretchN L s n` does this `n` times.

Formalized here:

* `step_stretch`, `run_stretchN_low`, `run_stretchN_high` : the step of the ant commutes with
  stretching as long as the ant neither crosses the seam nor stands on the four levels below
  it (Lemma 3.2);
* `stretchN_seam` : the seam can be moved through levels on which the coloring is periodic
  (Lemma 3.3);
* `crossing_forward`, `crossing_backward` : a block of 104 steps that moves the ant by `±u` and
  carries the coloring with it absorbs the inserted periods (Lemma 3.4);
* `stretchN_pos_low`, …, `stretchN_col_gap` : what `stretchN` does to a state, in closed form
  (Definition 3.1);
* `crossing_forward_pos`, `crossing_backward_pos` : where the ant stands during the inserted
  periods (the last sentences of Lemma 3.4);
* `insertion`, `insertion_highway_low`, `insertion_highway_high` : the Insertion Theorem
  (Theorem 3.6, parts 1 and 3), for a guard given as a derivation (`Guarded`);
* `insertion_visited`, `insertion_complete_low`, `insertion_complete_high` : the Insertion Theorem
  with the cells on which the ant of the stretched run stands (all three parts of Theorem 3.6),
  for a guard that carries this set of cells (`GuardedV`);
* `insertion2` : the induction for two stretches, with hypotheses on the state that carries the
  inner stretch (`Guarded2`);
* `insertion_perp`, `insertion_perp_highway` : two perpendicular stretches (Theorem 3.8), with
  hypotheses on the base run only (`GuardedPerp`);
* `insertion_par`, `insertion_par_highway` : two stretches along the same leveling
  (Theorem 3.8), with hypotheses on the base run only (`GuardedPar`);
* `insertion_visited_from` : the cells of the ant from a later time on, for a guard cut in two;
* `stretchN_black_iff`, `stretch2_black_iff` (with `fill_white_perp`, `fill_white_par`,
  `moveCell_perp`, `moveCell_par`) : if the fill periods are white, the stretched states are the
  states in which the black cells above the seams are moved, the members of a family (Section 4).

Nothing here depends on the rule of the ant beyond the definition of `step`, and nothing
depends on the number 104, which is written `P` below.
-/

namespace LangtonsAnt

/-! ### Levelings -/

/-- A vector `u` and a level function that the translation by `u` raises by 4. -/
structure Leveling where
  u : Cell
  lev : Cell → Int
  lev_add : ∀ z, lev (z + u) = lev z + 4

/-- The leveling of the drift `(2 e₁, 2 e₂)`, `e₁, e₂ = ±1`: the level is `e₁ x + e₂ y`. -/
def Leveling.ofSigns (e₁ e₂ : Int) (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1) : Leveling where
  u := ⟨2 * e₁, 2 * e₂⟩
  lev := fun z => e₁ * z.x + e₂ * z.y
  lev_add := by
    intro z
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp <;> omega

theorem Leveling.lev_sub (L : Leveling) (z : Cell) : L.lev (z - L.u) = L.lev z - 4 := by
  have h := L.lev_add (z - L.u)
  rw [Cell.sub_add_cancel] at h
  omega

/-! ### Runs -/

@[simp] theorem step_col (σ : State) (z : Cell) :
    (step σ).col z = if z = σ.pos then !σ.col z else σ.col z := rfl

theorem run_one (σ : State) : run 1 σ = step σ := rfl

/-! ### Stretching by one period -/

/-- Move the levels `≥ s`, and the ant if it is there, by `u`; the levels `[s, s + 4)` become a
copy of the levels `[s - 4, s)`. -/
def stretch (L : Leveling) (s : Int) (σ : State) : State where
  col := fun y => if L.lev y < s then σ.col y else σ.col (y - L.u)
  pos := if L.lev σ.pos < s then σ.pos else σ.pos + L.u
  dir := σ.dir

@[simp] theorem stretch_col (L : Leveling) (s : Int) (σ : State) (y : Cell) :
    (stretch L s σ).col y = if L.lev y < s then σ.col y else σ.col (y - L.u) := rfl

@[simp] theorem stretch_dir (L : Leveling) (s : Int) (σ : State) : (stretch L s σ).dir = σ.dir := rfl

/-! ### Stretching by `n` periods -/

/-- `n` stretches at the seam `s` (equation (3.1) of the note is the definition here). -/
def stretchN (L : Leveling) (s : Int) : Nat → State → State
  | 0, σ => σ
  | n + 1, σ => stretchN L s n (stretch L s σ)

/-! ### What `stretchN` does, in closed form (Definition 3.1) -/

/-- `n` times a cell. -/
def Cell.nsmul (n : Nat) (u : Cell) : Cell := ⟨n * u.x, n * u.y⟩

theorem Cell.nsmul_succ (n : Nat) (u z : Cell) : z + Cell.nsmul (n + 1) u = z + u + Cell.nsmul n u := by
  apply Cell.ext <;> simp [Cell.nsmul] <;> rw [Int.add_mul] <;> omega

theorem Leveling.lev_add_nsmul (L : Leveling) : ∀ (n : Nat) (z : Cell), L.lev (z + Cell.nsmul n L.u) = L.lev z + 4 * n
  | 0, z => by
    have : z + Cell.nsmul 0 L.u = z := by apply Cell.ext <;> simp [Cell.nsmul]
    rw [this]; simp
  | n + 1, z => by
    rw [Cell.nsmul_succ, L.lev_add_nsmul n (z + L.u), L.lev_add]
    omega

/-! ### Crossing -/

/-- The hypotheses of Lemma 3.4 (a): a block of `P` steps moves the ant by `u`; the cells on which
it stands have their levels in `[s + 4, s' - 5]`; (P) and (C+). -/
structure CrossForward (L : Leveling) (P : Nat) (σ : State) (s s' : Int) : Prop where
  pos : (run P σ).pos = σ.pos + L.u
  dir : (run P σ).dir = σ.dir
  lo : ∀ i, i < P → s + 4 ≤ L.lev (run i σ).pos
  hi : ∀ i, i < P → L.lev (run i σ).pos + 5 ≤ s'
  per : ∀ z, s ≤ L.lev z → L.lev z < s + 4 → σ.col z = σ.col (z - L.u)
  cov : ∀ z, s ≤ L.lev z → L.lev z < s' - 4 → (run P σ).col (z + L.u) = σ.col z

/-- The hypotheses of Lemma 3.4 (b): the block moves the ant by `-u`; (P) and (C−). -/
structure CrossBackward (L : Leveling) (P : Nat) (σ : State) (s s' : Int) : Prop where
  pos : (run P σ).pos = σ.pos - L.u
  dir : (run P σ).dir = σ.dir
  lo : ∀ i, i < P → s + 4 ≤ L.lev (run i σ).pos
  hi : ∀ i, i < P → L.lev (run i σ).pos + 5 ≤ s'
  per : ∀ z, s ≤ L.lev z → L.lev z < s + 4 → σ.col z = σ.col (z - L.u)
  cov : ∀ z, s ≤ L.lev z → L.lev z < s' - 4 → (run P σ).col z = σ.col (z + L.u)

/-! ### The Insertion Theorem -/

/-- A guard, as a derivation: `Guarded L P σ s τ s' m` says that the run of `σ`, started with
the seam `s`, has reached the state `τ` with the seam `s'` after `m` crossings. The rules are
those of Definition 3.5 of the note: a step on the low side or on the high side of the seam
(Lemma 3.2), moving the seam through levels on which the coloring is periodic (Lemma 3.3), and
crossings (Lemma 3.4). -/
inductive Guarded (L : Leveling) (P : Nat) (σ : State) (s : Int) : State → Int → Nat → Prop
  | start : Guarded L P σ s σ s 0
  | low {τ : State} {s' : Int} {m : Nat} : Guarded L P σ s τ s' m →
      L.lev τ.pos < s' - 4 → L.lev (step τ).pos < s' → Guarded L P σ s (step τ) s' m
  | high {τ : State} {s' : Int} {m : Nat} : Guarded L P σ s τ s' m →
      s' ≤ L.lev τ.pos → s' ≤ L.lev (step τ).pos → Guarded L P σ s (step τ) s' m
  | seamUp {τ : State} {s' s'' : Int} {m : Nat} : Guarded L P σ s τ s' m → s' ≤ s'' →
      (∀ z, s' ≤ L.lev z → L.lev z < s'' → τ.col z = τ.col (z - L.u)) →
      (L.lev τ.pos < s' ∨ s'' ≤ L.lev τ.pos) → Guarded L P σ s τ s'' m
  | seamDown {τ : State} {s' s'' : Int} {m : Nat} : Guarded L P σ s τ s' m → s'' ≤ s' →
      (∀ z, s'' ≤ L.lev z → L.lev z < s' → τ.col z = τ.col (z - L.u)) →
      (L.lev τ.pos < s'' ∨ s' ≤ L.lev τ.pos) → Guarded L P σ s τ s'' m
  | forward {τ : State} {s' s'' : Int} {m : Nat} : Guarded L P σ s τ s' m →
      CrossForward L P τ s'' s' → Guarded L P σ s τ s'' (m + 1)
  | backward {τ : State} {s' s'' : Int} {m : Nat} : Guarded L P σ s τ s' m →
      CrossBackward L P τ s' s'' → Guarded L P σ s τ s'' (m + 1)

/-! ### Two stretches (Theorem 3.8)

The state is stretched by `n₂` periods along `L₂` (the inner stretch) and then by `n₁` periods
along `L₁` (the outer stretch). `Guarded2` is a guard for both, as a derivation; its rules speak
about the base state `τ` and about `stretchN L₂ b n₂ τ`, the state with the inner stretch applied.
The lemmas after the theorem show how these hypotheses follow from hypotheses on the base run,
for perpendicular stretches and for two stretches along the same leveling. -/

/-- During `k` steps the ant stays on one side of the seam `s`: below the four levels under it
(below the seam at the end), or at or above it. -/
def Safe (L : Leveling) (s : Int) (k : Nat) (σ : State) : Prop :=
  ((∀ i, i < k → L.lev (run i σ).pos < s - 4) ∧ L.lev (run k σ).pos < s) ∨
  (∀ i, i ≤ k → s ≤ L.lev (run i σ).pos)

inductive Guarded2 (L₁ L₂ : Leveling) (P n₂ : Nat) (σ : State) (s₁ s₂ : Int) :
    State → Int → Int → Nat → Nat → Prop
  | start : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ σ s₁ s₂ 0 0
  /-- a step that crosses neither seam -/
  | step {τ : State} {a b : Int} {m₁ m₂ : Nat} : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂ →
      Safe L₂ b 1 τ → Safe L₁ a 1 (stretchN L₂ b n₂ τ) →
      Guarded2 L₁ L₂ P n₂ σ s₁ s₂ (step τ) a b m₁ m₂
  /-- the inner seam is moved (Lemma 3.3 for `L₂`, either direction) -/
  | seamInner {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂ →
      stretchN L₂ b n₂ τ = stretchN L₂ b' n₂ τ →
      Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b' m₁ m₂
  /-- the outer seam is moved up (Lemma 3.3 for `L₁`, in the state with the inner stretch) -/
  | seamOuterUp {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂ →
      a ≤ a' →
      (∀ z, a ≤ L₁.lev z → L₁.lev z < a' →
        (stretchN L₂ b n₂ τ).col z = (stretchN L₂ b n₂ τ).col (z - L₁.u)) →
      (L₁.lev (stretchN L₂ b n₂ τ).pos < a ∨ a' ≤ L₁.lev (stretchN L₂ b n₂ τ).pos) →
      Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a' b m₁ m₂
  /-- the outer seam is moved down -/
  | seamOuterDown {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂ →
      a' ≤ a →
      (∀ z, a' ≤ L₁.lev z → L₁.lev z < a →
        (stretchN L₂ b n₂ τ).col z = (stretchN L₂ b n₂ τ).col (z - L₁.u)) →
      (L₁.lev (stretchN L₂ b n₂ τ).pos < a' ∨ a ≤ L₁.lev (stretchN L₂ b n₂ τ).pos) →
      Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a' b m₁ m₂
  /-- a crossing of the inner stretch; the outer seam is not crossed during the inserted periods -/
  | innerForward {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂ →
      CrossForward L₂ P τ b' b → Safe L₁ a (P * n₂) (stretchN L₂ b n₂ τ) →
      Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b' m₁ (m₂ + 1)
  | innerBackward {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂ →
      CrossBackward L₂ P τ b b' → Safe L₁ a (P * n₂) (stretchN L₂ b n₂ τ) →
      Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b' m₁ (m₂ + 1)
  /-- a crossing of the outer stretch, in the state with the inner stretch -/
  | outerForward {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂ →
      CrossForward L₁ P (stretchN L₂ b n₂ τ) a' a →
      Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a' b (m₁ + 1) m₂
  | outerBackward {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂ →
      CrossBackward L₁ P (stretchN L₂ b n₂ τ) a a' →
      Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a' b (m₁ + 1) m₂

/-! ### The coloring of a stretched state, cell by cell -/

theorem Cell.sub_nsmul_zero (u z : Cell) : z - Cell.nsmul 0 u = z := by
  apply Cell.ext <;> simp [Cell.nsmul]

theorem Cell.add_nsmul_zero (u z : Cell) : z + Cell.nsmul 0 u = z := by
  apply Cell.ext <;> simp [Cell.nsmul]

/-- The number of periods by which the cells of level `l` have been moved when the stretch with
seam `s` is applied `n` times: `0` below the seam, `n` above the gap, and in the gap the number
that takes the level back into the fill period `[s - 4, s)`. -/
def shiftCount (s : Int) : Nat → Int → Nat
  | 0, _ => 0
  | n + 1, l => if l - 4 * (shiftCount s n l : Int) < s then shiftCount s n l else shiftCount s n l + 1

/-! ### Two perpendicular stretches -/

/-- Two levelings are perpendicular: the vector of each does not change the levels of the other. -/
structure Perp (L₁ L₂ : Leveling) : Prop where
  lev₁ : ∀ z, L₁.lev (z + L₂.u) = L₁.lev z
  lev₂ : ∀ z, L₂.lev (z + L₁.u) = L₂.lev z

theorem Perp.lev₁_nsmul {L₁ L₂ : Leveling} (h : Perp L₁ L₂) :
    ∀ (n : Nat) (z : Cell), L₁.lev (z + Cell.nsmul n L₂.u) = L₁.lev z
  | 0, z => by rw [Cell.add_nsmul_zero]
  | n + 1, z => by rw [Cell.nsmul_succ, h.lev₁_nsmul n (z + L₂.u), h.lev₁]

theorem Perp.lev₁_sub_nsmul {L₁ L₂ : Leveling} (h : Perp L₁ L₂) (n : Nat) (z : Cell) :
    L₁.lev (z - Cell.nsmul n L₂.u) = L₁.lev z := by
  have e := h.lev₁_nsmul n (z - Cell.nsmul n L₂.u)
  rw [Cell.sub_add_cancel] at e
  exact e.symm

theorem Perp.lev₂_sub {L₁ L₂ : Leveling} (h : Perp L₁ L₂) (z : Cell) : L₂.lev (z - L₁.u) = L₂.lev z := by
  have e := h.lev₂ (z - L₁.u)
  rw [Cell.sub_add_cancel] at e
  exact e.symm

/-! ### Two stretches along the same leveling

The outer stretch is the lower one: its seam `a` stays at or below the seam `b` of the inner
stretch, so that the levels at and below `a` are not changed by the inner stretch. -/

/-! ### Theorem 3.8 with hypotheses on the base run only -/

/-- During `k` steps the ant is below the four levels under the seam `s`, or at or above it. -/
def Clear (L : Leveling) (s : Int) (k : Nat) (σ : State) : Prop :=
  (∀ i, i ≤ k → L.lev (run i σ).pos < s - 4) ∨ (∀ i, i ≤ k → s ≤ L.lev (run i σ).pos)

/-- A guard for two perpendicular stretches (Definition 3.7, perpendicular case): every rule is a
rule of `Guarded` for one of the two levelings, and during the block of a crossing the ant stays
clear of the seam of the other stretch. All hypotheses are about the base run. -/
inductive GuardedPerp (L₁ L₂ : Leveling) (P : Nat) (σ : State) (s₁ s₂ : Int) :
    State → Int → Int → Nat → Nat → Prop
  | start : GuardedPerp L₁ L₂ P σ s₁ s₂ σ s₁ s₂ 0 0
  | step {τ : State} {a b : Int} {m₁ m₂ : Nat} : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂ →
      Safe L₁ a 1 τ → Safe L₂ b 1 τ → GuardedPerp L₁ L₂ P σ s₁ s₂ (step τ) a b m₁ m₂
  | seamUp₁ {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂ →
      a ≤ a' → (∀ z, a ≤ L₁.lev z → L₁.lev z < a' → τ.col z = τ.col (z - L₁.u)) →
      (L₁.lev τ.pos < a ∨ a' ≤ L₁.lev τ.pos) → GuardedPerp L₁ L₂ P σ s₁ s₂ τ a' b m₁ m₂
  | seamDown₁ {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂ →
      a' ≤ a → (∀ z, a' ≤ L₁.lev z → L₁.lev z < a → τ.col z = τ.col (z - L₁.u)) →
      (L₁.lev τ.pos < a' ∨ a ≤ L₁.lev τ.pos) → GuardedPerp L₁ L₂ P σ s₁ s₂ τ a' b m₁ m₂
  | seamUp₂ {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂ →
      b ≤ b' → (∀ z, b ≤ L₂.lev z → L₂.lev z < b' → τ.col z = τ.col (z - L₂.u)) →
      (L₂.lev τ.pos < b ∨ b' ≤ L₂.lev τ.pos) → GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b' m₁ m₂
  | seamDown₂ {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂ →
      b' ≤ b → (∀ z, b' ≤ L₂.lev z → L₂.lev z < b → τ.col z = τ.col (z - L₂.u)) →
      (L₂.lev τ.pos < b' ∨ b ≤ L₂.lev τ.pos) → GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b' m₁ m₂
  | forward₁ {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂ →
      CrossForward L₁ P τ a' a → Clear L₂ b P τ → GuardedPerp L₁ L₂ P σ s₁ s₂ τ a' b (m₁ + 1) m₂
  | backward₁ {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂ →
      CrossBackward L₁ P τ a a' → Clear L₂ b P τ → GuardedPerp L₁ L₂ P σ s₁ s₂ τ a' b (m₁ + 1) m₂
  | forward₂ {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂ →
      CrossForward L₂ P τ b' b → Clear L₁ a P τ → GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b' m₁ (m₂ + 1)
  | backward₂ {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂ →
      CrossBackward L₂ P τ b b' → Clear L₁ a P τ → GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b' m₁ (m₂ + 1)

/-- A guard for two stretches along the same leveling (Definition 3.7, parallel case). The first
stretch is the lower one: its seam `a` never exceeds the seam `b` of the second, a crossing of
the first uses only levels below `b`, and a crossing of the second only levels above `a`. -/
inductive GuardedPar (L : Leveling) (P : Nat) (σ : State) (s₁ s₂ : Int) :
    State → Int → Int → Nat → Nat → Prop
  | start : s₁ ≤ s₂ → GuardedPar L P σ s₁ s₂ σ s₁ s₂ 0 0
  | step {τ : State} {a b : Int} {m₁ m₂ : Nat} : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂ →
      Safe L a 1 τ → Safe L b 1 τ → GuardedPar L P σ s₁ s₂ (step τ) a b m₁ m₂
  | seamUp₁ {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂ →
      a ≤ a' → a' ≤ b → (∀ z, a ≤ L.lev z → L.lev z < a' → τ.col z = τ.col (z - L.u)) →
      (L.lev τ.pos < a ∨ a' ≤ L.lev τ.pos) → GuardedPar L P σ s₁ s₂ τ a' b m₁ m₂
  | seamDown₁ {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂ →
      a' ≤ a → (∀ z, a' ≤ L.lev z → L.lev z < a → τ.col z = τ.col (z - L.u)) →
      (L.lev τ.pos < a' ∨ a ≤ L.lev τ.pos) → GuardedPar L P σ s₁ s₂ τ a' b m₁ m₂
  | seamUp₂ {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂ →
      b ≤ b' → (∀ z, b ≤ L.lev z → L.lev z < b' → τ.col z = τ.col (z - L.u)) →
      (L.lev τ.pos < b ∨ b' ≤ L.lev τ.pos) → GuardedPar L P σ s₁ s₂ τ a b' m₁ m₂
  | seamDown₂ {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂ →
      b' ≤ b → a ≤ b' → (∀ z, b' ≤ L.lev z → L.lev z < b → τ.col z = τ.col (z - L.u)) →
      (L.lev τ.pos < b' ∨ b ≤ L.lev τ.pos) → GuardedPar L P σ s₁ s₂ τ a b' m₁ m₂
  | forward₁ {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂ →
      CrossForward L P τ a' a → GuardedPar L P σ s₁ s₂ τ a' b (m₁ + 1) m₂
  | backward₁ {τ : State} {a a' b : Int} {m₁ m₂ : Nat} : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂ →
      CrossBackward L P τ a a' → a' ≤ b → GuardedPar L P σ s₁ s₂ τ a' b (m₁ + 1) m₂
  | forward₂ {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂ →
      CrossForward L P τ b' b → a ≤ b' → GuardedPar L P σ s₁ s₂ τ a b' m₁ (m₂ + 1)
  | backward₂ {τ : State} {a b b' : Int} {m₁ m₂ : Nat} : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂ →
      CrossBackward L P τ b b' → GuardedPar L P σ s₁ s₂ τ a b' m₁ (m₂ + 1)

/-! ### Certificates -/

/-- A certificate of the Highway Lemma for the state `τ`: the hypotheses of `highway_lemma`. -/
structure HighwayCert (Q : Nat) (w : Cell) (R : Cell → Prop) (τ : State) : Prop where
  closed : ∀ z, R z → R (z + w)
  path : ∀ j, j < Q → R (run j τ).pos
  dir : (run Q τ).dir = τ.dir
  pos : (run Q τ).pos = τ.pos + w
  col : ∀ z, R z → (run Q τ).col (z + w) = τ.col z

/-! ### The Insertion Theorem with the visited cells (Theorem 3.6, all three parts) -/

/-! ### Two stretches: the highway (Theorem 3.8 (2)) -/

/-! ### The cells of the ant from a later time on -/

/-! ### The members of a family are the stretched states -/

/-- The map `S` of Definition 3.1: a cell below the seam stays, a cell at or above it moves by `n u`. -/
def moveCell (L : Leveling) (s : Int) (n : Nat) (z : Cell) : Cell :=
  if L.lev z < s then z else z + Cell.nsmul n L.u

end LangtonsAnt


