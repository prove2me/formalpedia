-- Prove2me | solution 1 for LangtonsAnt.insertion_perp_highway
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:49.838557+00:00
-- url     : https://prove2.me/submissions/1137e84b-471a-44c4-adc0-a9e06cf365cc

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_e7.hex_4e.Thm_LangtonsAnt_Clear_safe
import Theorems.hex_69.hex_5f.Thm_LangtonsAnt_HighwayCert_agree
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_dd.hex_f3.Thm_LangtonsAnt_HighwayCert_shift
import Theorems.hex_f0.hex_77.Thm_LangtonsAnt_Safe_mono
import Theorems.hex_5d.hex_a6.Thm_LangtonsAnt_agree_stretchN_high
import Theorems.hex_78.hex_2b.Thm_LangtonsAnt_agree_stretchN_low
import Theorems.hex_2b.hex_5f.Thm_LangtonsAnt_crossing_backward_pos
import Theorems.hex_8b.hex_46.Thm_LangtonsAnt_crossing_forward_pos
import Theorems.hex_11.hex_4c.Thm_LangtonsAnt_inserted_index
import Theorems.hex_ae.hex_7a.Thm_LangtonsAnt_insertion2
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_11.hex_f5.Thm_LangtonsAnt_run_stretchN_safe
import Theorems.hex_72.hex_58.Thm_LangtonsAnt_stretchN_col
import Theorems.hex_5f.hex_59.Thm_LangtonsAnt_stretchN_dir
import Theorems.hex_08.hex_8e.Thm_LangtonsAnt_stretchN_pos
import Theorems.hex_70.hex_d3.Thm_LangtonsAnt_stretchN_seam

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

/-! ### Runs -/

/-! ### Stretching by one period -/

/-! ### Stretching by `n` periods -/

/-! ### What `stretchN` does, in closed form (Definition 3.1) -/

/-! ### Crossing -/

/-! ### The Insertion Theorem -/

/-! ### Two stretches (Theorem 3.8)

The state is stretched by `n₂` periods along `L₂` (the inner stretch) and then by `n₁` periods
along `L₁` (the outer stretch). `Guarded2` is a guard for both, as a derivation; its rules speak
about the base state `τ` and about `stretchN L₂ b n₂ τ`, the state with the inner stretch applied.
The lemmas after the theorem show how these hypotheses follow from hypotheses on the base run,
for perpendicular stretches and for two stretches along the same leveling. -/

/-! ### The coloring of a stretched state, cell by cell -/

/-! ### Two perpendicular stretches -/

/-- The inner stretch does not change the outer level of the ant. -/
theorem Perp.lev_pos {L₁ L₂ : Leveling} (h : Perp L₁ L₂) (b : Int) (n : Nat) (τ : State) :
    L₁.lev (stretchN L₂ b n τ).pos = L₁.lev τ.pos := by
  rw [stretchN_pos]
  by_cases hb : L₂.lev τ.pos < b
  · rw [if_pos hb]
  · rw [if_neg hb, h.lev₁_nsmul]

/-- Steps that cross neither seam, perpendicular case: it is enough to look at the base run. -/
theorem Safe.perp {L₁ L₂ : Leveling} (h : Perp L₁ L₂) {a b : Int} {k : Nat} {τ : State} (n : Nat)
    (h₂ : Safe L₂ b k τ) (h₁ : Safe L₁ a k τ) : Safe L₁ a k (stretchN L₂ b n τ) := by
  have hrun : ∀ i, i ≤ k → L₁.lev (run i (stretchN L₂ b n τ)).pos = L₁.lev (run i τ).pos :=
    fun i hi => by rw [run_stretchN_safe (h₂.mono hi) n, h.lev_pos]
  rcases h₁ with ⟨h1, h2⟩ | h1
  · left
    exact ⟨fun i hi => by rw [hrun i (by omega)]; exact h1 i hi, by rw [hrun k (Nat.le_refl k)]; exact h2⟩
  · right
    exact fun i hi => by rw [hrun i hi]; exact h1 i hi

/-- Periodicity along `L₁` on given outer levels survives the inner stretch. -/
theorem Perp.periodic {L₁ L₂ : Leveling} (h : Perp L₁ L₂) (b : Int) (n : Nat) (τ : State) {lo hi : Int}
    (hper : ∀ z, lo ≤ L₁.lev z → L₁.lev z < hi → τ.col z = τ.col (z - L₁.u)) :
    ∀ z, lo ≤ L₁.lev z → L₁.lev z < hi →
      (stretchN L₂ b n τ).col z = (stretchN L₂ b n τ).col (z - L₁.u) := by
  intro z h1 h2
  rw [stretchN_col, stretchN_col, h.lev₂_sub,
      hper (z - Cell.nsmul (shiftCount b n (L₂.lev z)) L₂.u)
        (by rw [h.lev₁_sub_nsmul]; exact h1) (by rw [h.lev₁_sub_nsmul]; exact h2)]
  congr 1
  apply Cell.ext <;> simp <;> omega

/-- A forward crossing of the outer stretch survives the inner stretch, if its block does not
cross the inner seam. -/
theorem CrossForward.perp {L₁ L₂ : Leveling} (h : Perp L₁ L₂) {P : Nat} {τ : State} {a' a b : Int}
    (n : Nat) (hc : CrossForward L₁ P τ a' a) (hs : Safe L₂ b P τ) :
    CrossForward L₁ P (stretchN L₂ b n τ) a' a := by
  have hrun : ∀ i, i ≤ P → run i (stretchN L₂ b n τ) = stretchN L₂ b n (run i τ) :=
    fun i hi => run_stretchN_safe (hs.mono hi) n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun P (Nat.le_refl P), stretchN_pos, stretchN_pos, hc.pos, h.lev₂]
    by_cases hb : L₂.lev τ.pos < b
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      exact Cell.add_right_comm _ _ _
  · rw [hrun P (Nat.le_refl P), stretchN_dir, stretchN_dir]
    exact hc.dir
  · intro i hi
    rw [hrun i (by omega), h.lev_pos]
    exact hc.lo i hi
  · intro i hi
    rw [hrun i (by omega), h.lev_pos]
    exact hc.hi i hi
  · exact h.periodic b n τ hc.per
  · intro z h1 h2
    rw [hrun P (Nat.le_refl P), stretchN_col, stretchN_col, h.lev₂]
    have e : z + L₁.u - Cell.nsmul (shiftCount b n (L₂.lev z)) L₂.u
        = z - Cell.nsmul (shiftCount b n (L₂.lev z)) L₂.u + L₁.u := by
      apply Cell.ext <;> simp <;> omega
    rw [e]
    exact hc.cov _ (by rw [h.lev₁_sub_nsmul]; exact h1) (by rw [h.lev₁_sub_nsmul]; exact h2)

/-- The same for a backward crossing. -/
theorem CrossBackward.perp {L₁ L₂ : Leveling} (h : Perp L₁ L₂) {P : Nat} {τ : State} {a a' b : Int}
    (n : Nat) (hc : CrossBackward L₁ P τ a a') (hs : Safe L₂ b P τ) :
    CrossBackward L₁ P (stretchN L₂ b n τ) a a' := by
  have hrun : ∀ i, i ≤ P → run i (stretchN L₂ b n τ) = stretchN L₂ b n (run i τ) :=
    fun i hi => run_stretchN_safe (hs.mono hi) n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun P (Nat.le_refl P), stretchN_pos, stretchN_pos, hc.pos, h.lev₂_sub]
    by_cases hb : L₂.lev τ.pos < b
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      apply Cell.ext <;> simp <;> omega
  · rw [hrun P (Nat.le_refl P), stretchN_dir, stretchN_dir]
    exact hc.dir
  · intro i hi
    rw [hrun i (by omega), h.lev_pos]
    exact hc.lo i hi
  · intro i hi
    rw [hrun i (by omega), h.lev_pos]
    exact hc.hi i hi
  · exact h.periodic b n τ hc.per
  · intro z h1 h2
    rw [hrun P (Nat.le_refl P), stretchN_col, stretchN_col, h.lev₂]
    have e : z + L₁.u - Cell.nsmul (shiftCount b n (L₂.lev z)) L₂.u
        = z - Cell.nsmul (shiftCount b n (L₂.lev z)) L₂.u + L₁.u := by
      apply Cell.ext <;> simp <;> omega
    rw [e]
    exact hc.cov _ (by rw [h.lev₁_sub_nsmul]; exact h1) (by rw [h.lev₁_sub_nsmul]; exact h2)

/-- The outer levels of the ant during the periods inserted by a forward crossing of the inner
stretch are the outer levels of the ant during the block of the base run. -/
theorem Safe.inserted_forward_perp {L₁ L₂ : Leveling} (h : Perp L₁ L₂) {P : Nat} (hP : 0 < P)
    {τ : State} {a b' b : Int} (n : Nat) (hc : CrossForward L₂ P τ b' b)
    (hs : (∀ i, i ≤ P → L₁.lev (run i τ).pos < a - 4) ∨ (∀ i, i ≤ P → a ≤ L₁.lev (run i τ).pos)) :
    Safe L₁ a (P * n) (stretchN L₂ b n τ) := by
  have hpos : ∀ k, k ≤ P * n →
      ∃ i, i ≤ P ∧ L₁.lev (run k (stretchN L₂ b n τ)).pos = L₁.lev (run i τ).pos := by
    intro k hk
    by_cases hn : n = 0
    · subst hn
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact ⟨0, Nat.zero_le P, rfl⟩
    · obtain ⟨j, i, hj, hi, e⟩ := inserted_index hP (by omega) hk
      refine ⟨i, hi, ?_⟩
      rw [e, crossing_forward_pos hP n τ b' b hc j i hj hi, h.lev₁_nsmul]
  rcases hs with hs | hs
  · left
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨i, hi, e⟩ := hpos k (by omega)
      rw [e]; exact hs i hi
    · obtain ⟨i, hi, e⟩ := hpos (P * n) (Nat.le_refl _)
      rw [e]; have := hs i hi; omega
  · right
    intro k hk
    obtain ⟨i, hi, e⟩ := hpos k hk
    rw [e]; exact hs i hi

theorem Safe.inserted_backward_perp {L₁ L₂ : Leveling} (h : Perp L₁ L₂) {P : Nat} (hP : 0 < P)
    {τ : State} {a b b' : Int} (n : Nat) (hc : CrossBackward L₂ P τ b b')
    (hs : (∀ i, i ≤ P → L₁.lev (run i τ).pos < a - 4) ∨ (∀ i, i ≤ P → a ≤ L₁.lev (run i τ).pos)) :
    Safe L₁ a (P * n) (stretchN L₂ b n τ) := by
  have hpos : ∀ k, k ≤ P * n →
      ∃ i, i ≤ P ∧ L₁.lev (run k (stretchN L₂ b n τ)).pos = L₁.lev (run i τ).pos := by
    intro k hk
    by_cases hn : n = 0
    · subst hn
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact ⟨0, Nat.zero_le P, rfl⟩
    · obtain ⟨j, i, hj, hi, e⟩ := inserted_index hP (by omega) hk
      refine ⟨i, hi, ?_⟩
      rw [e, crossing_backward_pos hP n τ b b' hc j i hj hi, h.lev₁_nsmul]
  rcases hs with hs | hs
  · left
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨i, hi, e⟩ := hpos k (by omega)
      rw [e]; exact hs i hi
    · obtain ⟨i, hi, e⟩ := hpos (P * n) (Nat.le_refl _)
      rw [e]; have := hs i hi; omega
  · right
    intro k hk
    obtain ⟨i, hi, e⟩ := hpos k hk
    rw [e]; exact hs i hi

/-! ### Two stretches along the same leveling

The outer stretch is the lower one: its seam `a` stays at or below the seam `b` of the inner
stretch, so that the levels at and below `a` are not changed by the inner stretch. -/

/-! ### Theorem 3.8 with hypotheses on the base run only -/

theorem GuardedPerp.guarded2 {L₁ L₂ : Leveling} (hperp : Perp L₁ L₂) {P : Nat} (hP : 0 < P) (n₂ : Nat)
    {σ : State} {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂) : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂ := by
  induction h with
  | start => exact Guarded2.start
  | step _ h₁ h₂ ih => exact Guarded2.step ih h₂ (Safe.perp hperp n₂ h₂ h₁)
  | @seamUp₁ τ a a' b m₁ m₂ _ ha hper hant ih =>
    exact Guarded2.seamOuterUp ih ha (hperp.periodic b n₂ τ hper) (by rw [hperp.lev_pos]; exact hant)
  | @seamDown₁ τ a a' b m₁ m₂ _ ha hper hant ih =>
    exact Guarded2.seamOuterDown ih ha (hperp.periodic b n₂ τ hper) (by rw [hperp.lev_pos]; exact hant)
  | @seamUp₂ τ a b b' m₁ m₂ _ hb hper hant ih =>
    exact Guarded2.seamInner ih (stretchN_seam L₂ b b' hb n₂ τ hper hant)
  | @seamDown₂ τ a b b' m₁ m₂ _ hb hper hant ih =>
    exact Guarded2.seamInner ih (stretchN_seam L₂ b' b hb n₂ τ hper hant).symm
  | forward₁ _ hc hcl ih => exact Guarded2.outerForward ih (hc.perp hperp n₂ hcl.safe)
  | backward₁ _ hc hcl ih => exact Guarded2.outerBackward ih (hc.perp hperp n₂ hcl.safe)
  | forward₂ _ hc hcl ih => exact Guarded2.innerForward ih hc (Safe.inserted_forward_perp hperp hP n₂ hc hcl)
  | backward₂ _ hc hcl ih => exact Guarded2.innerBackward ih hc (Safe.inserted_backward_perp hperp hP n₂ hc hcl)

/-! ### Certificates -/

/-- A certificate on a region below the seam is a certificate of the stretched state. -/
theorem HighwayCert.stretchN_low {L : Leveling} {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State}
    (c : HighwayCert Q w R τ) (hQ : 0 < Q) (s : Int) (n : Nat) (hside : ∀ z, R z → L.lev z < s) :
    HighwayCert Q w R (stretchN L s n τ) :=
  c.agree (agree_stretchN_low n (c.path 0 hQ) hside)

/-- A certificate on a region at or above the seam gives a certificate of the stretched state on
the region moved by `n u`. -/
theorem HighwayCert.stretchN_high {L : Leveling} {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State}
    (c : HighwayCert Q w R τ) (hQ : 0 < Q) (s : Int) (n : Nat) (hside : ∀ z, R z → s ≤ L.lev z) :
    HighwayCert Q w (fun z => R (z - Cell.nsmul n L.u)) (stretchN L s n τ) :=
  (c.shift (Cell.nsmul n L.u)).agree (agree_stretchN_high n (c.path 0 hQ) hside)

/-! ### The Insertion Theorem with the visited cells (Theorem 3.6, all three parts) -/

/-! ### Two stretches: the highway (Theorem 3.8 (2)) -/

/-- A certificate of the doubly stretched `τ` puts the doubly stretched run on the highway. -/
theorem insertion2_highway {L₁ L₂ : Leveling} {P : Nat} (hP : 0 < P) (n₁ : Nat) {n₂ : Nat} {σ : State}
    {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂)
    {Q : Nat} {w : Cell} {R : Cell → Prop} (hQ : 0 < Q)
    (c : HighwayCert Q w R (stretchN L₁ a n₁ (stretchN L₂ b n₂ τ))) :
    ∃ K, ∀ j, (run (K + j + Q) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))).pos
        = (run (K + j) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))).pos + w := by
  obtain ⟨k, _, e2⟩ := insertion2 hP n₁ h
  refine ⟨k + P * n₁ * m₁ + P * n₂ * m₂, fun j => ?_⟩
  have key := c.highway hQ j
  rw [← e2, ← run_add, ← run_add, ← Nat.add_assoc] at key
  exact key

/-- Perpendicular stretches: a certificate whose region lies on one side of each seam gives a
certificate of the doubly stretched state. -/
theorem HighwayCert.stretch2_perp {L₁ L₂ : Leveling} (hperp : Perp L₁ L₂) {Q : Nat} {w : Cell}
    {R : Cell → Prop} {τ : State} (c : HighwayCert Q w R τ) (hQ : 0 < Q) (a b : Int) (n₁ n₂ : Nat)
    (h₁ : (∀ z, R z → L₁.lev z < a) ∨ (∀ z, R z → a ≤ L₁.lev z))
    (h₂ : (∀ z, R z → L₂.lev z < b) ∨ (∀ z, R z → b ≤ L₂.lev z)) :
    ∃ R', HighwayCert Q w R' (stretchN L₁ a n₁ (stretchN L₂ b n₂ τ)) := by
  rcases h₂ with h₂ | h₂
  · have c₂ := c.stretchN_low hQ b n₂ h₂
    rcases h₁ with h₁ | h₁
    · exact ⟨_, c₂.stretchN_low hQ a n₁ h₁⟩
    · exact ⟨_, c₂.stretchN_high hQ a n₁ h₁⟩
  · have c₂ := c.stretchN_high hQ b n₂ h₂
    rcases h₁ with h₁ | h₁
    · exact ⟨_, c₂.stretchN_low hQ a n₁ (fun z hz => by
        have := h₁ _ hz
        rw [hperp.lev₁_sub_nsmul] at this
        exact this)⟩
    · exact ⟨_, c₂.stretchN_high hQ a n₁ (fun z hz => by
        have := h₁ _ hz
        rw [hperp.lev₁_sub_nsmul] at this
        exact this)⟩

/-! ### The cells of the ant from a later time on -/

/-! ### The members of a family are the stretched states -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {L₁ L₂ : Leveling} (hperp : Perp L₁ L₂) {P : Nat} (hP : 0 < P)
    (n₁ n₂ : Nat) {σ : State} {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂)
    {Q : Nat} {w : Cell} {R : Cell → Prop} (hQ : 0 < Q) (c : HighwayCert Q w R τ)
    (h₁ : (∀ z, R z → L₁.lev z < a) ∨ (∀ z, R z → a ≤ L₁.lev z))
    (h₂ : (∀ z, R z → L₂.lev z < b) ∨ (∀ z, R z → b ≤ L₂.lev z)) :
    ∃ K, ∀ j, (run (K + j + Q) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))).pos
        = (run (K + j) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))).pos + w := by
  obtain ⟨R', c'⟩ := c.stretch2_perp hperp hQ a b n₁ n₂ h₁ h₂
  exact insertion2_highway hP n₁ (h.guarded2 hperp hP n₂) hQ c'
