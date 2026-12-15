-- Prove2me | solution 1 for LangtonsAnt.check2_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:20.384096+00:00
-- url     : https://prove2.me/submissions/50313883-8705-49e2-b644-2d18f21ca8bc

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_02.hex_e0.Thm_LangtonsAnt_Clear_safeStep
import Theorems.hex_96.hex_27.Thm_LangtonsAnt_GuardedPar_le
import Theorems.hex_3e.hex_dc.Thm_LangtonsAnt_aboveChk_sound
import Theorems.hex_5e.hex_f8.Thm_LangtonsAnt_applyEvsPar_sound
import Theorems.hex_8e.hex_2d.Thm_LangtonsAnt_applyEvsPerp_sound
import Theorems.hex_57.hex_14.Thm_LangtonsAnt_belowChk_sound
import Theorems.hex_ca.hex_80.Thm_LangtonsAnt_certChk_sound
import Theorems.hex_b0.hex_fc.Thm_LangtonsAnt_clearChk_sound
import Theorems.hex_29.hex_e2.Thm_LangtonsAnt_crun_fst
import Theorems.hex_43.hex_21.Thm_LangtonsAnt_fill_white_par
import Theorems.hex_a6.hex_cf.Thm_LangtonsAnt_fill_white_perp
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_80.hex_29.Thm_LangtonsAnt_insertion_par_highway
import Theorems.hex_01.hex_de.Thm_LangtonsAnt_insertion_perp_highway
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_6e.hex_64.Thm_LangtonsAnt_perp_of_dot
import Theorems.hex_c8.hex_f1.Thm_LangtonsAnt_stretch2_black_iff
import Theorems.hex_5f.hex_59.Thm_LangtonsAnt_stretchN_dir
import Theorems.hex_10.hex_75.Thm_LangtonsAnt_stretchN_pos_low

/-
A checker for guards (`proofs/langtons_ant/two_black_cells.md`, Section 4).

The guard program `proofs/langtons_ant/scripts/langton_guard.c` finds, for a base state and one or two stretches, a
guard in the sense of `Stretch.lean`, and can print it: the rules, with their seams, and the
block of the final certificate. This file defines a function that reads such a list and tests
every hypothesis of every rule, and proves: if the function returns `true`, every member of the
family reaches the highway. So the C program does not have to be trusted; what it prints is
checked.

The checker computes with a finite set of black cells (`Std.HashSet`). All statements "for all
cells of a level" are reduced to statements about the black cells of two states: if the black
cells of a level have black translates, and the black cells of the translated level come from
black cells, the two levels agree everywhere.
-/
import Std.Data.HashSet

namespace LangtonsAnt

/-! ### The computable ant -/

/-! ### Drifts -/

-- the proofs below never need the value of `P`; this keeps the elaborator from unfolding 104 steps

/-! ### Comparing two colorings on all cells -/

/-! ### A block, as the checker sees it -/

/-! ### The tests of the rules -/

/-! ### The certificate -/

/-! ### One stretch -/

/-! ### Families -/

/-! ### No stretch: a single state -/

/-! ### Two stretches -/

theorem GuardedPerp.block {L₁ L₂ : Leveling} {Q : Nat} {σ : State} {s₁ s₂ : Int} {τ : State} {a b : Int}
    {m₁ m₂ : Nat} (hg : GuardedPerp L₁ L₂ Q σ s₁ s₂ τ a b m₁ m₂) (h1 : Clear L₁ a Q τ) (h2 : Clear L₂ b Q τ) :
    GuardedPerp L₁ L₂ Q σ s₁ s₂ (run Q τ) a b m₁ m₂ := by
  have key : ∀ k, k ≤ Q → GuardedPerp L₁ L₂ Q σ s₁ s₂ (run k τ) a b m₁ m₂ := by
    intro k
    induction k with
    | zero => intro _; exact hg
    | succ k ih =>
      intro hk
      rw [run_succ']
      exact GuardedPerp.step (ih (by omega)) (h1.safeStep k (by omega)) (h2.safeStep k (by omega))
  exact key Q (Nat.le_refl Q)

theorem GuardedPar.block {L : Leveling} {Q : Nat} {σ : State} {s₁ s₂ : Int} {τ : State} {a b : Int}
    {m₁ m₂ : Nat} (hg : GuardedPar L Q σ s₁ s₂ τ a b m₁ m₂) (h1 : Clear L a Q τ) (h2 : Clear L b Q τ) :
    GuardedPar L Q σ s₁ s₂ (run Q τ) a b m₁ m₂ := by
  have key : ∀ k, k ≤ Q → GuardedPar L Q σ s₁ s₂ (run k τ) a b m₁ m₂ := by
    intro k
    induction k with
    | zero => intro _; exact hg
    | succ k ih =>
      intro hk
      rw [run_succ']
      exact GuardedPar.step (ih (by omega)) (h1.safeStep k (by omega)) (h2.safeStep k (by omega))
  exact key Q (Nat.le_refl Q)

theorem finish2_sound {d1 d2 w : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {a bb : Int}
    (h : finish2 d1 d2 w b a bb = true) :
    ∃ r : Strip, HighwayCert P w.vec (fun z => inStrip w r z = true) τ ∧
      ((∀ z, inStrip w r z = true → d1.lvl.lev z < a) ∨ (∀ z, inStrip w r z = true → a ≤ d1.lvl.lev z)) ∧
      ((∀ z, inStrip w r z = true → d2.lvl.lev z < bb) ∨ (∀ z, inStrip w r z = true → bb ≤ d2.lvl.lev z)) := by
  unfold finish2 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨stripOf w b.ps, certChk_sound hb h1, ?_, ?_⟩
  · rcases h2 with h2 | h2
    · exact Or.inl (belowChk_sound h2)
    · exact Or.inr (aboveChk_sound h2)
  · rcases h3 with h3 | h3
    · exact Or.inl (belowChk_sound h3)
    · exact Or.inr (aboveChk_sound h3)

theorem loopPerp_sound (d1 d2 w : Drift) (final : Nat) {σ : State} {s₁ s₂ : Int} :
    ∀ (fuel B : Nat) (c : CSt) (a bb : Int) (evs : List (Nat × Ev)),
      loopPerp d1 d2 w final fuel B c a bb evs = true →
      (∃ m₁ m₂, GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ c.abs a bb m₁ m₂) → GoalPerp d1 d2 w σ s₁ s₂
  | 0, _, _, _, _, _, h, _ => by simp [loopPerp] at h
  | fuel + 1, B, c, a, bb, evs, h, hg => by
    have hb := mkBlock_ok c
    unfold loopPerp at h
    by_cases hB : B = final
    · rw [if_pos hB] at h
      cases hm : applyEvsPerp d1 d2 (mkBlock c) (eventsOf B evs).1 a bb with
      | none => simp [hm] at h
      | some t =>
        simp only [hm] at h
        obtain ⟨m₁, m₂, hg'⟩ := applyEvsPerp_sound hb _ a bb t.1 t.2 hm hg
        obtain ⟨r, hcert, hs1, hs2⟩ := finish2_sound hb h
        exact ⟨c.abs, t.1, t.2, m₁, m₂, r, hg', hcert, hs1, hs2⟩
    · rw [if_neg hB] at h
      by_cases hE : (eventsOf B evs).1.isEmpty = true
      · rw [if_pos hE] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨m₁, m₂, hg⟩ := hg
        have hc1 : Clear d1.lvl a P c.abs := clearChk_sound hb h.1.1
        have hc2 : Clear d2.lvl bb P c.abs := clearChk_sound hb h.1.2
        have hg' : GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ (crun P c).1.abs a bb m₁ m₂ := by
          rw [crun_fst]; exact hg.block hc1 hc2
        exact loopPerp_sound d1 d2 w final fuel (B + 1) _ a bb _ h.2 ⟨m₁, m₂, hg'⟩
      · rw [if_neg hE] at h
        cases hm : applyEvsPerp d1 d2 (mkBlock c) (eventsOf B evs).1 a bb with
        | none => simp [hm] at h
        | some t =>
          simp only [hm, Bool.and_eq_true] at h
          obtain ⟨m₁, m₂, hg'⟩ := applyEvsPerp_sound hb _ a bb t.1 t.2 hm hg
          have hc1 : Clear d1.lvl t.1 P c.abs := clearChk_sound hb h.1.1
          have hc2 : Clear d2.lvl t.2 P c.abs := clearChk_sound hb h.1.2
          have hg'' : GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ (mkBlock c).c'.abs t.1 t.2 m₁ m₂ := by
            rw [hb.stop]; exact hg'.block hc1 hc2
          exact loopPerp_sound d1 d2 w final fuel (B + 1) _ t.1 t.2 _ h.2 ⟨m₁, m₂, hg''⟩

theorem loopPar_sound (d w : Drift) (final : Nat) {σ : State} {s₁ s₂ : Int} :
    ∀ (fuel B : Nat) (c : CSt) (a bb : Int) (evs : List (Nat × Ev)),
      loopPar d w final fuel B c a bb evs = true →
      (∃ m₁ m₂, GuardedPar d.lvl P σ s₁ s₂ c.abs a bb m₁ m₂) → GoalPar d w σ s₁ s₂
  | 0, _, _, _, _, _, h, _ => by simp [loopPar] at h
  | fuel + 1, B, c, a, bb, evs, h, hg => by
    have hb := mkBlock_ok c
    unfold loopPar at h
    by_cases hB : B = final
    · rw [if_pos hB] at h
      cases hm : applyEvsPar d (mkBlock c) (eventsOf B evs).1 a bb with
      | none => simp [hm] at h
      | some t =>
        simp only [hm] at h
        obtain ⟨m₁, m₂, hg'⟩ := applyEvsPar_sound hb _ a bb t.1 t.2 hm hg
        obtain ⟨r, hcert, hs1, hs2⟩ := finish2_sound hb h
        exact ⟨c.abs, t.1, t.2, m₁, m₂, r, hg', hcert, hs1, hs2⟩
    · rw [if_neg hB] at h
      by_cases hE : (eventsOf B evs).1.isEmpty = true
      · rw [if_pos hE] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨m₁, m₂, hg⟩ := hg
        have hc1 : Clear d.lvl a P c.abs := clearChk_sound hb h.1.1
        have hc2 : Clear d.lvl bb P c.abs := clearChk_sound hb h.1.2
        have hg' : GuardedPar d.lvl P σ s₁ s₂ (crun P c).1.abs a bb m₁ m₂ := by
          rw [crun_fst]; exact hg.block hc1 hc2
        exact loopPar_sound d w final fuel (B + 1) _ a bb _ h.2 ⟨m₁, m₂, hg'⟩
      · rw [if_neg hE] at h
        cases hm : applyEvsPar d (mkBlock c) (eventsOf B evs).1 a bb with
        | none => simp [hm] at h
        | some t =>
          simp only [hm, Bool.and_eq_true] at h
          obtain ⟨m₁, m₂, hg'⟩ := applyEvsPar_sound hb _ a bb t.1 t.2 hm hg
          have hc1 : Clear d.lvl t.1 P c.abs := clearChk_sound hb h.1.1
          have hc2 : Clear d.lvl t.2 P c.abs := clearChk_sound hb h.1.2
          have hg'' : GuardedPar d.lvl P σ s₁ s₂ (mkBlock c).c'.abs t.1 t.2 m₁ m₂ := by
            rw [hb.stop]; exact hg'.block hc1 hc2
          exact loopPar_sound d w final fuel (B + 1) _ t.1 t.2 _ h.2 ⟨m₁, m₂, hg''⟩

theorem member2_eq (d1 : Drift) (s1 : Int) (d2 : Drift) (s2 : Int) (cells : List Cell) (n1 n2 : Nat)
    (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hw2 : ∀ z, z ∈ cells → ¬ (s2 - 4 ≤ d2.lev z ∧ d2.lev z < s2))
    (hfill : ∀ y, s1 - 4 ≤ d1.lvl.lev y → d1.lvl.lev y < s1 → (stretchN d2.lvl s2 n2 (ofCells cells)).col y = false) :
    stretchN d1.lvl s1 n1 (stretchN d2.lvl s2 n2 (ofCells cells)) = member2 d1 s1 d2 s2 cells n1 n2 := by
  have hwhite2 : ∀ z, s2 - 4 ≤ d2.lvl.lev z → d2.lvl.lev z < s2 → (ofCells cells).col z = false := by
    intro z h1 h2
    show decide (z ∈ cells) = false
    exact decide_eq_false (fun hz => hw2 z hz ⟨h1, h2⟩)
  have hpos2 : (stretchN d2.lvl s2 n2 (ofCells cells)).pos = ⟨0, 0⟩ := by
    rw [stretchN_pos_low d2.lvl s2 n2 (ofCells cells) (by
      show d2.lev ⟨0, 0⟩ < s2
      simp [Drift.lev]; exact hs2)]
    rfl
  apply State.ext
  · funext y
    rw [Bool.eq_iff_iff, stretch2_black_iff d1.lvl d2.lvl s1 s2 n1 n2 (ofCells cells) hwhite2 hfill y]
    show (∃ z, decide (z ∈ cells) = true ∧ moveCell d1.lvl s1 n1 (moveCell d2.lvl s2 n2 z) = y) ↔
      decide (y ∈ cells.map (fun z => moveCell d1.lvl s1 n1 (moveCell d2.lvl s2 n2 z))) = true
    rw [decide_eq_true_iff, List.mem_map]
    constructor
    · rintro ⟨z, hz, e⟩
      exact ⟨z, of_decide_eq_true hz, e⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, decide_eq_true hz, e⟩
  · show (stretchN d1.lvl s1 n1 (stretchN d2.lvl s2 n2 (ofCells cells))).pos = ⟨0, 0⟩
    rw [stretchN_pos_low d1.lvl s1 n1 _ (by
      rw [hpos2]
      show d1.lev ⟨0, 0⟩ < s1
      simp [Drift.lev]; exact hs1), hpos2]
  · show (stretchN d1.lvl s1 n1 (stretchN d2.lvl s2 n2 (ofCells cells))).dir = Dir.N
    rw [stretchN_dir, stretchN_dir]
    rfl

end LangtonsAnt

open LangtonsAnt in
theorem solution {d1 : Drift} {lo1 : Int} {d2 : Drift} {lo2 : Int} {cells : List Cell} {w : Drift}
    {final : Nat} {evs : List (Nat × Ev)} (h : check2 d1 lo1 d2 lo2 cells w final evs = true) (n1 n2 : Nat) :
    ReachesHighway w (member2 d1 (lo1 + 4) d2 (lo2 + 4) cells n1 n2) := by
  unfold check2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hlo1 : 1 ≤ lo1 := of_decide_eq_true h1
  have hlo2 : 1 ≤ lo2 := of_decide_eq_true h2
  have hw1 : ∀ z, z ∈ cells → ¬ (lo1 + 4 - 4 ≤ d1.lev z ∧ d1.lev z < lo1 + 4) := by
    intro z hz hc
    rw [List.all_eq_true] at h3
    have := h3 z hz
    have e : lo1 + 4 - 4 = lo1 := by omega
    rw [e] at hc
    simp [hc] at this
  have hw2 : ∀ z, z ∈ cells → ¬ (lo2 + 4 - 4 ≤ d2.lev z ∧ d2.lev z < lo2 + 4) := by
    intro z hz hc
    rw [List.all_eq_true] at h4
    have := h4 z hz
    have e : lo2 + 4 - 4 = lo2 := by omega
    rw [e] at hc
    simp [hc] at this
  have hwhite1 : ∀ z, lo1 + 4 - 4 ≤ d1.lvl.lev z → d1.lvl.lev z < lo1 + 4 → (ofCells cells).col z = false := by
    intro z a1 a2
    show decide (z ∈ cells) = false
    exact decide_eq_false (fun hz => hw1 z hz ⟨a1, a2⟩)
  have hwhite2 : ∀ z, lo2 + 4 - 4 ≤ d2.lvl.lev z → d2.lvl.lev z < lo2 + 4 → (ofCells cells).col z = false := by
    intro z a1 a2
    show decide (z ∈ cells) = false
    exact decide_eq_false (fun hz => hw2 z hz ⟨a1, a2⟩)
  by_cases hd : d1 = d2
  · subst hd
    rw [if_pos rfl, Bool.and_eq_true] at h5
    have hle : lo1 ≤ lo2 := of_decide_eq_true h5.1
    rw [← member2_eq d1 (lo1 + 4) d1 (lo2 + 4) cells n1 n2 (by omega) (by omega) hw2
      (fill_white_par (by omega) n2 (ofCells cells) hwhite1)]
    obtain ⟨τ, a, bb, m₁, m₂, r, hg, hcert, hs1, hs2⟩ :=
      loopPar_sound d1 w final (σ := (initC cells).abs) (s₁ := lo1 + 4) (s₂ := lo2 + 4) (final + 1) 0 (initC cells)
        (lo1 + 4) (lo2 + 4) evs h5.2 ⟨0, 0, GuardedPar.start (by omega)⟩
    rw [initC_abs] at hg
    have hab : a ≤ bb := hg.le P_pos
    have hside : (∀ z, inStrip w r z = true → d1.lvl.lev z < a) ∨
        (∀ z, inStrip w r z = true → a ≤ d1.lvl.lev z ∧ d1.lvl.lev z < bb) ∨
        (∀ z, inStrip w r z = true → bb ≤ d1.lvl.lev z) := by
      rcases hs1 with hs1 | hs1
      · exact Or.inl hs1
      · rcases hs2 with hs2 | hs2
        · exact Or.inr (Or.inl (fun z hz => ⟨hs1 z hz, hs2 z hz⟩))
        · exact Or.inr (Or.inr hs2)
    exact insertion_par_highway P_pos n1 n2 hg P_pos hcert hside
  · rw [if_neg hd, Bool.and_eq_true] at h5
    have hperp : Perp d1.lvl d2.lvl := perp_of_dot (of_decide_eq_true h5.1)
    rw [← member2_eq d1 (lo1 + 4) d2 (lo2 + 4) cells n1 n2 (by omega) (by omega) hw2
      (fill_white_perp hperp (lo1 + 4) (lo2 + 4) n2 (ofCells cells) hwhite2 hwhite1)]
    obtain ⟨τ, a, bb, m₁, m₂, r, hg, hcert, hs1, hs2⟩ :=
      loopPerp_sound d1 d2 w final (σ := (initC cells).abs) (s₁ := lo1 + 4) (s₂ := lo2 + 4) (final + 1) 0
        (initC cells) (lo1 + 4) (lo2 + 4) evs h5.2 ⟨0, 0, GuardedPerp.start⟩
    rw [initC_abs] at hg
    exact insertion_perp_highway hperp P_pos n1 n2 hg P_pos hcert hs1 hs2
