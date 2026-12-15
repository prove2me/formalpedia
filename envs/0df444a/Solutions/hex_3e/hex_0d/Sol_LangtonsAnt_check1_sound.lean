-- Prove2me | solution 1 for LangtonsAnt.check1_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:19.874795+00:00
-- url     : https://prove2.me/submissions/3eea0636-36bd-4bb4-9ead-e3e4a54aede0

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_3e.hex_dc.Thm_LangtonsAnt_aboveChk_sound
import Theorems.hex_57.hex_14.Thm_LangtonsAnt_belowChk_sound
import Theorems.hex_ca.hex_80.Thm_LangtonsAnt_certChk_sound
import Theorems.hex_b0.hex_fc.Thm_LangtonsAnt_clearChk_sound
import Theorems.hex_98.hex_c0.Thm_LangtonsAnt_crossBwdChk_sound
import Theorems.hex_23.hex_f6.Thm_LangtonsAnt_crossFwdChk_sound
import Theorems.hex_29.hex_e2.Thm_LangtonsAnt_crun_fst
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_bc.hex_8d.Thm_LangtonsAnt_insertion_highway_high
import Theorems.hex_3f.hex_75.Thm_LangtonsAnt_insertion_highway_low
import Theorems.hex_b1.hex_80.Thm_LangtonsAnt_member1_eq
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_a2.hex_ce.Thm_LangtonsAnt_seamChk_down
import Theorems.hex_23.hex_76.Thm_LangtonsAnt_seamChk_up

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

theorem applyEvs1_sound {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {σ : State} {s₀ : Int} :
    ∀ (evs : List Ev) (s s' : Int), applyEvs1 d b evs s = some s' →
      (∃ m, Guarded d.lvl P σ s₀ τ s m) → ∃ m, Guarded d.lvl P σ s₀ τ s' m
  | [], s, s', h, hg => by
    have e : s = s' := by simpa [applyEvs1] using h
    rw [← e]; exact hg
  | Ev.seam _ t :: rest, s, s', h, ⟨m, hg⟩ => by
    by_cases hc : seamChk d b s t = true
    · have h' : applyEvs1 d b rest t = some s' := by simpa [applyEvs1, hc] using h
      apply applyEvs1_sound hb rest t s' h'
      by_cases hs : s ≤ t
      · obtain ⟨hper, hant⟩ := seamChk_up hb hs hc
        exact ⟨m, Guarded.seamUp hg hs hper hant⟩
      · obtain ⟨hper, hant⟩ := seamChk_down hb hs hc
        exact ⟨m, Guarded.seamDown hg (by omega) hper hant⟩
    · simp [applyEvs1, hc] at h
  | Ev.fwd _ t :: rest, s, s', h, ⟨m, hg⟩ => by
    by_cases hc : crossFwdChk d b t s = true
    · have h' : applyEvs1 d b rest t = some s' := by simpa [applyEvs1, hc] using h
      exact applyEvs1_sound hb rest t s' h' ⟨m + 1, Guarded.forward hg (crossFwdChk_sound hb hc)⟩
    · simp [applyEvs1, hc] at h
  | Ev.bwd _ t :: rest, s, s', h, ⟨m, hg⟩ => by
    by_cases hc : crossBwdChk d b s t = true
    · have h' : applyEvs1 d b rest t = some s' := by simpa [applyEvs1, hc] using h
      exact applyEvs1_sound hb rest t s' h' ⟨m + 1, Guarded.backward hg (crossBwdChk_sound hb hc)⟩
    · simp [applyEvs1, hc] at h

/-- The 104 steps of a block are steps of the guard, if the ant keeps clear of the seam. -/
theorem Guarded.block {L : Leveling} {Q : Nat} {σ : State} {s₀ : Int} {τ : State} {s : Int} {m : Nat}
    (hg : Guarded L Q σ s₀ τ s m) (hc : Clear L s Q τ) : Guarded L Q σ s₀ (run Q τ) s m := by
  have key : ∀ k, k ≤ Q → Guarded L Q σ s₀ (run k τ) s m := by
    intro k
    induction k with
    | zero => intro _; exact hg
    | succ k ih =>
      intro hk
      rw [run_succ']
      rcases hc with hc | hc
      · have h2 := hc (k + 1) hk
        rw [run_succ'] at h2
        exact Guarded.low (ih (by omega)) (hc k (by omega)) (by omega)
      · have h2 := hc (k + 1) hk
        rw [run_succ'] at h2
        exact Guarded.high (ih (by omega)) (hc k (by omega)) h2
  exact key Q (Nat.le_refl Q)

theorem loop1_sound (d w : Drift) (final : Nat) {σ : State} {s₀ : Int} :
    ∀ (fuel B : Nat) (c : CSt) (s : Int) (evs : List (Nat × Ev)),
      loop1 d w final fuel B c s evs = true → (∃ m, Guarded d.lvl P σ s₀ c.abs s m) → Goal1 d w σ s₀
  | 0, _, _, _, _, h, _ => by simp [loop1] at h
  | fuel + 1, B, c, s, evs, h, hg => by
    have hb := mkBlock_ok c
    unfold loop1 at h
    by_cases hB : B = final
    · rw [if_pos hB] at h
      cases hm : applyEvs1 d (mkBlock c) (eventsOf B evs).1 s with
      | none => simp [hm] at h
      | some s' =>
        simp only [hm, Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨m', hg'⟩ := applyEvs1_sound hb _ s s' hm hg
        refine ⟨c.abs, s', m', stripOf w (mkBlock c).ps, hg', certChk_sound hb h.1, ?_⟩
        rcases h.2 with h2 | h2
        · exact Or.inl (belowChk_sound h2)
        · exact Or.inr (aboveChk_sound h2)
    · rw [if_neg hB] at h
      by_cases hE : (eventsOf B evs).1.isEmpty = true
      · rw [if_pos hE] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨m, hg⟩ := hg
        have hc : Clear d.lvl s P c.abs := clearChk_sound hb h.1
        have hg' : Guarded d.lvl P σ s₀ (crun P c).1.abs s m := by
          rw [crun_fst]; exact hg.block hc
        exact loop1_sound d w final fuel (B + 1) _ s _ h.2 ⟨m, hg'⟩
      · rw [if_neg hE] at h
        cases hm : applyEvs1 d (mkBlock c) (eventsOf B evs).1 s with
        | none => simp [hm] at h
        | some s' =>
          simp only [hm, Bool.and_eq_true] at h
          obtain ⟨m', hg'⟩ := applyEvs1_sound hb _ s s' hm hg
          have hc : Clear d.lvl s' P c.abs := clearChk_sound hb h.1
          have hg'' : Guarded d.lvl P σ s₀ (mkBlock c).c'.abs s' m' := by
            rw [hb.stop]; exact hg'.block hc
          exact loop1_sound d w final fuel (B + 1) _ s' _ h.2 ⟨m', hg''⟩

/-! ### Families -/

/-! ### No stretch: a single state -/

/-! ### Two stretches -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {d : Drift} {lo : Int} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × Ev)} (h : check1 d lo cells w final evs = true) (n : Nat) :
    ReachesHighway w (member1 d (lo + 4) cells n) := by
  unfold check1 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hlo : 1 ≤ lo := of_decide_eq_true h1
  have hw : ∀ z, z ∈ cells → ¬ (lo + 4 - 4 ≤ d.lev z ∧ d.lev z < lo + 4) := by
    intro z hz hc
    rw [List.all_eq_true] at h2
    have := h2 z hz
    have e : lo + 4 - 4 = lo := by omega
    rw [e] at hc
    simp [hc] at this
  rw [← member1_eq d (lo + 4) cells n (by omega) hw]
  obtain ⟨τ, s', m, r, hg, hcert, hside⟩ :=
    loop1_sound d w final (σ := (initC cells).abs) (s₀ := lo + 4) (final + 1) 0 (initC cells) (lo + 4) evs h3
      ⟨0, Guarded.start⟩
  rw [initC_abs] at hg
  rcases hside with hside | hside
  · exact insertion_highway_low P_pos n hg P w.vec _ P_pos hcert.closed hcert.path hcert.dir hcert.pos
      hcert.col hside
  · exact insertion_highway_high P_pos n hg P w.vec _ P_pos hcert.closed hcert.path hcert.dir hcert.pos
      hcert.col hside
