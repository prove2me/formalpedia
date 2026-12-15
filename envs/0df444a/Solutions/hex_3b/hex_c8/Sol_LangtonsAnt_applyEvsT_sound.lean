-- Prove2me | solution 1 for LangtonsAnt.applyEvsT_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:24.109294+00:00
-- url     : https://prove2.me/submissions/8852dc84-94ec-4cdb-9129-fd21a1848864

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
import Theorems.hex_98.hex_c0.Thm_LangtonsAnt_crossBwdChk_sound
import Theorems.hex_23.hex_f6.Thm_LangtonsAnt_crossFwdChk_sound
import Theorems.hex_a2.hex_ce.Thm_LangtonsAnt_seamChk_down
import Theorems.hex_23.hex_76.Thm_LangtonsAnt_seamChk_up

open LangtonsAnt in
theorem solution {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {n : Nat} {σ : State}
    {s₀ : Int} {k : Nat} :
    ∀ (evs : List Ev) (s s' : Int) (x m : Nat) (V : Cell → Prop),
      applyEvsT d b evs s = some (s', x) → GuardedT d.lvl P n σ s₀ k τ s m V →
      GuardedT d.lvl P n σ s₀ k τ s' (m + x) (fun z => V z ∨ (0 < x ∧ CrossCells d n τ z))
| [], s, s', x, m, V, h, hg => by
    have e := Option.some.inj h
    have e1 : s = s' := congrArg Prod.fst e
    have e2 : 0 = x := congrArg Prod.snd e
    rw [← e1, ← e2]
    exact GuardedT.weaken hg (fun _ hz => Or.inl hz)
  | Ev.seam _ t :: rest, s, s', x, m, V, h, hg => by
    unfold applyEvsT at h
    by_cases hc : seamChk d b s t = true
    · rw [if_pos hc] at h
      apply solution hb rest t s' x m V h
      by_cases hs : s ≤ t
      · obtain ⟨hper, hant⟩ := seamChk_up hb hs hc
        exact GuardedT.seamUp hg hs hper hant
      · obtain ⟨hper, hant⟩ := seamChk_down hb hs hc
        exact GuardedT.seamDown hg (by omega) hper hant
    · rw [if_neg hc] at h
      exact absurd h (by simp)
  | Ev.fwd _ t :: rest, s, s', x, m, V, h, hg => by
    unfold applyEvsT at h
    by_cases hc : crossFwdChk d b t s = true
    · rw [if_pos hc] at h
      cases hr : applyEvsT d b rest t with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some r =>
        obtain ⟨s1, x1⟩ := r
        rw [hr] at h
        dsimp only at h
        have e := Option.some.inj h
        have e1 : s1 = s' := congrArg Prod.fst e
        have e2 : x1 + 1 = x := congrArg Prod.snd e
        have ih := solution hb rest t s1 x1 (m + 1) _ hr
          (GuardedT.forward hg (crossFwdChk_sound hb hc))
        have em : m + 1 + x1 = m + x := by omega
        rw [em, e1] at ih
        exact GuardedT.weaken ih (fun z hz => by
          rcases hz with (hz | ⟨j, i, hj, hi, ez⟩) | ⟨_, hz⟩
          · exact Or.inl hz
          · exact Or.inr ⟨by omega, j, i, by omega, hi, ez⟩
          · exact Or.inr ⟨by omega, hz⟩)
    · rw [if_neg hc] at h
      exact absurd h (by simp)
  | Ev.bwd _ t :: rest, s, s', x, m, V, h, hg => by
    unfold applyEvsT at h
    by_cases hc : crossBwdChk d b s t = true
    · rw [if_pos hc] at h
      cases hr : applyEvsT d b rest t with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some r =>
        obtain ⟨s1, x1⟩ := r
        rw [hr] at h
        dsimp only at h
        have e := Option.some.inj h
        have e1 : s1 = s' := congrArg Prod.fst e
        have e2 : x1 + 1 = x := congrArg Prod.snd e
        have ih := solution hb rest t s1 x1 (m + 1) _ hr
          (GuardedT.backward hg (crossBwdChk_sound hb hc))
        have em : m + 1 + x1 = m + x := by omega
        rw [em, e1] at ih
        exact GuardedT.weaken ih (fun z hz => by
          rcases hz with (hz | ⟨j, i, hj, hi, ez⟩) | ⟨_, hz⟩
          · exact Or.inl hz
          · exact Or.inr ⟨by omega, n - j, i, by omega, hi, ez⟩
          · exact Or.inr ⟨by omega, hz⟩)
    · rw [if_neg hc] at h
      exact absurd h (by simp)
