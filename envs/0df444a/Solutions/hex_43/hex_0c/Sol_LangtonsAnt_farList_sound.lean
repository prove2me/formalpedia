-- Prove2me | solution 1 for LangtonsAnt.farList_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:20.881369+00:00
-- url     : https://prove2.me/submissions/64264513-eb60-4e7b-9a5d-2c787864dcea

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
import Theorems.hex_9b.hex_6d.Thm_LangtonsAnt_GuardedT_blockT
import Theorems.hex_31.hex_fa.Thm_LangtonsAnt_GuardedT_steps_high
import Theorems.hex_7a.hex_6e.Thm_LangtonsAnt_GuardedT_steps_low
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_c4.hex_d0.Thm_LangtonsAnt_HighwayCert_pos_stretchN_high
import Theorems.hex_4d.hex_e9.Thm_LangtonsAnt_HighwayCert_pos_stretchN_low
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_3b.hex_c8.Thm_LangtonsAnt_applyEvsT_sound
import Theorems.hex_b0.hex_fc.Thm_LangtonsAnt_clearChk_sound
import Theorems.hex_29.hex_e2.Thm_LangtonsAnt_crun_fst
import Theorems.hex_97.hex_c0.Thm_LangtonsAnt_crun_snd
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_0b.hex_cf.Thm_LangtonsAnt_insertionT_from
import Theorems.hex_b2.hex_d0.Thm_LangtonsAnt_loopV_sound
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_34.hex_fc.Thm_LangtonsAnt_period_iter
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

/-
The cells that the ant of a one-cell grid visits (`proofs/langtons_ant/two_black_cells.md`, Sections 4.1, 5
and 6.2), computed and proved in Lean.

* A *near* first cell `z1` is a single state. `nearData` runs it, finds its highway, and lists
  the cells of the ant from the time `t1` to `EXTRA` periods after the certificate, and the cells
  of the next period; a cell that the ant visits later is one of the latter, moved by a number of
  periods of the final highway. `nearCore` settles the two-cell states that arise: single states
  and families with one parameter (`nearCore_sound`).
* A *far* first cell is a member of a one-cell family: the base cell `z`, moved by `n` periods of
  the first highway. `farList` reads a guard of the family, tests it as `check1` does, and lists
  the cells of the ant of **every** member from the time `tmin + 104 n m₀` on, in the form of
  formula (4.1): cells that stay (`lo`), cells that move with the first cell (`hi`), cells of
  crossing blocks, which occur with `0, …, n` periods added (`cs`), and the cells of a period of
  the final highway (`qs`). `farList_sound` is formula (4.1). `farCore` settles the families of
  two-cell states that arise (`farCore_sound`).
-/

namespace LangtonsAnt

/-! ### Near first cells -/

/-! ### The rules of a block, with times and cells -/

/-! ### The part of a guard before the time `tmin` -/

theorem loopPre_sound {d : Drift} {n : Nat} {σ : State} {s₀ : Int} :
    ∀ (cnt B : Nat) (c : CSt) (s : Int) (m : Nat) (evs : List (Nat × Ev)) (k : Nat)
      (c' : CSt) (s' : Int) (m' : Nat) (evs' : List (Nat × Ev)),
      loopPre d cnt B c s m evs = some (c', s', m', evs') →
      (∃ V, GuardedT d.lvl P n σ s₀ k c.abs s m V) →
      ∃ V, GuardedT d.lvl P n σ s₀ (k + P * cnt) c'.abs s' m' V
  | 0, _, c, s, m, evs, k, c', s', m', evs', h, hg => by
    have e := Option.some.inj h
    have e1 : c = c' := congrArg Prod.fst e
    have e2 : s = s' := congrArg (fun p => p.2.1) e
    have e3 : m = m' := congrArg (fun p => p.2.2.1) e
    rw [← e1, ← e2, ← e3]
    exact hg
  | cnt + 1, B, c, s, m, evs, k, c', s', m', evs', h, ⟨V, hg⟩ => by
    unfold loopPre at h
    cases he : applyEvsT d (mkBlock c) (eventsOf B evs).1 s with
    | none => rw [he] at h; exact absurd h (by simp)
    | some r =>
      obtain ⟨s1, x⟩ := r
      rw [he] at h
      dsimp only at h
      by_cases hc : clearChk d (mkBlock c).ps (mkBlock c).c'.pos s1 = true
      · rw [if_pos hc] at h
        have hb := mkBlock_ok c
        have hg' := GuardedT.blockT hb hg he hc
        rw [← hb.stop] at hg'
        have key := loopPre_sound cnt (B + 1) (mkBlock c).c' s1 (m + x) (eventsOf B evs).2 (k + P)
          c' s' m' evs' h ⟨_, hg'⟩
        have e : k + P + P * cnt = k + P * (cnt + 1) := by rw [Nat.mul_succ]; omega
        rw [e] at key
        exact key
      · rw [if_neg hc] at h
        exact absurd h (by simp)

/-! ### The part after `tmin`: the cells of the ant -/

theorem DenV.mono {d : Drift} {n : Nat} {lo hi cs lo' hi' cs' : List Cell} {y : Cell}
    (h : DenV d n lo hi cs y) (h1 : ∀ z, z ∈ lo → z ∈ lo') (h2 : ∀ z, z ∈ hi → z ∈ hi')
    (h3 : ∀ z, z ∈ cs → z ∈ cs') : DenV d n lo' hi' cs' y := by
  rcases h with h | ⟨z, hz, e⟩ | ⟨z, hz, j, hj, e⟩
  · exact Or.inl (h1 y h)
  · exact Or.inr (Or.inl ⟨z, h2 z hz, e⟩)
  · exact Or.inr (Or.inr ⟨z, h3 z hz, j, hj, e⟩)

/-! ### The lists of a far family -/

/-- After a certificate, the ant stands on a cell of the next `EXTRA` periods, or on a cell of
the period after them, moved by periods of the highway. -/
theorem after_cert {w : Drift} {R : Cell → Prop} {cF : CSt} (hcert : HighwayCert P w.vec R cF.abs)
    (j : Nat) :
    (run j cF.abs).pos ∈ (crun (P * EXTRA) cF).2 ∨
    ∃ q, q ∈ (crun P (crun (P * EXTRA) cF).1).2 ∧ ∃ m', (run j cF.abs).pos = q + Cell.nsmul m' w.vec := by
  by_cases hlt : j < P * EXTRA
  · left
    rw [crun_snd]
    exact mem_posList _ _ j hlt
  · right
    have hi : (j - P * EXTRA) % P < P := Nat.mod_lt _ P_pos
    have hd : P * ((j - P * EXTRA) / P) + (j - P * EXTRA) % P = j - P * EXTRA := Nat.div_add_mod _ _
    have h' : ∀ j, (run (0 + j + P) cF.abs).pos = (run (0 + j) cF.abs).pos + w.vec := by
      intro j
      rw [Nat.zero_add]
      exact hcert.highway P_pos j
    have key := period_iter h' ((j - P * EXTRA) / P) (P * EXTRA + (j - P * EXTRA) % P)
    have e1 : 0 + (P * EXTRA + (j - P * EXTRA) % P) + P * ((j - P * EXTRA) / P) = j := by omega
    have e2 : 0 + (P * EXTRA + (j - P * EXTRA) % P) = P * EXTRA + (j - P * EXTRA) % P := by omega
    rw [e1, e2] at key
    refine ⟨_, ?_, (j - P * EXTRA) / P, key⟩
    rw [crun_snd, crun_fst]
    have := mem_posList P (run (P * EXTRA) cF.abs) _ hi
    rw [← run_add] at this
    exact this

/-- **Formula (4.1), from the end of the first part on.** `h₀` is the part of the guard before
the cut, `hV` the part after it, with its cells; at the end there is a certificate on one side
of the seam. -/
theorem far_end {d w : Drift} {σ : State} {s₀ : Int} {n k₀ : Nat} {τ₀ : State} {s' : Int} {m₀ : Nat}
    {V₀ : Cell → Prop} (h₀ : GuardedT d.lvl P n σ s₀ k₀ τ₀ s' m₀ V₀)
    {cF : CSt} {f : Bool} {lo hi cs : List Cell} {s'' : Int} {R : Cell → Prop}
    (hcert : HighwayCert P w.vec R cF.abs)
    (hside : (f = true ∧ ∀ z, R z → s'' ≤ d.lvl.lev z) ∨ (f = false ∧ ∀ z, R z → d.lvl.lev z < s''))
    {k m : Nat} (hV : GuardedT d.lvl P n τ₀ s' k cF.abs s'' m (DenV d n lo hi cs)) :
    ∀ t, k₀ + P * n * m₀ ≤ t →
      FarDen d w n (mkFar m₀ f lo hi cs (crun (P * EXTRA) cF).2 (crun P (crun (P * EXTRA) cF).1).2)
        (run t (stretchN d.lvl s₀ n σ)).pos := by
  obtain ⟨hreach, hvis⟩ := insertionT_from P_pos h₀ hV
  intro t ht
  by_cases hlt : t - (k₀ + P * n * m₀) < k + P * n * m
  · -- during the second part of the guard
    have hden := hvis _ hlt
    have e : k₀ + P * n * m₀ + (t - (k₀ + P * n * m₀)) = t := by omega
    rw [e] at hden
    left
    rcases hside with ⟨hf, _⟩ | ⟨hf, _⟩
    · subst hf
      exact hden.mono (fun _ h => h) (fun _ h => List.mem_append_right _ h) (fun _ h => h)
    · subst hf
      exact hden.mono (fun _ h => List.mem_append_right _ h) (fun _ h => h) (fun _ h => h)
  · -- after it: the ant follows the run of the state at the certificate
    have et : t = k₀ + P * n * m₀ + (k + P * n * m) + (t - (k₀ + P * n * m₀) - (k + P * n * m)) := by
      omega
    have hrun : run t (stretchN d.lvl s₀ n σ)
        = run (t - (k₀ + P * n * m₀) - (k + P * n * m)) (stretchN d.lvl s'' n cF.abs) := by
      rw [← hreach, ← run_add, ← et]
    rw [hrun]
    rcases hside with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · subst hf
      rw [hcert.pos_stretchN_high P_pos s'' n hs]
      rcases after_cert hcert (t - (k₀ + P * n * m₀) - (k + P * n * m)) with hm | ⟨q, hq, m', e⟩
      · exact Or.inl (Or.inr (Or.inl ⟨_, List.mem_append_left _ hm, rfl⟩))
      · refine Or.inr ⟨q, hq, m', ?_⟩
        rw [e]
        exact Cell.add_right_comm _ _ _
    · subst hf
      rw [hcert.pos_stretchN_low P_pos s'' n hs]
      rcases after_cert hcert (t - (k₀ + P * n * m₀) - (k + P * n * m)) with hm | ⟨q, hq, m', e⟩
      · exact Or.inl (Or.inl (List.mem_append_left _ hm))
      · exact Or.inr ⟨q, hq, m', e⟩

/-- The common end of the two cases of `farList_sound`. -/
theorem far_from_cut {d w : Drift} {final : Nat} {σ : State} {s₀ : Int} {tmin : Nat} {τ₀ : State}
    {c' : CSt} {s' : Int} {m0 : Nat}
    (hfirst : ∀ n, ∃ V, GuardedT d.lvl P n σ s₀ tmin τ₀ s' m0 V)
    {lo0 hi0 : List Cell}
    (hstart : ∀ n, ∃ k m, GuardedT d.lvl P n τ₀ s' k c'.abs s' m (DenV d n lo0 hi0 []))
    {evs2 : List (Nat × Ev)} {fuel B : Nat} {cF : CSt} {f : Bool} {lo' hi' cs' : List Cell}
    (hl : loopV d w final fuel B c' s' evs2 lo0 hi0 [] = some (cF, f, lo', hi', cs')) (n : Nat) :
    ∀ t, tmin + P * n * m0 ≤ t →
      FarDen d w n (mkFar m0 f lo' hi' cs' (crun (P * EXTRA) cF).2 (crun P (crun (P * EXTRA) cF).1).2)
        (run t (stretchN d.lvl s₀ n σ)).pos := by
  obtain ⟨s'', R, hcert, hside, hall⟩ := loopV_sound fuel B c' s' evs2 lo0 hi0 [] cF f lo' hi' cs' hl hstart
  obtain ⟨V, h₀⟩ := hfirst n
  obtain ⟨k, m, hV⟩ := hall n
  exact far_end h₀ hcert hside hV

end LangtonsAnt

open LangtonsAnt in
theorem solution {d : Drift} {lo : Int} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × Ev)} {tmin : Nat} {L : FarList}
    (h : farList d lo cells w final evs tmin = some L) (n : Nat) :
    ∀ t, tmin + P * n * L.m0 ≤ t →
      FarDen d w n L (run t (stretchN d.lvl (lo + 4) n (ofCells cells))).pos := by
  unfold farList at h
  by_cases hB : tmin / P < final
  · rw [if_pos hB] at h
    cases hpre : loopPre d (tmin / P) 0 (initC cells) (lo + 4) 0 evs with
    | none => rw [hpre] at h; exact absurd h (by simp)
    | some r =>
      obtain ⟨c, s, m, evs'⟩ := r
      rw [hpre] at h
      dsimp only at h
      cases he : applyEvsT d (mkBlock c) (eventsOf (tmin / P) evs').1 s with
      | none => rw [he] at h; exact absurd h (by simp)
      | some r =>
        obtain ⟨s', x⟩ := r
        rw [he] at h
        dsimp only at h
        by_cases hc : clearChk d (mkBlock c).ps (mkBlock c).c'.pos s' = true
        · rw [if_pos hc] at h
          have hb := mkBlock_ok c
          have hr : tmin % P < P := Nat.mod_lt _ P_pos
          have htm : P * (tmin / P) + tmin % P = tmin := Nat.div_add_mod _ _
          -- the guard up to the rules of the block that contains `tmin`
          have hrules : ∀ n, ∃ V, GuardedT d.lvl P n (ofCells cells) (lo + 4) (P * (tmin / P)) c.abs s' (m + x) V := by
            intro n
            obtain ⟨V, hg⟩ := loopPre_sound (n := n) (σ := ofCells cells) (s₀ := lo + 4) (tmin / P) 0
              (initC cells) (lo + 4) 0 evs 0 c s m evs' hpre
              ⟨_, by rw [initC_abs]; exact GuardedT.start⟩
            rw [Nat.zero_add] at hg
            exact ⟨_, applyEvsT_sound hb _ s s' x m V he hg⟩
          have hend : run (P - tmin % P) (run (tmin % P) c.abs) = (mkBlock c).c'.abs := by
            rw [← run_add, hb.stop]
            have e : tmin % P + (P - tmin % P) = P := by omega
            rw [e]
          have hfirstCells : (crun (P - tmin % P) (crunFast (tmin % P) c)).2
              = posList (P - tmin % P) (run (tmin % P) c.abs) := by
            rw [crun_snd, abs_crunFast]
          rcases clearChk_sound hb hc with hlow | hhigh
          · -- the block is below the seam
            have hside : ¬ s' ≤ d.lev c.pos := by
              have h0 : d.lev c.pos < s' - 4 := hlow 0 (Nat.zero_le P)
              omega
            rw [if_neg hside] at h
            have hfirst : ∀ n, ∃ V, GuardedT d.lvl P n (ofCells cells) (lo + 4) tmin
                (run (tmin % P) c.abs) s' (m + x) V := by
              intro n
              obtain ⟨V, hg⟩ := hrules n
              have := hg.steps_low (tmin % P) (fun i hi => hlow i (by omega))
              rw [htm] at this
              exact ⟨_, this⟩
            have hstart : ∀ n, ∃ k m', GuardedT d.lvl P n (run (tmin % P) c.abs) s' k (mkBlock c).c'.abs s' m'
                (DenV d n (crun (P - tmin % P) (crunFast (tmin % P) c)).2 [] []) := by
              intro n
              have hg := (GuardedT.start (L := d.lvl) (P := P) (n := n) (σ := run (tmin % P) c.abs)
                (s := s')).steps_low (P - tmin % P) (fun i hi => by
                  rw [← run_add]
                  exact hlow (tmin % P + i) (by omega))
              rw [hend] at hg
              refine ⟨_, _, GuardedT.weaken hg ?_⟩
              intro z hz
              rcases hz with hz | ⟨i, hi, ez⟩
              · exact absurd hz (fun h => h)
              · refine Or.inl ?_
                rw [hfirstCells, ez]
                exact mem_posList _ _ i hi
            cases hl : loopV d w final (final + 1) (tmin / P + 1) (mkBlock c).c' s' (eventsOf (tmin / P) evs').2
                (crun (P - tmin % P) (crunFast (tmin % P) c)).2 [] [] with
            | none => rw [hl] at h; exact absurd h (by simp)
            | some r =>
              obtain ⟨cF, f, lo', hi', cs'⟩ := r
              rw [hl] at h
              dsimp only at h
              rw [← Option.some.inj h]
              exact far_from_cut hfirst hstart hl n
          · -- the block is at or above the seam
            have hside : s' ≤ d.lev c.pos := hhigh 0 (Nat.zero_le P)
            rw [if_pos hside] at h
            have hfirst : ∀ n, ∃ V, GuardedT d.lvl P n (ofCells cells) (lo + 4) tmin
                (run (tmin % P) c.abs) s' (m + x) V := by
              intro n
              obtain ⟨V, hg⟩ := hrules n
              have := hg.steps_high (tmin % P) (fun i hi => hhigh i (by omega))
              rw [htm] at this
              exact ⟨_, this⟩
            have hstart : ∀ n, ∃ k m', GuardedT d.lvl P n (run (tmin % P) c.abs) s' k (mkBlock c).c'.abs s' m'
                (DenV d n [] (crun (P - tmin % P) (crunFast (tmin % P) c)).2 []) := by
              intro n
              have hg := (GuardedT.start (L := d.lvl) (P := P) (n := n) (σ := run (tmin % P) c.abs)
                (s := s')).steps_high (P - tmin % P) (fun i hi => by
                  rw [← run_add]
                  exact hhigh (tmin % P + i) (by omega))
              rw [hend] at hg
              refine ⟨_, _, GuardedT.weaken hg ?_⟩
              intro z hz
              rcases hz with hz | ⟨i, hi, ez⟩
              · exact absurd hz (fun h => h)
              · refine Or.inr (Or.inl ⟨_, ?_, ez⟩)
                rw [hfirstCells]
                exact mem_posList _ _ i hi
            cases hl : loopV d w final (final + 1) (tmin / P + 1) (mkBlock c).c' s' (eventsOf (tmin / P) evs').2
                [] (crun (P - tmin % P) (crunFast (tmin % P) c)).2 [] with
            | none => rw [hl] at h; exact absurd h (by simp)
            | some r =>
              obtain ⟨cF, f, lo', hi', cs'⟩ := r
              rw [hl] at h
              dsimp only at h
              rw [← Option.some.inj h]
              exact far_from_cut hfirst hstart hl n
        · rw [if_neg hc] at h
          exact absurd h (by simp)
  · rw [if_neg hB] at h
    exact absurd h (by simp)
