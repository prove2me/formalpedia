-- Prove2me | solution 1 for LangtonsAnt.prefixV_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:47.595922+00:00
-- url     : https://prove2.me/submissions/d53c2a11-427a-4076-8c64-dc8010694b76

import Definitions.hex_bf.hex_af.Def_LangtonsAnt_ChainLists
import Theorems.hex_e7.hex_4e.Thm_LangtonsAnt_Clear_safe
import Theorems.hex_b5.hex_3b.Thm_LangtonsAnt_Reached_block
import Theorems.hex_f0.hex_77.Thm_LangtonsAnt_Safe_mono
import Theorems.hex_97.hex_38.Thm_LangtonsAnt_applyEvsV_sound
import Theorems.hex_68.hex_c6.Thm_LangtonsAnt_clearChkS_sound
import Theorems.hex_97.hex_52.Thm_LangtonsAnt_exists_of_mem_posList
import Theorems.hex_77.hex_eb.Thm_LangtonsAnt_ins_append
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_35.hex_93.Thm_LangtonsAnt_moveBy_eq
import Theorems.hex_fc.hex_dd.Thm_LangtonsAnt_mvs_layers
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_26.hex_f2.Thm_LangtonsAnt_run_stack
import Theorems.hex_7f.hex_6e.Thm_LangtonsAnt_stack_pos

/-
The cells of the ant of a family before and after a time of its run.

`listFrom` (`ListsMany.lean`) lists the cells on which the ant of every member of a family stands
from the start of a block on. A covering of contact chains needs more of the same guard: the last
cell of a state is met at a time `tb` of the base run, and what is asked for are the cells on
which the ant of a member stands after the corresponding time of its own run.

`chainLists` reads what `listFrom` reads, and the time `tb`. If it accepts the guard, it returns

* `pre`: the crossings before the time `tb`, so that the time `tb` of the base run is the time
  `tb + ins ν pre` of the run of the member `ν`;
* `steps`, `cross`: entries for the cells on which the ant of a member stands before that time: the
  cells of the steps of the blocks, and the cells of the blocks of the crossings;
* `post`: entries for the cells on which it stands from that time on;
* `specs`: the stretches, with their seams, at that time.

`chainLists_sound`: every member reaches the highway; before the time `tb + ins ν pre` its ant
stands on cells of `steps` and `cross` only, and on every cell of `steps` it does stand; from that
time on it stands on cells of `post` only; and at that time it stands on the cell of the base run
at the time `tb`, moved by the stretches as they are then.
-/

namespace LangtonsAnt

/-! ### Parts of a block -/

/-- During steps in which the base run keeps clear of every seam, the ant of the stretched run is
on the cell of the base run, moved by the stack. -/
theorem Reached.pos_block {σ : State} {As₀ : List Layer} {V : Cell → Prop} {k : Nat} {τ : State}
    {As : List Layer} {K : Nat} (h : Reached σ As₀ V k τ As K) {Q : Nat}
    (hc : All (fun A => Clear A.L A.s Q τ) As) (i : Nat) (hi : i ≤ Q) :
    (run (k + K + i) (stack As₀ σ)).pos = mvs As (run i τ).pos := by
  rw [run_add, h.stretched, run_stack i h.stacked (hc.imp (fun _ hA => hA.safe.mono hi)), stack_pos]

/-! ### The blocks before a block, with their entries -/

/-! ### The lists before and after a time -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (ν : Nat → Nat) {σ : State} {As₀ : List Layer} {V : Cell → Prop} :
    ∀ (n B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × EvQ)) (c₀ : CSt) (cs₀ : List Spec)
      (evs₀ : List (Nat × EvQ)) (ids : List (Nat × Nat)) (S X : List Entry) (k K : Nat),
      prefixV n B c cs evs = some (c₀, cs₀, evs₀, ids, S, X) →
      (∀ z, Listed ν S z → V z) → (∀ z, Listed ν X z → V z) →
      Reached σ As₀ V k c.abs (layers ν cs) K →
      Reached σ As₀ V (k + P * n) c₀.abs (layers ν cs₀) (K + ins ν ids) ∧
      ∀ e, e ∈ S → ∃ t, t < k + P * n + (K + ins ν ids) ∧ (run t (stack As₀ σ)).pos = e.at ν 0
| 0, _, c, cs, evs, c₀, cs₀, evs₀, ids, S, X, k, K, h, _, _, hg => by
    simp only [prefixV, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _, rfl, rfl, _⟩ := h
    exact ⟨hg, fun e he => by cases he⟩
  | n + 1, B, c, cs, evs, c₀, cs₀, evs₀, ids, S, X, k, K, h, hVS, hVX, hg => by
    have hb := mkBlock_ok c
    unfold prefixV at h
    cases hm : applyEvsV c (mkBlock c) B (eventsAt B evs).1 cs with
    | none => simp [hm] at h
    | some x =>
      obtain ⟨cs', L₁, ids₁⟩ := x
      simp only [hm] at h
      by_cases hcl : cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) = true
      · rw [if_pos hcl] at h
        cases hr : prefixV n (B + 1) (mkBlock c).c' cs' (eventsAt B evs).2 with
        | none => simp [hr] at h
        | some y =>
          obtain ⟨c₁, cs₁, evs₁, ids₂, S₂, X₂⟩ := y
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl, rfl, rfl⟩ := h
          have g := applyEvsV_sound hb ν _ cs cs' L₁ ids₁ K hm (fun z hz => hVX z hz.append_left) hg
          have hc : All (fun A => Clear A.L A.s P c.abs) (layers ν cs') :=
            all_layers ν (fun _ ha => clearChkS_sound hb.toQ ha) hcl
          have hpos : ∀ i, i ≤ P → (run (k + (K + ins ν ids₁) + i) (stack As₀ σ)).pos
              = shiftBy ν (movedOf cs' (run i c.abs).pos) (run i c.abs).pos := by
            intro i hi
            rw [g.pos_block hc i hi, mvs_layers ν g.stacked, moveBy_eq]
          have hsteps : ∀ i, i < P → V (mvs (layers ν cs') (run i c.abs).pos) := by
            intro i hi
            rw [mvs_layers ν g.stacked, moveBy_eq]
            apply hVS
            refine Listed.append_left
              ⟨⟨(run i c.abs).pos, movedOf cs' (run i c.abs).pos, .mm, .point, [], B⟩, ?_, 0, rfl, ?_⟩
            · exact List.mem_map.mpr ⟨(run i c.abs).pos, by rw [hb.ps]; exact mem_posList P c.abs i hi, rfl⟩
            · exact (Cell.add_nsmul_zero _ _).symm
          have g' : Reached σ As₀ V (k + P) (mkBlock c).c'.abs (layers ν cs') (K + ins ν ids₁) := by
            rw [hb.stop]
            exact g.block hc hsteps
          obtain ⟨g'', hex⟩ := solution ν n (B + 1) _ cs' _ c₁ cs₁ evs₁ ids₂ S₂ X₂ (k + P)
            (K + ins ν ids₁) hr (fun z hz => hVS z hz.append_right) (fun z hz => hVX z hz.append_right) g'
          have e1 : k + P * (n + 1) = k + P + P * n := by rw [Nat.mul_succ]; omega
          have e2 : K + ins ν (ids₁ ++ ids₂) = K + ins ν ids₁ + ins ν ids₂ := by rw [ins_append]; omega
          refine ⟨by rw [e1, e2]; exact g'', fun e he => ?_⟩
          rcases List.mem_append.mp he with he | he
          · unfold stepEntries at he
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
            rw [hb.ps] at hp
            obtain ⟨i, hi, rfl⟩ := exists_of_mem_posList P c.abs p hp
            refine ⟨k + (K + ins ν ids₁) + i, by rw [e1, e2]; omega, ?_⟩
            rw [hpos i (by omega)]
            exact (Cell.add_nsmul_zero _ _).symm
          · obtain ⟨t, ht, e⟩ := hex e he
            exact ⟨t, by rw [e1, e2]; exact ht, e⟩
      · rw [if_neg hcl] at h
        simp at h
