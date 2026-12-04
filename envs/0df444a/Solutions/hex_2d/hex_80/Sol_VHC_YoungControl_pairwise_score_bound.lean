-- Prove2me | solution 1 for VHC.YoungControl.pairwise_score_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:11:28.757669+00:00
-- url     : https://prove2.me/submissions/95d77931-398e-4bdf-b6d6-6717dd2876cd

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

open VHC

private theorem full_pair_count {C : Finset ℕ} {V : List (List ℕ)} {c d : ℕ}
    (hc : c ∈ C) (hd : d ∈ C) (hne : c ≠ d) (hV : CompleteVotes C V) :
    margin V c d + margin V d c = V.length := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    have rank := hV v (List.mem_cons_self ..)
    have hvc : c ∈ v := List.mem_toFinset.mp (rank.2.symm ▸ hc)
    have hvd : d ∈ v := List.mem_toFinset.mp (rank.2.symm ▸ hd)
    have hidx : v.idxOf c ≠ v.idxOf d := fun h => hne ((List.idxOf_inj hvc).mp h)
    have ht := ih (fun w hw => hV w (List.mem_cons_of_mem _ hw))
    rcases lt_or_gt_of_ne hidx with h | h
    · have hp : Prefers v c d := ⟨hvc,hvd,h⟩
      have hn : ¬ Prefers v d c := fun f => (Nat.not_lt_of_ge h.le) f.2.2
      simpa [margin, List.filter_cons, hp, hn, Nat.succ_add] using congrArg Nat.succ ht
    · have hp : Prefers v d c := ⟨hvd,hvc,h⟩
      have hn : ¬ Prefers v c d := fun f => (Nat.not_lt_of_ge h.le) f.2.2
      simpa [margin, List.filter_cons, hp, hn, ← Nat.add_assoc] using congrArg Nat.succ ht

theorem solution {C : Finset ℕ} {V W : List (List ℕ)} {c d : ℕ}
    (hV : CompleteVotes C V) (hW : W.Sublist V)
    (hw : WeakCondorcet C W c) (hd : d ∈ C) (hne : c ≠ d) :
    W.length ≤ 2 * margin V c d := by
  have hcount := full_pair_count hw.1 hd hne (fun w h => hV w (hW.subset h))
  have hweak := hw.2 d hd hne.symm
  have hmono : margin W c d ≤ margin V c d :=
    (hW.filter (fun w => decide (Prefers w c d))).length_le
  omega
