-- Prove2me | solution 1 for DynApproxIdx.Main.fifo_replay_at_switch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:51:58.294172+00:00
-- url     : https://prove2.me/submissions/abc9edf1-0b0c-48d9-8378-c0d50bafcdda

import Theorems.hex_18.hex_8c.Thm_DynApproxIdx_Main_snapshot_script_facts

open DynApproxIdx.Main

private theorem issued (k : ℕ) (σ : List Op) (u cap r b : ℕ) (hb : u+r ≤ b) :
    (replayQueues k σ u cap r).1 ++ (replayQueues k σ u cap r).2 = copyScript k σ u b r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hlt : ¬ b ≤ u+r := by omega
    specialize ih (by omega)
    simp only [replayQueues,List.append_assoc,List.take_append_drop]
    rw [← List.append_assoc,ih,copyScript]
    cases h : σ[u+r]? with
    | none => simp [releasedEdit]
    | some op => cases op <;> simp [releasedEdit,keepsOp,hlt]

private theorem waiting (k : ℕ) (σ : List Op) (u cap r : ℕ) :
    (replayQueues k σ u cap r).2.length =
      replayBacklog (phaseLength (prefixSize k σ u)) cap (snapshotScript k (textAt σ u)).length
        (fun i => !(releasedEdit σ[u+i]?).isEmpty) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [replayQueues,List.length_drop,List.length_append,ih,replayBacklog]
    have singleton (x : Option Op) : (releasedEdit x).length = (if !(releasedEdit x).isEmpty then 1 else 0) := by
      cases x with
      | none => rfl
      | some o => cases o <;> rfl
    rw [singleton]

theorem solution (cap : ℕ)
    (hservice : ∀ s initial, 2 ≤ s → initial ≤ 2*s → ∀ edits : ℕ → Bool,
      replayBacklog (phaseLength s) cap initial edits (phaseLength s) = 0)
    (k : ℕ) (hk : 1 ≤ k) (σ : List Op) (hv : ValidSeq σ) (u : ℕ) (hu : u ≤ σ.length) :
    let q := phaseLength (prefixSize k σ u)
    replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[]) := by
  let s := prefixSize k σ u
  let q := phaseLength s
  change replayQueues k σ u cap q = _
  have hs : 2 ≤ s := (show 2 ≤ 2^k by exact Nat.le_self_pow (by omega) _).trans
    (le_max_right ..)
  have hc : (snapshotScript k (textAt σ u)).length ≤ 2*s := by
    simpa [copyScript,s] using (snapshot_script_facts k σ hv u u 0 (by omega)).count
  have hw := (waiting k σ u cap q).trans (hservice s _ hs hc _)
  have hnil := List.length_eq_zero_iff.mp hw
  have he := issued k σ u cap q (u+q) le_rfl
  rw [hnil,List.append_nil] at he
  exact Prod.ext he hnil
