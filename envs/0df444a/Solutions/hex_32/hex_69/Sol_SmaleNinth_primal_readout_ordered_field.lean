-- Prove2me | solution 1 for SmaleNinth.primal_readout_ordered_field
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:42:34.632389+00:00
-- url     : https://prove2.me/submissions/afe2258a-35be-4a51-952a-d04b5bf90a77

-- Adapted from OpenAI's FinalPrimal.lean (Apache-2.0).
import Definitions.hex_68.hex_56.Def_OAILP_Recovery_FinalPrimalCode
import Definitions.hex_17.hex_5f.Def_OAILP_Recovery_SlackRAM
import Theorems.hex_c4.hex_eb.Thm_OAI_Optimization_LinearProgramming_Recovery_PrimalOutput_header_run
import Theorems.hex_2d.hex_95.Thm_OAI_Optimization_LinearProgramming_Recovery_Publish_fromOdd_spec
import Theorems.hex_40.hex_4b.Thm_SmaleNinth_primal_tableau_ordered_field
import Theorems.hex_71.hex_df.Thm_SmaleNinth_witness_tableau_ordered_field
import Lean.Elab.Tactic.Omega

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Recovery

theorem solution {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m+1) → K)
    (native caller : Memory K) (raw atW cap limit : ℕ)
    (hp : 0 < m) (hd : 0 < d) (foot : Footprint (cap-1) (native.atPC 0))
    (two : 2 ≤ cap) (space : (d+1)*m ≤ cap)
    (stored : SlackRAM.InputAt caller raw A b) (values : ∀ j : Fin (m+1), caller.data (atW+j.val) = w j)
    (high : 7 ≤ raw) (sep : raw+(m*d+m) ≤ atW) (bound : ∀ j, caller.index j ≤ limit)
    (a : caller.index 24 = raw) (r : caller.index 28 = m) (c : caller.index 29 = d)
    (hcap : caller.index 60 = cap) (v : caller.index 212 = atW)
    (x : Fin d → K) (answer : Elimination.solve A (b-Fin.tail w) = some x) :
    ∃ z, PrimalOutput.program.Run (fun _ : K => True) (Odd.memory native caller)
        (PrimalOutput.programTime m d cap limit) z ∧
      (∀ j : Fin d, z.data j.val = x j) ∧ z.index 16 = 0 ∧ z.index 17 = 0 := by
  let P := fun _ : K => True
  obtain ⟨s, ks, ksb, start, head, data⟩ := PrimalOutput.header_run P caller m d raw atW cap limit
    (fun _ => True.intro) a r c v hcap bound
  have read : SlackRAM.InputAt s raw A b := by simpa only [SlackRAM.InputAt, data] using stored
  obtain ⟨t, kt, ktb, table, tapes, whereX, lenX⟩ := SmaleNinth.primal_tableau_ordered_field A b w
    s raw atW cap head read (fun j => by rw [data]; exact values j) high sep
  let dst := PrimalOutput.pointBase atW m d
  have room : 5 ≤ dst := by dsimp [dst, PrimalOutput.pointBase, PrimalOutput.tableauBase]; omega
  obtain ⟨u, next, solve, out, fields, _, _⟩ := SmaleNinth.witness_tableau_ordered_field
    A (b-Fin.tail w) native t (PrimalOutput.tableauBase atW m) 208 cap (cap-1) dst tapes foot
    (by omega) space two whereX lenX room x answer
  have dstEnough : d ≤ Odd.slot dst := by
    have mult := Nat.mul_le_mul_left (d+1) hp
    simp only [Nat.mul_one] at mult
    dsimp [dst, PrimalOutput.pointBase, PrimalOutput.tableauBase, Odd.slot]
    omega
  obtain ⟨z, publish, actual, tag, nil⟩ := Publish.fromOdd_spec 0 d dst u next x P (fun _ => True.intro)
    (fun _ => True.intro) hd dstEnough ((fields 210 (by decide)).trans whereX)
    ((fields 211 (by decide)).trans lenX) out
  have staged := (Odd.leaf_run P native (fun _ => True.intro) (start.seq table)).mono
    (Nat.mul_le_mul_left 4 (Nat.add_le_add ksb ktb))
  exact ⟨z, staged.seq (solve.seq (Fragment.Run.ofBlock publish)), actual, tag, nil⟩
