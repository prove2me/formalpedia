-- Prove2me | solution 1 for AgnosticTNS.Aux.C58.tree_decomposition_resource_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:47:12.991008+00:00
-- url     : https://prove2.me/submissions/509078f4-eb38-4ca7-be4f-e2964407922e

import Mathlib
import Theorems.hex_c4.hex_61.Thm_AgnosticTNS_Aux_C57_contraction_resource_bounds
import Theorems.hex_73.hex_44.Thm_AgnosticTNS_Aux_TW_cc_le_of_tree_decomposition
open Classical
open AgnosticTNS AgnosticTNS.Supplement

theorem solution {n : ℕ} {ι : Type} [Fintype ι] (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 2 ≤ n)
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Fin n)) (t : ℕ)
    (hcov : ∀ v, ∃ i, v ∈ B i)
    (hedge : ∀ u v, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (hconn : ∀ v, (T.induce {i | v ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ t + 1) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ ∀ i,
      rr G χ Ls i ≤ χ ^ (G.maxDegree * (t + 1) - 1) ∧
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤
        d ^ 2 * χ ^ (3 * (G.maxDegree * (t + 1) - 1)) := by
  obtain ⟨⟨steps, hs, hc⟩, -⟩ := AgnosticTNS.Aux.TW.cc_le_of_tree_decomposition G T hT B t
    hcov hedge hconn hwidth
  obtain ⟨Ls, hL, hb⟩ := AgnosticTNS.Aux.C57.contraction_resource_bounds d χ hd hχ G hG hn steps hs
  refine ⟨Ls, hL, fun i => ⟨?_, ?_⟩⟩
  · exact le_trans (hb i).1 (Nat.pow_le_pow_right hχ hc)
  · refine le_trans (hb i).2.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hχ ?_))
    omega
