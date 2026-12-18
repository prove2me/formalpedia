-- Prove2me | solution 1 for SimpleDynMech.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:28:12.26376+00:00
-- url     : https://prove2.me/submissions/de52df73-38f7-4cd1-9b7c-d1235cdb23aa

import Theorems.hex_42.hex_dd.Thm_SimpleDynMech_optimal_cut_mechanism
import Theorems.hex_56.hex_60.Thm_SimpleDynMech_binary_posted

open SimpleDynMech Set

theorem solution (m : Market) (hI : (m.T : ℝ) ≤ m.I) :
    ∃ M : Mechanism m, IsFeasible M ∧ (∀ M' : Mechanism m, IsFeasible M' → revenue M' ≤ revenue M) ∧
      IsPostedPriceMech M := by
  obtain ⟨M,hF,hopt,hcut⟩ := optimal_cut_mechanism m 0 (fun _ => hI)
  refine ⟨M,hF,hopt,binary_posted m M hF.2.1 hF.2.2.1 ?_⟩
  intro t ht v hv
  obtain ⟨a,b,w,_,_,hs,he⟩ := hcut t ht
  have h : w 0 = 1 := by simpa using hs
  have eq : M.r t v = ∑ i : Fin 1, w i * singleStep (a i) (b i) v := he v hv
  simp only [Fin.sum_univ_one,h,one_mul] at eq
  rw [eq]
  cases b 0 <;> simp [singleStep] <;> grind
