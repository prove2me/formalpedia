-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.d3_qutrit_chiral_parabolic_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:07:13.596001+00:00
-- url     : https://prove2.me/submissions/6236ff49-eec1-406b-ad9c-52e2932b1447

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (eps sg sh : Int)
    (heps : eps ≠ 0) (hsg : sg ≠ 0) (hsh : sh ≠ 0) :
    let K_p := qutrit2K eps sg sh 1
    let K_0 := qutrit2K eps sg sh 0
    let K_m := qutrit2K eps sg sh (-1)
    let L1 := qutritL1 eps; let L2 := qutritL2 sg; let L3 := qutritL3 sg
    let L4 := qutritL4 sg; let L5 := qutritL5 sh
    -- (1) Exact chiral cancellation: K_{+1} in P_3 and ALL 5 commutators [K_{+1}, L_a] in P_3!
    inP3 K_p ∧
    inP3 (Mat3.comm K_p L1) ∧ inP3 (Mat3.comm K_p L2) ∧ inP3 (Mat3.comm K_p L3) ∧
    inP3 (Mat3.comm K_p L4) ∧ inP3 (Mat3.comm K_p L5) ∧
    -- (2) Exact obstructions at s = 0 and s = -1 (doubled!):
    (Mat3.comm K_0 L5).m20 = ⟨2 * eps * sh, 0⟩ ∧ (Mat3.comm K_0 L5).m20 ≠ ZI.zero ∧
    (Mat3.comm K_m L5).m20 = ⟨4 * eps * sh, 0⟩ ∧ (Mat3.comm K_m L5).m20 ≠ ZI.zero ∧
    (Mat3.comm K_0 L3).m21 = ⟨eps * sg, 0⟩     ∧ (Mat3.comm K_0 L3).m21 ≠ ZI.zero := by
  simp only [inP3, qutrit2K, qutritL1, qutritL2, qutritL3, qutritL4, qutritL5,
             Mat3.comm, Mat3.mul, Mat3.add, Mat3.sub, Mat3.dag,
             ZI.add, ZI.sub, ZI.mul, ZI.conj, ZI.zero]
  refine ⟨⟨by grind, by grind⟩,
          ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩,
          ⟨by grind, by grind⟩, ⟨by grind, by grind⟩,
          by grind, ?_, by grind, ?_, by grind, ?_⟩
  · intro heq
    have hre : 2 * (eps * sh) = 0 := by
      have := congrArg ZI.re heq
      grind
    have hmul : eps * sh = 0 := by omega
    rcases Int.mul_eq_zero.mp hmul with h1 | h2
    · exact heps h1
    · exact hsh h2
  · intro heq
    have hre : 4 * (eps * sh) = 0 := by
      have := congrArg ZI.re heq
      grind
    have hmul : eps * sh = 0 := by omega
    rcases Int.mul_eq_zero.mp hmul with h1 | h2
    · exact heps h1
    · exact hsh h2
  · intro heq
    have hre : eps * sg = 0 := by
      have := congrArg ZI.re heq
      grind
    rcases Int.mul_eq_zero.mp hre with h1 | h2
    · exact heps h1
    · exact hsg h2
