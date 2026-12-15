-- Prove2me | solution 1 for TCS500.Atlas.blocked_refutations_polynomially_bounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:46:35.836314+00:00
-- url     : https://prove2.me/submissions/dcf49e9a-26bf-4244-ba2b-580354f5d490
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_64.hex_80.Def_AtlasCNFRefutationChecker
import Theorems.hex_3c.hex_63.Thm_TCS500_Atlas_blocked_refutation_clause_count_compression
import Theorems.hex_6d.hex_a1.Thm_TCS500_Atlas_blocked_refutations_have_polynomial_line_count

open AtlasA AtlasCNFRefutation

theorem solution :
    ∃ c k : Nat, ∀ F : CNF3, ¬satisfiable F → ∃ T : CNF3,
      (cnfBytes T).length ≤ poly c k (cnfBytes F).length ∧ replay F T = true := by
  obtain ⟨c,d,short⟩ := TCS500.Atlas.blocked_refutations_have_polynomial_line_count
  refine ⟨32*(c+2)^3,3*d+2,?_⟩
  intro F unsat
  obtain ⟨T,len,ok⟩ := short F unsat
  obtain ⟨U,used,_,encoded⟩ := TCS500.Atlas.blocked_refutation_clause_count_compression F T ok
  refine ⟨U,encoded.trans ?_,used⟩
  let n := (cnfBytes F).length
  have base : n+1 ≤ (n+1)^(d+1) := by
    simpa using Nat.pow_le_pow_right (n := n+1) (by omega) (show 1 ≤ d+1 by omega)
  change T.length ≤ (c+1)*(n+1)^(d+1) at len
  have total : n+T.length+1 ≤ (c+2)*(n+1)^(d+1) := by
    rw [show c+2 = (c+1)+1 by omega, Nat.add_mul,one_mul]
    omega
  change 32*(n+T.length+1)^3 ≤ (32*(c+2)^3+1)*(n+1)^(3*d+2+1)
  calc
    _ ≤ 32*((c+2)*(n+1)^(d+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left total _)
    _ = (32*(c+2)^3)*(n+1)^(3*d+2+1) := by rw [mul_pow,← pow_mul]; ring_nf
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
