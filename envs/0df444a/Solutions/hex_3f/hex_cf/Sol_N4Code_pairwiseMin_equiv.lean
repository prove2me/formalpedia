-- Prove2me | solution 1 for N4Code.pairwiseMin_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:32.459427+00:00
-- url     : https://prove2.me/submissions/6a63f657-5ea6-49f2-b1b4-4b71415da135

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_ac.hex_a3.Thm_N4Code_hammingDist_row_equiv
import Theorems.hex_33.hex_70.Thm_N4Code_pairwiseMin_le_all
import Theorems.hex_08.hex_ef.Thm_N4Code_pairwiseMin_mem
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (h : Equivalent C C') :
    pairwiseMin C = pairwiseMin C' := by
  apply le_antisymm
  · have hle : ∀ i j : Fin 4, i ≠ j → pairwiseMin C ≤ hammingDist (row C' i) (row C' j) := by
      intro i j hij
      rcases hammingDist_row_equiv h with ⟨ρ, hd⟩
      rw [hd i j]
      exact pairwiseMin_le_all (C := C) (i := ρ i) (j := ρ j) (by
        intro h
        exact hij (ρ.injective h))
    rcases pairwiseMin_mem C' with ⟨i, j, hij, hmem⟩
    rw [hmem]
    exact hle i j hij
  · have hle : ∀ i j : Fin 4, i ≠ j → pairwiseMin C' ≤ hammingDist (row C i) (row C j) := by
      intro i j hij
      rcases hammingDist_row_equiv (equivalent_symm h) with ⟨ρ, hd⟩
      rw [hd i j]
      exact pairwiseMin_le_all (C := C') (i := ρ i) (j := ρ j) (by
        intro h
        exact hij (ρ.injective h))
    rcases pairwiseMin_mem C with ⟨i, j, hij, hmem⟩
    rw [hmem]
    exact hle i j hij
end N4Code
