-- Prove2me | solution 1 for PPSLattice.fixed_expansion_of_lwe
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:03:06.292343+00:00
-- url     : https://prove2.me/submissions/97ccf077-98cf-4da9-a27c-4834565f61ea

import Theorems.hex_b8.hex_23.Thm_PPSLattice_lwe_uniform_hill_prg
import Theorems.hex_ff.hex_fc.Thm_PPSLattice_fixed_expansion_of_hill_prg

open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem solution {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ} (h : LWERegime ε q χ) (hLWE : LWEHard q χ) :
    ∃ g : TwoKeyTree.ExpansionFamily, PolyTimeComputable (TwoKeyTree.expansionWord g) ∧
      TwoKeyTree.ExpansionPseudorandom g := by
  obtain ⟨G,hG⟩ := PPSLattice.lwe_uniform_hill_prg hε h hLWE
  exact PPSLattice.fixed_expansion_of_hill_prg G hG
