-- Prove2me | solution 1 for BN.lambdaSecond_ge_sInf_span_single_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:03:52.029785+00:00
-- url     : https://prove2.me/submissions/c8fbc4bc-14a1-4031-b2fc-a6686986051e

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_e6.hex_29.Thm_BN_dotProduct_mulVec_le_lambdaSecond_of_orthogonal
import Theorems.hex_2b.hex_0d.Thm_BN_exists_l2_mem_span_single_pair_orthogonal
import Theorems.hex_9e.hex_e8.Thm_BN_bddBelow_rayleighOnSpanPair

set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j) :
    sInf (rayleighOnSpanPair A i j) ≤ lambdaSecond hA := by
  obtain ⟨x, hxW, hx1, horth⟩ := exists_l2_mem_span_single_pair_orthogonal hA hij
  have hxle := dotProduct_mulVec_le_lambdaSecond_of_orthogonal hA hx1 horth
  have hmem : x ⬝ᵥ A *ᵥ x ∈ rayleighOnSpanPair A i j := ⟨x, hxW, hx1, rfl⟩
  exact (csInf_le bddBelow_rayleighOnSpanPair hmem).trans hxle
end BN
