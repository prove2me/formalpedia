-- Prove2me | solution 1 for GlobalTheory.linRoot_add_smul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:39:54.08798+00:00
-- url     : https://prove2.me/submissions/bdde6dce-42a8-44fc-90d4-e74d7ac15e0b

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_f0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoZeroOfOpenSetLinearRoots
import Theorems.hex_64.hex_df.Thm_GlobalTheory_linRoot_add_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι : Type} [Fintype ι] {N : ℕ} (u w : ι → Fin N → ℝ) (t : ℝ)
    (d : ℕ) :
    linRoot (u + t • w) ^ d = ∑ k ∈ Finset.range (d + 1),
      (t ^ k * (d.choose k : ℝ)) • (linRoot w ^ k * linRoot u ^ (d - k)) := by
  rw [linRoot_add_smul, add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow, map_mul, map_natCast]
  ring
end GlobalTheory
