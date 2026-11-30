-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.Asm.aeval_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:24.96139+00:00
-- url     : https://prove2.me/submissions/c6128348-0430-4841-9b19-90d257fc32f2

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_6e.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestSide
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
import Theorems.hex_13.hex_03.Thm_PositivityTheory_RgUd_T_Desc_Asm_conj_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.Asm
theorem _root_.solution (g : GL (Fin n) k) (x : Matrix (Fin n) (Fin n) k) (P : k[X]) :
    aeval (g.val * x * g⁻¹.val) P = g.val * aeval x P * g⁻¹.val := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conj_pow, Matrix.mul_smul, Matrix.smul_mul]
end PositivityTheory.RgUd.T.Desc.Asm
