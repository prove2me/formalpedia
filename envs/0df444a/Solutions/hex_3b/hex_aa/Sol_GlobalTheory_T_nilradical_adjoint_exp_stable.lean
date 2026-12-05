-- Prove2me | solution 1 for GlobalTheory.T.nilradical_adjoint_exp_stable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:40.694291+00:00
-- url     : https://prove2.me/submissions/b50e9673-cffd-4832-ad83-27bb54d77f42

import Mathlib
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable
import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_d6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStableStatement
import Theorems.hex_b3.hex_60.Thm_GlobalTheory_TorFin_NilAdj_nilRad_adj_exp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
set_option maxHeartbeats 1000000
theorem solution : ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) ℂ), Jᴴ = J → IsUnit J.det → ∀ (x : Fin n → ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), Y ∈ nilRad J x → J⁻¹ * Yᴴ * J ∈ nilRad J x ∧ NormedSpace.exp Y - 1 ∈ nilRad J x := by
  first | exact @GlobalTheory.TorFin.NilAdj.nilRad_adj_exp | exact GlobalTheory.TorFin.NilAdj.nilRad_adj_exp | (intros; apply GlobalTheory.TorFin.NilAdj.nilRad_adj_exp <;> assumption)
