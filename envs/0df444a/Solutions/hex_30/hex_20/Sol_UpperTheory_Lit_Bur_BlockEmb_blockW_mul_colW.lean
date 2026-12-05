-- Prove2me | solution 1 for UpperTheory.Lit.Bur.BlockEmb.blockW_mul_colW
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:09:34.342302+00:00
-- url     : https://prove2.me/submissions/72400f14-5e8d-459d-abbc-28e6a27166fd

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_54.hex_7d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BlockEmbedConjIsUnitaryEmbedding
import Theorems.hex_99.hex_8f.Thm_PI_HwUniqW_blockIndex_injective
import Theorems.hex_25.hex_04.Thm_PI_HwUniqW_blockW_bl
import Theorems.hex_f1.hex_a1.Thm_PI_HwUniqW_blockW_out
import Theorems.hex_99.hex_6e.Thm_PI_HwUniqW_block_mk
import Theorems.hex_7b.hex_0e.Thm_PI_HwUniqW_inB_bl
import Theorems.hex_c1.hex_ae.Thm_PI_HwUniqW_ne_of_inB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BlockEmb
open PI.UpqRep PI.HwUniqW
theorem solution {m r : ℕ} (s : Matrix (Fin m) (Fin m) ℂ) :
    PI.UpqRep.blockW m r s * colW m r = colW m r * s := by
  ext i a
  have h1 : (PI.UpqRep.blockW m r s * colW m r) i a = PI.UpqRep.blockW m r s i (bl m r a) := by
    simp [Matrix.mul_apply, colW]
  rw [h1]
  by_cases hi : InB m r i
  · have hp : i.val - r < m := by unfold InB at hi; omega
    have hb := block_mk hi hp
    rw [← hb, blockW_bl, Matrix.mul_apply]
    simp [colW, blockIndex_injective.eq_iff]
  · rw [blockW_out s hi, if_neg (ne_of_inB (inB_bl a) hi).symm, Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    simp [colW, (ne_of_inB (inB_bl b) hi).symm]
