-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TorusCh.SgRing.sg_nrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:15:58.761478+00:00
-- url     : https://prove2.me/submissions/73d3ddde-66bf-498f-9a07-28b9e04d5319

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_2b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvolutionAdjoinNorm
import Theorems.hex_e7.hex_a5.Thm_GlobalTheory_CompanionTheory_TorusCh_SgRing_bar_mul
import Theorems.hex_43.hex_1d.Thm_GlobalTheory_CompanionTheory_TorusCh_SgRing_bar_bar
import Theorems.hex_cb.hex_22.Thm_GlobalTheory_CompanionTheory_TorusCh_SgRing_sg_eq
import Theorems.hex_66.hex_19.Thm_GlobalTheory_CompanionTheory_TorusCh_SgRing_nrm_val
import Theorems.hex_4d.hex_67.Thm_GlobalTheory_CompanionTheory_TorusCh_SgRing_nrm_inv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
  GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.SgRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TorusCh.SgRing
theorem _root_.solution (d : GL (Fin n) E) : sg d (nrm d).val = ((nrm d)⁻¹ : GL (Fin n) E).val := by
  have h : d.val * (d⁻¹ : GL (Fin n) E).val = 1 := Units.mul_inv d
  rw [nrm_inv_val, sg_eq, nrm_val, bar_mul, bar_bar, ← Matrix.mul_assoc, h, Matrix.one_mul]
end GlobalTheory.CompanionTheory.TorusCh.SgRing
