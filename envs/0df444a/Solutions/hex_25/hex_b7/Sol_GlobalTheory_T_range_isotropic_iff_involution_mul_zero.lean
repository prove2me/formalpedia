-- Prove2me | solution 1 for GlobalTheory.T.range_isotropic_iff_involution_mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:07.690249+00:00
-- url     : https://prove2.me/submissions/ddcc0620-44a2-4afa-b529-fb80863d2724

import Mathlib
import Definitions.hex_0d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeIsotropicIffInvolutionMulZero
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ea.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeIsotropicIffInvolutionMulZeroStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_94.hex_d8.Thm_GlobalTheory_CompanionTheory_TorusCh_iso_range_iff_sg_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (d : GL (Fin n) E) (π : Matrix (Fin n) (Fin n) E), LinearMap.range (Matrix.toLin' π) ≤ perpD (conjE E) d (LinearMap.range (Matrix.toLin' π)) ↔ sg d π * π = 0 := by
  first | exact @GlobalTheory.CompanionTheory.TorusCh.iso_range_iff_sg_mul | exact GlobalTheory.CompanionTheory.TorusCh.iso_range_iff_sg_mul | (intros; apply GlobalTheory.CompanionTheory.TorusCh.iso_range_iff_sg_mul <;> assumption)
end _root_.GlobalTheory.T
