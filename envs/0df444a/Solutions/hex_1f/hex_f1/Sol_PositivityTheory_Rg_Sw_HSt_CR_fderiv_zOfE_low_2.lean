-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.CR.fderiv_zOfE_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:47:47.90369+00:00
-- url     : https://prove2.me/submissions/f00db46d-3641-423f-ac62-8f6b1029ff2e

import Definitions.hex_fd.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DifferentiableAtFirstCayleyBlock
import Definitions.hex_90.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicSectionLoweringInvariant
import Theorems.hex_f1.hex_fe.Thm_PositivityTheory_Rg_Sw_HSt_CR_fderiv_line_zero
import Theorems.hex_69.hex_6c.Thm_PositivityTheory_Rg_Sw_HSt_CR_line_low
import Theorems.hex_eb.hex_35.Thm_PositivityTheory_Rg_Sw_HSt_CR_zOfE_low
import Theorems.hex_e1.hex_bc.Thm_PositivityTheory_Rg_Sw_HSt_CR_da_zOfE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.Sw.HSt.CR
theorem _root_.solution (x : M2 n) (h : (u1 x).det ≠ 0) (Q : Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℂ zOfE x (x * lowQ Q) = 0 :=
  fderiv_line_zero (da_zOfE x h) _ fun τ => by rw [line_low, zOfE_low]
end PositivityTheory.Rg.Sw.HSt.CR
