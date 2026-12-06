-- Prove2me | solution 2 for GlobalTheory.PsCo.PcdConjLow.diag_mem_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:48:24.740481+00:00
-- url     : https://prove2.me/submissions/6f77f3ef-9d66-4e45-b00e-34bdb1c0b2d3

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Theorems.hex_13.hex_df.Thm_GlobalTheory_PsCo_PcdConjLow_inUJ_toM
import Theorems.hex_30.hex_b6.Thm_GlobalTheory_PsCo_PcdConjLow_diag_mem_Kset
import Theorems.hex_33.hex_fa.Thm_Formalism_REAL_mem_KG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
open Matrix
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcdConjLow
theorem _root_.solution (s : UJ ε) (d : Fin n → ℂ) (hs : toM s = Matrix.diagonal d) : s ∈ KG ε := by
  rw [Formalism.REAL.mem_KG, hs]
  exact diag_mem_Kset d (by rw [← hs]; exact inUJ_toM s)
end GlobalTheory.PsCo.PcdConjLow
