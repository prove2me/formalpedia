-- Prove2me | solution 1 for GlobalTheory.BcUnique.DensPull.wl_mul_dz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:17:42.787489+00:00
-- url     : https://prove2.me/submissions/ebd58b5f-a2ed-4dc0-ae51-42c665cb53a7

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Definitions.hex_ff.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStandardVolumeFormProduct
import Theorems.hex_7c.hex_c9.Thm_GlobalTheory_BcUnique_DensPull_wl_central
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.DensPull
open GlobalTheory.LocFub GlobalTheory.LocFub.TopDens
namespace GlobalTheory.BcUnique.DensPull
theorem _root_.solution : wl * dz (Fin.last 1) = 0 ∧ wl * dzb (Fin.last 1) = 0 := by
  constructor
  · rw [← wl_central, wl, ← mul_assoc, dz, ExteriorAlgebra.ι_sq_zero, zero_mul]
  · rw [wl, mul_assoc, dzb, ExteriorAlgebra.ι_sq_zero, mul_zero]
end GlobalTheory.BcUnique.DensPull
