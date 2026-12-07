-- Prove2me | solution 1 for QCatCVQC.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:05:05.364484+00:00
-- url     : https://prove2.me/submissions/4cabf082-596b-4704-840d-3ee5aaced099

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC in
theorem solution : matJ *ᵥ minusY = Complex.I • minusY ∧ matJ *ᵥ plusY = (-Complex.I) • plusY := by
  constructor <;> funext a <;> cases a <;>
    simp [matJ, minusY, plusY, Matrix.mulVec, dotProduct, Fintype.sum_bool] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring
