-- Prove2me | Definitions.hex_f2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmoothOfChartDerivativesAtIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmoothOfChartDerivativesAtIdentity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:33:46.690568+00:00
-- url     : https://prove2.me/theorems/f210f45f-1ca2-5c63-b305-b3d492365168
-- title:
--   Mem Smooth Of Chart Derivatives At Identity
-- statement:
--   Definitions and structural lemmas for Mem Smooth Of Chart Derivatives At Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSmoothOfChartDerivativesAtIdentity.lean

import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open scoped ContDiff
namespace GlobalTheory.SmOfDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def compLmul (ℓ : Lie E a →L[ℝ] ℂ) : Lie E a →L[ℝ] (Lie E a →L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => ℓ.comp (lmul M)
      map_add' := fun M N => by
        ext v
        change ℓ (toL ((Matrix.of M + Matrix.of N) * Matrix.of v)) = ℓ (toL (Matrix.of M * Matrix.of v)) + ℓ (toL (Matrix.of N * Matrix.of v))
        rw [Matrix.add_mul]
        exact map_add ℓ (toL (Matrix.of M * Matrix.of v)) (toL (Matrix.of N * Matrix.of v))
      map_smul' := fun c M => by
        ext v
        change ℓ (toL ((c • Matrix.of M) * Matrix.of v)) = c • ℓ (toL (Matrix.of M * Matrix.of v))
        rw [Matrix.smul_mul]
        exact map_smul ℓ c (toL (Matrix.of M * Matrix.of v)) }
end GlobalTheory.SmOfDeriv


