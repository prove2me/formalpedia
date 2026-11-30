-- Prove2me | Definitions.hex_b8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIdealDegreeBound
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIdealDegreeBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:50:52.481342+00:00
-- url     : https://prove2.me/theorems/b846b0ae-8f69-48ad-8797-cae548e8592a
-- title:
--   Frobenius Ideal Degree Bound
-- statement:
--   Definitions and structural lemmas for Frobenius Ideal Degree Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIdealDegreeBound.lean

import Mathlib
import Definitions.hex_c3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEnStatement
import Theorems.hex_e4.hex_f6.Thm_GlobalTheory_T_powerSeries_existsUnique_decomp_over_frobeniusLike_endo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
namespace GlobalTheory.FrobIdealDeg
open PowerSeries
variable {O : Type} [CommRing O] (l : ℕ) (hl : 2 ≤ l) (φ : O⟦X⟧ →ₐ[O] O⟦X⟧)
  (hφ : ∀ (f : O⟦X⟧) (m : ℕ), PowerSeries.coeff m (φ f) =
    if l ∣ m then PowerSeries.coeff (m / l) f else 0)
noncomputable def comps (f : O⟦X⟧) : Fin l → O⟦X⟧ :=
  (GlobalTheory.T.powerSeries_existsUnique_decomp_over_frobeniusLike_endo l hl φ hφ f).exists.choose
end GlobalTheory.FrobIdealDeg
namespace GlobalTheory
end GlobalTheory


