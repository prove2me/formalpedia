-- Prove2me | solution 1 for GlobalTheory.T.isSemilinearBaseChange_localized_of_torsion_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:32:26.925358+00:00
-- url     : https://prove2.me/submissions/d4d5c2d9-ccce-40b3-b897-05b765e14e43

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeLocalizedOfTorsionBounded
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeLocalizedOfTorsionBoundedStatement
import Theorems.hex_7d.hex_ce.Thm_GlobalTheory_BSP_semiBC_localized

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (A : Type) [CommRing A] (φ : A →+* A) (t : A) (N : Type) [AddCommGroup N] [Module A N] (P : Type) [AddCommGroup P] [Module A P] (u : N →ₛₗ[φ] P), SemiBC u → ∀ (L : P →ₗ[A] N) (n a : ℕ), (∀ y, L y = 0 → t ^ n • y = 0) → (∀ x, ∃ y, L y = t ^ n • x) → ∀ Φ : N →ₛₗ[(algebraMap A (Localization.Away t)).comp φ] LocalizedModule (Submonoid.powers t) N, (∀ x, IsFrac t (Φ x) (L (u x)) a) → SemiBC Φ := by
  first | exact @GlobalTheory.BSP.semiBC_localized | exact GlobalTheory.BSP.semiBC_localized | (intros; apply GlobalTheory.BSP.semiBC_localized <;> assumption)
