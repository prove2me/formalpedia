-- Prove2me | Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBaseRingToClosedDiscJPowSmall
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBaseRingToClosedDiscJPowSmall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T07:16:16.550491+00:00
-- url     : https://prove2.me/theorems/688fb0a4-08d1-5e47-a437-f3fca622f24c
-- title:
--   Norm Base Ring To Closed Disc JPow Small
-- statement:
--   Definitions and structural lemmas for Norm Base Ring To Closed Disc JPow Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormBaseRingToClosedDiscJPowSmall.lean

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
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
noncomputable section
namespace GlobalTheory.BSP.DiscSmall
def ballIdeal (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0) (r : ℝ) : Ideal A :=
  Submodule.comap (Algebra.linearMap A (PreDisc l u ρ)) (ball l u ρ r)
end GlobalTheory.BSP.DiscSmall


