-- Prove2me | Definitions.hex_87.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearProjectiveModuleCompose
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearProjectiveModuleCompose
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:45:55.075022+00:00
-- url     : https://prove2.me/theorems/8713c5ee-4553-512a-b5cb-7720257e24b5
-- title:
--   Semilinear Projective Module Compose
-- statement:
--   Definitions and structural lemmas for Semilinear Projective Module Compose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemilinearProjectiveModuleCompose.lean

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeIffIsBaseChangeStatement
import Definitions.hex_78.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfBijectiveBaseChangeQuotientJacobsonStatement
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
namespace GlobalTheory.BSP.BCCancel
variable {R S T X Y : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
  [IsScalarTower R S T] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
end GlobalTheory.BSP.BCCancel
namespace GlobalTheory.BSP.BCCancel
end GlobalTheory.BSP.BCCancel
namespace GlobalTheory.BSP
end GlobalTheory.BSP


