-- Prove2me | Definitions.hex_e9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStablePrismHomOfFiniteProductComponents
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStablePrismHomOfFiniteProductComponents
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:04.048599+00:00
-- url     : https://prove2.me/theorems/e9a4d5d9-1b44-55e0-9242-3aabff2a0e68
-- title:
--   Is Stable Prism Hom Of Finite Product Components
-- statement:
--   Definitions and structural lemmas for Is Stable Prism Hom Of Finite Product Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsStablePrismHomOfFiniteProductComponents.lean

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismHomMapIdealEqStatement
import Definitions.hex_92.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProductOrientedBoundedPrismsStatement
import Definitions.hex_e8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomIsPushoutOfPiComponentsStatement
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
namespace GlobalTheory.ProdStable
end GlobalTheory.ProdStable


