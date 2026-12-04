-- Prove2me | Definitions.hex_1b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdIffDvdCoeffBreuilKisin
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdIffDvdCoeffBreuilKisin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:38:43.965846+00:00
-- url     : https://prove2.me/theorems/1bac3ccf-bba9-5d34-96af-8f39354b64ec
-- title:
--   Dvd Iff Dvd Coeff Breuil Kisin
-- statement:
--   Definitions and structural lemmas for Dvd Iff Dvd Coeff Breuil Kisin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdIffDvdCoeffBreuilKisin.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopologicalBasisBasicFactsStatement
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


