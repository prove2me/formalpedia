-- Prove2me | Definitions.hex_65.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPhiContractionDiscStep
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPhiContractionDiscStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:58:36.0747+00:00
-- url     : https://prove2.me/theorems/658d012c-8a8c-563b-a240-6cc24db39ba3
-- title:
--   Exists Phi Contraction Disc Step
-- statement:
--   Definitions and structural lemmas for Exists Phi Contraction Disc Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPhiContractionDiscStep.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFactsStatement
import Definitions.hex_95.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsClosedDiscExtensionOfPowDvdStatement
import Definitions.hex_20.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBaseRingToClosedDiscJPowSmallStatement
import Definitions.hex_66.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinDivClosedDiscOfTopBasisStatement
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
namespace GlobalTheory.BSP
end GlobalTheory.BSP


