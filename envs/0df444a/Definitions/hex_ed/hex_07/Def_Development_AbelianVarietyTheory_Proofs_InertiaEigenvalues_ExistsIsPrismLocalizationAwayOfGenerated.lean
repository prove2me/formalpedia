-- Prove2me | Definitions.hex_ed.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrismLocalizationAwayOfGenerated
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrismLocalizationAwayOfGenerated
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:37:47.452137+00:00
-- url     : https://prove2.me/theorems/ed076447-409d-51b9-a1b0-999b682674ce
-- title:
--   Exists Is Prism Localization Away Of Generated
-- statement:
--   Definitions and structural lemmas for Exists Is Prism Localization Away Of Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsPrismLocalizationAwayOfGenerated.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_18.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyCompletedLocalizationPrismStatement
import Definitions.hex_c2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismHomMapIdealEqStatement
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
namespace GlobalTheory.BSP
variable {l : ℕ} {R : Type} [CommRing R]
end GlobalTheory.BSP


