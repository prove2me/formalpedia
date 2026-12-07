-- Prove2me | Definitions.hex_5f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinComparisonUnitCocycleEveryPrism
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinComparisonUnitCocycleEveryPrism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:27:53.900094+00:00
-- url     : https://prove2.me/theorems/5fa02f25-ccbf-5d5a-90ce-4b4bba95d417
-- title:
--   Breuil Kisin Comparison Unit Cocycle Every Prism
-- statement:
--   Definitions and structural lemmas for Breuil Kisin Comparison Unit Cocycle Every Prism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinComparisonUnitCocycleEveryPrism.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_99.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinCoproductUnitCocycleIdentitiesStatement
import Definitions.hex_4e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinPrismCoproductStatement
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOrientedPrismUniformizerFrameBreuilKisinHomStatement
import Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopesAdicTopologicalBasisStatement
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
namespace GlobalTheory.BSP.StratCocycle
variable {l : ℕ} {R : Type} [CommRing R]
end GlobalTheory.BSP.StratCocycle


