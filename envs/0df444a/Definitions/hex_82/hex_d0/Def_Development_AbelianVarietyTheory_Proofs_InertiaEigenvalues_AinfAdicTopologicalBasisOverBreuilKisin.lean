-- Prove2me | Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisin
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisin
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:56:02.482489+00:00
-- url     : https://prove2.me/theorems/82d06fbb-8eac-5ff7-bcf4-1425ce7cb493
-- title:
--   Ainf Adic Topological Basis Over Breuil Kisin
-- statement:
--   Definitions and structural lemmas for Ainf Adic Topological Basis Over Breuil Kisin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfAdicTopologicalBasisOverBreuilKisin.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFactsStatement
import Definitions.hex_d6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealSpanPrimeVariableBasisStatement
import Definitions.hex_d2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOfPowLeOfPowLeSameAdicTopologyStatement
import Definitions.hex_23.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfSpanOfStrictStatement
import Definitions.hex_95.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictIndepPowOfRegularPairStatement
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
namespace GlobalTheory.BSP.AinfTopBasis
end GlobalTheory.BSP.AinfTopBasis


