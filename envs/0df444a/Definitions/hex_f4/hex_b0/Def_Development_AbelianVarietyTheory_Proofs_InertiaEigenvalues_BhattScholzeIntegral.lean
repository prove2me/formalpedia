-- Prove2me | Definitions.hex_f4.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BhattScholzeIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BhattScholzeIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:23:44.737859+00:00
-- url     : https://prove2.me/theorems/f4b0c12e-3aa1-5a21-b7e4-3d21e3058e4e
-- title:
--   Bhatt Scholze Integral
-- statement:
--   Definitions and structural lemmas for Bhatt Scholze Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BhattScholzeIntegral.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRealisationIndepAinfModelStatement
import Definitions.hex_9f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticePrismaticFCrystalPerfectPrismStatement
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFCrystalHomOfEquivariantEtaleMapAinfStatement
import Definitions.hex_fa.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FCrystalHomEqOfEtaleRealisationPerfectPrismStatement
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
end GlobalTheory.BSP


