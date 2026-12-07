-- Prove2me | Definitions.hex_0b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FCrystalHomEqOfEtaleRealisationPerfectPrism
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FCrystalHomEqOfEtaleRealisationPerfectPrism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:56:18.37422+00:00
-- url     : https://prove2.me/theorems/0b22e7f5-5e86-57dd-955b-63fa9aa9c222
-- title:
--   FCrystal Hom Eq Of Etale Realisation Perfect Prism
-- statement:
--   Definitions and structural lemmas for FCrystal Hom Eq Of Etale Realisation Perfect Prism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FCrystalHomEqOfEtaleRealisationPerfectPrism.lean

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_35.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinDatumStatement
import Definitions.hex_b0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalHomExtBreuilKisinPrismStatement
import Definitions.hex_f0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDatumStructureMapInjectiveStatement
import Definitions.hex_12.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemiBCInjectiveOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
namespace GlobalTheory.BSP
end GlobalTheory.BSP


