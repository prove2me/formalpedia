-- Prove2me | Definitions.hex_62.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDuality
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDuality
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:10:26.339614+00:00
-- url     : https://prove2.me/theorems/625c69aa-8d9c-51d8-8d42-2b8525fd3985
-- title:
--   Integral Local Duality Of Local Tate Duality
-- statement:
--   Definitions and structural lemmas for Integral Local Duality Of Local Tate Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralLocalDualityOfLocalTateDuality.lean

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_4f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatibleSeqOfFiniteNonempty
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousQuotientTorsionBoundedStatement
import Definitions.hex_38.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeCompactPowSmulNhdsBasisStatement
import Definitions.hex_d3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousCocycleLiftOfCompatibleStatement
import Definitions.hex_7e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCocyclesQuotientPowSmulModuleStatement
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleCupNotCoboundaryFiniteLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal
open Formalism.NG (KO)
noncomputable section
namespace GlobalTheory.LocDualInt
end GlobalTheory.LocDualInt


