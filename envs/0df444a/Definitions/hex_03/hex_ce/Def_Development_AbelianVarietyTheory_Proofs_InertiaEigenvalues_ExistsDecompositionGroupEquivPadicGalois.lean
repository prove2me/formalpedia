-- Prove2me | Definitions.hex_03.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionGroupEquivPadicGalois
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionGroupEquivPadicGalois
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:59:18.777993+00:00
-- url     : https://prove2.me/theorems/03ce8166-b8d8-52ed-b536-d62cbb508416
-- title:
--   Exists Decomposition Group Equiv Padic Galois
-- statement:
--   Definitions and structural lemmas for Exists Decomposition Group Equiv Padic Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDecompositionGroupEquivPadicGalois.lean

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
import Definitions.hex_2b.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_MemSpanLIff
import Definitions.hex_47.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_MemIntegralClosureIffMemBall
import Definitions.hex_cc.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_ExistsDen
import Definitions.hex_6e.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_IsEquivAdicAbvNormAbv
import Definitions.hex_aa.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_SpanLIsMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.DecGalois
end GlobalTheory.DecGalois


