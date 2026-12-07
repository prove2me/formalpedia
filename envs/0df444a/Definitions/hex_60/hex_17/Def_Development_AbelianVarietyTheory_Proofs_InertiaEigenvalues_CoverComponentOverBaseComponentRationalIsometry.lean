-- Prove2me | Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverComponentOverBaseComponentRationalIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverComponentOverBaseComponentRationalIsometry
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:16:55.460405+00:00
-- url     : https://prove2.me/theorems/6017140f-7aad-59c6-8d30-c8376bb3fc37
-- title:
--   Cover Component Over Base Component Rational Isometry
-- statement:
--   Definitions and structural lemmas for Cover Component Over Base Component Rational Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoverComponentOverBaseComponentRationalIsometry.lean

import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_0f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoverDictionaryAdelicElementComponentStatement
import Definitions.hex_f5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseCoverFramesDifferByRationalIsometryStatement
import Definitions.hex_f5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalIsometryMapsFlagDomainFramesStatement
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverReadingEqPowMulMovedFrameReadingStatement
import Definitions.hex_1a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverComponentEqImpliesBaseComponentEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
namespace GlobalTheory.CoverFrame
end GlobalTheory.CoverFrame


