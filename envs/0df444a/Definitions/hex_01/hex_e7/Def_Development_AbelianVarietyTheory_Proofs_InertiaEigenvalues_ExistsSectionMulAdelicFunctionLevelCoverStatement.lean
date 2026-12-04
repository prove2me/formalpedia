-- Prove2me | Definitions.hex_01.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSectionMulAdelicFunctionLevelCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSectionMulAdelicFunctionLevelCoverStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:17:39.353902+00:00
-- url     : https://prove2.me/theorems/01e7744c-5049-5bcb-bc95-8d1b18820b20
-- title:
--   Exists Section Mul Adelic Function Level Cover Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Mul Adelic Function Level Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSectionMulAdelicFunctionLevelCoverStatement.lean

import Mathlib
import Definitions.hex_98.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSectionMulAdelicFunctionLevelCover
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.Member
open scoped TensorProduct Matrix
open GlobalTheory.CompRat


