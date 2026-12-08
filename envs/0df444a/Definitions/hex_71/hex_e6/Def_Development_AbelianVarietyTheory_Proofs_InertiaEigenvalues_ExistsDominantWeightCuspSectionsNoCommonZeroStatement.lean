-- Prove2me | Definitions.hex_71.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDominantWeightCuspSectionsNoCommonZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDominantWeightCuspSectionsNoCommonZeroStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T04:22:08.963582+00:00
-- url     : https://prove2.me/theorems/71e6f5c8-7711-5f97-b02a-d6d54c2e0d7c
-- title:
--   Exists Dominant Weight Cusp Sections No Common Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Dominant Weight Cusp Sections No Common Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDominantWeightCuspSectionsNoCommonZeroStatement.lean

import Mathlib
import Definitions.hex_a3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDominantWeightCuspSectionsNoCommonZero
import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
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


