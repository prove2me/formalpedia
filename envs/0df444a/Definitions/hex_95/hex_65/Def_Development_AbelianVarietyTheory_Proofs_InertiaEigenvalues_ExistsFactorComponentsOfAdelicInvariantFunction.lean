-- Prove2me | Definitions.hex_95.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFactorComponentsOfAdelicInvariantFunction
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFactorComponentsOfAdelicInvariantFunction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:04:22.219097+00:00
-- url     : https://prove2.me/theorems/95650a20-999c-5611-a49f-14e0cdec4574
-- title:
--   Exists Factor Components Of Adelic Invariant Function
-- statement:
--   Definitions and structural lemmas for Exists Factor Components Of Adelic Invariant Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFactorComponentsOfAdelicInvariantFunction.lean

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_45.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRatFinCongOfMarks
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
namespace GlobalTheory.CompFactor
end GlobalTheory.CompFactor


