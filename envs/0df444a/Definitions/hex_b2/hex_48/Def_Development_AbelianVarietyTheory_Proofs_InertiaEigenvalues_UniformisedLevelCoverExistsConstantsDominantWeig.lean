-- Prove2me | Definitions.hex_b2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformisedLevelCoverExistsConstantsDominantWeig
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformisedLevelCoverExistsConstantsDominantWeig
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:01:58.410036+00:00
-- url     : https://prove2.me/theorems/b2487e67-72cf-5133-b6a9-1fe65178cd26
-- title:
--   Uniformised Level Cover Exists Constants Dominant Weig
-- statement:
--   Definitions and structural lemmas for Uniformised Level Cover Exists Constants Dominant Weig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UniformisedLevelCoverExistsConstantsDominantWeig.lean

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_d1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitConstantCoverPullbackReadingStatement
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverComponentOverBaseComponentRationalIsometryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
namespace GlobalTheory.CoverRead.Cover
end GlobalTheory.CoverRead.Cover


