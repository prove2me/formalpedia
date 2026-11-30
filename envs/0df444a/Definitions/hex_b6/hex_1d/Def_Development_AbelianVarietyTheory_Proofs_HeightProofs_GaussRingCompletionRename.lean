-- Prove2me | Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T21:40:10.801221+00:00
-- url     : https://prove2.me/theorems/b61d2aac-40ea-5663-9e46-b63d9840bc59
-- title:
--   Gauss Ring Completion Rename
-- statement:
--   Definitions and structural lemmas for Gauss Ring Completion Rename, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/GaussRingCompletionRename.lean

import Mathlib
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_ab.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAD
import Definitions.hex_bc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsMvPolynomialSubMapMem
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open scoped TensorProduct
namespace GlobalTheory.GaussCompletion
open IsLocalRing
section
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))
end
end GlobalTheory.GaussCompletion


