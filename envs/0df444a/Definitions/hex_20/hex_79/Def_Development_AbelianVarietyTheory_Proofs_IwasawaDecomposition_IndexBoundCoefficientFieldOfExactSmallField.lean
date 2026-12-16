-- Prove2me | Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndexBoundCoefficientFieldOfExactSmallField
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndexBoundCoefficientFieldOfExactSmallField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:47:15.768487+00:00
-- url     : https://prove2.me/theorems/20799449-0d70-57d2-9332-ff9a7a16e79e
-- title:
--   Index Bound Coefficient Field Of Exact Small Field
-- statement:
--   Definitions and structural lemmas for Index Bound Coefficient Field Of Exact Small Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndexBoundCoefficientFieldOfExactSmallField.lean

import Mathlib
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldTies
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LargeFor
import Definitions.hex_60.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOneMemOfIsRayFieldIn
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContainsRayFieldSub
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfOrderDvd
import Definitions.hex_48.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFieldDegreeRootDiscrBoundedByRingPolynomialStatement
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.AtMember
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.AtMember
open GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
end GlobalTheory.AtMember
end


