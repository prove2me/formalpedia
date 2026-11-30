-- Prove2me | Definitions.hex_7e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldDegreeLeAndRootDiscrBound
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldDegreeLeAndRootDiscrBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:10.524282+00:00
-- url     : https://prove2.me/theorems/7e8e951b-c0ef-54d3-8848-fb1066c93ceb
-- title:
--   Ray Class Field Degree Le And Root Discr Bound
-- statement:
--   Definitions and structural lemmas for Ray Class Field Degree Le And Root Discr Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayClassFieldDegreeLeAndRootDiscrBound.lean

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
namespace GlobalTheory.Mem.Fld.RaySize
end GlobalTheory.Mem.Fld.RaySize


