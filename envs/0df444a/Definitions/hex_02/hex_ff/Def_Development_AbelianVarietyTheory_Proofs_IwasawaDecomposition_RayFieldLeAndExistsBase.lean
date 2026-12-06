-- Prove2me | Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBase
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:10:56.542117+00:00
-- url     : https://prove2.me/theorems/02ffbcc1-43d1-524c-bbbe-55c1cea154af
-- title:
--   Ray Field Le And Exists Base
-- statement:
--   Definitions and structural lemmas for Ray Field Le And Exists Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayFieldLeAndExistsBase.lean

import Mathlib
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmTypeNormGeneratorOfKummerFieldLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.BaseExt
  GlobalTheory.Mem.FieldsEx
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.KsBase
end GlobalTheory.Mem.KsBase
end


