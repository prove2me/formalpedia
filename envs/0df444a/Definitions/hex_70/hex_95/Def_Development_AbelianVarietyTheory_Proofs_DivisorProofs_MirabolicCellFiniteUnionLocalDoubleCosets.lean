-- Prove2me | Definitions.hex_70.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MirabolicCellFiniteUnionLocalDoubleCosets
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MirabolicCellFiniteUnionLocalDoubleCosets
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:50:24.89567+00:00
-- url     : https://prove2.me/theorems/709522a8-54d3-5ca7-8fbf-a18cf7f93371
-- title:
--   Mirabolic Cell Finite Union Local Double Cosets
-- statement:
--   Definitions and structural lemmas for Mirabolic Cell Finite Union Local Double Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MirabolicCellFiniteUnionLocalDoubleCosets.lean

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
noncomputable section
namespace GlobalTheory.JSW.MirPatch.Decomp
open GlobalTheory.JSW GlobalTheory.SmGL Topology
variable {E : Type} [Field E] [NumberField E]
variable [IsTotallyComplex E]
end GlobalTheory.JSW.MirPatch.Decomp
namespace GlobalTheory.JSW.MirPatch
open GlobalTheory.JSW GlobalTheory.SmGL Decomp
end GlobalTheory.JSW.MirPatch


