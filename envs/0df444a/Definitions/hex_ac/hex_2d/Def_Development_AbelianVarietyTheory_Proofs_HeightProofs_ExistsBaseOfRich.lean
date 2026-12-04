-- Prove2me | Definitions.hex_ac.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBaseOfRich
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBaseOfRich
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:54:47.044459+00:00
-- url     : https://prove2.me/theorems/ac2df1cc-8151-5543-b62e-243e54cd43a5
-- title:
--   Exists Base Of Rich
-- statement:
--   Definitions and structural lemmas for Exists Base Of Rich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsBaseOfRich.lean

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.BaseExt
namespace GlobalTheory.FieldSize
def toComap (F K : IntermediateField ℚ ℂ) (h : F ≤ K) : F →+* (F.comap K.val : IntermediateField ℚ K) :=
  (IntermediateField.inclusion h : F →+* K).codRestrict (F.comap K.val) fun x => x.2
end GlobalTheory.FieldSize
end


