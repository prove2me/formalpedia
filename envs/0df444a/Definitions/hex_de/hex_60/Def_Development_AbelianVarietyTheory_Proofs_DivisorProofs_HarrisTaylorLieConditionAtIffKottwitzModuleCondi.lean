-- Prove2me | Definitions.hex_de.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionAtIffKottwitzModuleCondi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionAtIffKottwitzModuleCondi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T23:01:40.505023+00:00
-- url     : https://prove2.me/theorems/de60f803-46c8-58e8-a2b1-c67d08931fc0
-- title:
--   Harris Taylor Lie Condition At Iff Kottwitz Module Condi
-- statement:
--   Definitions and structural lemmas for Harris Taylor Lie Condition At Iff Kottwitz Module Condi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionAtIffKottwitzModuleCondi.lean

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
noncomputable section
namespace GlobalTheory.UPel.HT.LieLin
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.PullbackSections
attribute [local instance] Over.cartesianMonoidalCategory
section
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {S : Scheme.{0}}
  {A : Over S} [GrpObj A] [IsCommMonObj A] {R' : Type} [CommRing R'] (x : Sp R' ⟶ S)
end
end GlobalTheory.UPel.HT.LieLin


