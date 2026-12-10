-- Prove2me | Definitions.hex_f5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LargeBaseRayCondition
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_LargeBaseRayCondition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T17:01:59.530137+00:00
-- url     : https://prove2.me/theorems/f53f4cc6-999a-5d68-924a-60bca49f0aa9
-- title:
--   Large Base Ray Condition
-- statement:
--   Definitions and structural lemmas for Large Base Ray Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LargeBaseRayCondition.lean

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CardKPNeZero
import Definitions.hex_4f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFinsetContainsRayField
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_9d.Thm_Formalism_LatticeBaseChangeAlt_BQuot_levels
import Theorems.hex_92.hex_e0.Thm_Formalism_MainNotions_Gaps_T0_SumDat_Ok_levels
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_cf.hex_76.Thm_GlobalTheory_Plug_TwistLevels_levels_bounded
import Theorems.hex_23.hex_86.Thm_GlobalTheory_RayOnto_exists_finset_containsRayField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Plug.RayLarge
open Formalism.L2.Host
def raySet (hR : GlobalTheory.NT.RayField) (P : Pre) (M : ℕ) : Finset ℂ :=
  if h : M ≠ 0 then Classical.choose (GlobalTheory.RayOnto.exists_finset_containsRayField hR P M h) else ∅
def levels (P : Pre) (f : Fr P) (Ξ : Set (HChar P.host.E)) : Finset ℕ :=
  Classical.choose (GlobalTheory.Plug.TwistLevels.levels_bounded P f Ξ)
def raySets (hR : GlobalTheory.NT.RayField) (P : Pre) (f : Fr P) (Ξ : Set (HChar P.host.E)) : Finset ℂ :=
  (levels P f Ξ).biUnion (raySet hR P)
end GlobalTheory.Plug.RayLarge
end


