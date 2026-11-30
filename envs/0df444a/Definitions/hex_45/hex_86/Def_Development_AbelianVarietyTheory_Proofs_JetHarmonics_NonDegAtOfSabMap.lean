-- Prove2me | Definitions.hex_45.hex_86.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegAtOfSabMap
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegAtOfSabMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:08:08.652205+00:00
-- url     : https://prove2.me/theorems/45868c14-d5d6-5ae9-bb3e-7f07a5f54dac
-- title:
--   Non Deg At Of Sab Map
-- statement:
--   Definitions and structural lemmas for Non Deg At Of Sab Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegAtOfSabMap.lean

import Mathlib
import Definitions.hex_2f.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Jets_CubWeilOneIffPairOne
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AlphaPair
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
def cobCube {A U : Type} [CommGroup A] [CommGroup U] (h : A → U) (x x' y : A) : U :=
  h (x * x' * y) * (h (x * x'))⁻¹ * (h (x * y))⁻¹ * (h (x' * y))⁻¹ * h x * h x' * h y * (h 1)⁻¹
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
end GlobalTheory.AlphaPair


