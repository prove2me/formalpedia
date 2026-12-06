-- Prove2me | Definitions.hex_47.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NeronLieSeminegative_355d5759aef63f0e
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NeronLieSeminegative_355d5759aef63f0e
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:15:44.997562+00:00
-- url     : https://prove2.me/theorems/4716b011-7b85-58e7-b591-873c4a510f23
-- title:
--   Neron Lie Seminegative
-- statement:
--   Definitions and structural lemmas for Neron Lie Seminegative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/NeronLieSeminegative.lean

import Mathlib
import Definitions.hex_06.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoFromNormalization
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Published
open GlobalTheory.NeronCurve
def NeronLieSeminegative : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)], IsCurve k C →
    ∀ (K : Type) [Field K] (x : Sp K ⟶ C), IsGen x →
    ∀ (A : Over (Sp K)) [GrpObj A], IsAbelianScheme A →
    ∀ (N : Over C) [GrpObj N] (φ : A.left ⟶ N.left), IsGrpPullback A N x φ → IsNeron x N → SemiNeg k (Lie N)
end GlobalTheory.Published


