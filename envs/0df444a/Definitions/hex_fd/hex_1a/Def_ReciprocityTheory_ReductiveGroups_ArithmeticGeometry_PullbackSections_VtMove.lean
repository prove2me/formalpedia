-- Prove2me | Definitions.hex_fd.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_VtMove
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_VtMove
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T21:30:54.833653+00:00
-- url     : https://prove2.me/theorems/fd1a900f-5169-5090-85ff-cf17496d0190
-- title:
--   Vt Move
-- statement:
--   Definitions and structural lemmas for Vt Move, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMove.lean

import Definitions.hex_0f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTie
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_cc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_MixEnd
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
section Pmaps
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
end Pmaps
section Pts
def Uτ : Over.mk (T.hom ≫ f) ⟶ T₀ := Over.homMk τ hτ
def liftPt (x₀ : T₀ ⟶ G) : T ⟶ A :=
  Over.homMk (hp.1.lift (τ ≫ x₀.left) T.hom (by rw [Category.assoc, Over.w x₀, hτ])) (hp.1.lift_snd _ _ _)
end Pts
section Twist
end Twist
section TwistMove
variable {L₀ : LB G.left} {L₁ : LB A.left}
def TieT (w : LB.Iso L₁ (L₀.pull φ)) (k : ℤ) (s₀ : LB.Sec (LPow G L₀ k T₀)) (s : LB.Sec (LPow A L₁ k T)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J₀ : (Z ⟶ G.left) → L₀.ι) (J : (Z ⟶ A.left) → L₁.ι),
    Good L₀ z J₀ → Good L₁ z J →
    sval s₀ (r ≫ (psiO hp τ hτ).left) z J₀ =
      ((gw w (r ≫ (snd T A).left) z (J₀ ((r ≫ (snd T A).left) ≫ φ)) (J (r ≫ (snd T A).left))) ^ k).val *
        sval s r z J
end TwistMove
section MulMove
end MulMove
end ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove


