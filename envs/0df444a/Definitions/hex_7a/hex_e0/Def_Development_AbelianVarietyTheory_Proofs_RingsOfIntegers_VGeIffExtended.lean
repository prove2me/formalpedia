-- Prove2me | Definitions.hex_7a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VGeIffExtended
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VGeIffExtended
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T19:11:59.958899+00:00
-- url     : https://prove2.me/theorems/7ae03caf-fa81-520e-879d-ca3890aaac0d
-- title:
--   VGe Iff Extended
-- statement:
--   Definitions and structural lemmas for VGe Iff Extended, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/VGeIffExtended.lean

import Mathlib
import Definitions.hex_51.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NuChain
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricLiftActsRootOfUnityOnExpansions
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfPowEqOne
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FiniteLiftNu
open IsLocalRing ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange
section Fam
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {k : ℕ} {α : D.toPre.X}
variable {ϖ : V} (hϖ : Irreducible ϖ) {vK : AddValuation (FractionRing V) (WithTop ℚ)}
  (hK : ValOver ϖ (FractionRing V) vK) {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v)
include hϖ hK hv
end Fam
def Agree {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {m : X' ⟶ X} (w : LB.Iso L' (L.pull m)) (k : ℕ)
    {π : Y ⟶ X} (u : X' ⟶ Y) {p : Y' ⟶ X'} (x : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => p) (fun _ => (k : ℤ))))
    (s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => π) (fun _ => (k : ℤ)))) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (zp : Z ⟶ Y'), zp ≫ p = r →
    ∀ (z : Z) (J : (Z ⟶ X) → L.ι) (J' : (Z ⟶ X') → L'.ι), Good L z J → Good L' z J' →
      sval s (r ≫ u) z J = ((gv w r z (fun _ => J (r ≫ m)) (J' (r ≫ 𝟙 _))).val) ^ k * sval x zp z J'
end GlobalTheory.FiniteLiftNu


