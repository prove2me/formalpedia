-- Prove2me | Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T19:13:39.94906+00:00
-- url     : https://prove2.me/theorems/14355ee8-777b-5ce8-aaea-eb281c7629b9
-- title:
--   Theta Trace Orthogonality
-- statement:
--   Definitions and structural lemmas for Theta Trace Orthogonality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaTraceOrthogonality.lean

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.TraceOrth
section Characters
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {Y : Scheme.{0}} {x x' : Y ⟶ S}
def cf {Z : Scheme.{0}} (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) : Γ(Y, ⊤) →+* Z.presheaf.stalk z :=
  (Z.presheaf.germ ⊤ z trivial).hom.comp (Scheme.Hom.appTop (X := Z) (Y := Y) (r ≫ (fst (Over.mk x) A).left)).hom
def cu {Z : Scheme.{0}} (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) : Γ(Y, ⊤)ˣ →* (Z.presheaf.stalk z)ˣ :=
  Units.map (cf r z).toMonoidHom
variable {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {p : ℕ}
  (β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))) (β₀ : LB.Gen (isoLB A L (mulT A (Over.mk x) p).left ((p : ℤ) ^ 2)))
def gam {Z : Scheme.{0}} (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) (J : (Z ⟶ A.left) → L.L.ι) :
    (Z.presheaf.stalk z)ˣ := val β₀ r z J * (val β r z J)⁻¹
variable {β β₀}
end Characters
section Points
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {Y : Scheme.{0}} {x x' : Y ⟶ S}
def pt {Z : Scheme.{0}} {y : Z ⟶ S} (t : Z ⟶ Y) (h : t ≫ x = y) (a : Over.mk y ⟶ A) : Z ⟶ (Over.mk x ⊗ A).left :=
  (lift (Over.homMk t h : Over.mk y ⟶ Over.mk x) a).left
section
variable {Z : Scheme.{0}} {y : Z ⟶ S} (t : Z ⟶ Y) (h : t ≫ x = y)
omit [GrpObj A]
end
section
variable {Z : Scheme.{0}} {y : Z ⟶ S} (t : Z ⟶ Y) (h : t ≫ x = y)
end
def IsHomT (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) : Prop :=
  ∀ (Z : Scheme.{0}) (y y' : Z ⟶ S) (t : Z ⟶ Y) (h : t ≫ x = y) (h' : t ≫ x' = y'),
    ∃ φ : (Over.mk y ⟶ A) →* (Over.mk y' ⟶ A), ∀ a, pt t h a ≫ Ψ = pt t h' (φ a)
variable {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left}
end Points
section Fibres
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {K : Type} [CommRing K]
variable {x x' x'' : Sp K ⟶ Xo.X}
end Fibres
section Sum
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {Y : Scheme.{0}} {x x' : Y ⟶ S}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk x' ⊗ A).left ⟶ (Over.mk x ⊗ A).left}
abbrev rv (L : RigLB A) {Z : Scheme.{0}} (q : Z ⟶ S) (z : Z) (J : (Z ⟶ A.left) → L.L.ι) : (Z.presheaf.stalk z)ˣ :=
  val (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rig q z J
variable {p : ℕ} {β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))}
  {β₀ : LB.Gen (isoLB A L (mulT A (Over.mk x) p).left ((p : ℤ) ^ 2))}
  {Ψ₄ : (Over.mk x' ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {k : ℤ} {β₄ : LB.Gen (isoLB A L Ψ₄ k)}
end Sum
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {K : Type} [Field K] {x x' : Sp K ⟶ Xo.X}
end Main
end GlobalTheory.TraceOrth


