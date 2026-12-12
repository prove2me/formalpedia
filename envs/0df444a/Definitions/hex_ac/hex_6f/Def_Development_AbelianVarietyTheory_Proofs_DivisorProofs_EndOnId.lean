-- Prove2me | Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:03:46.191543+00:00
-- url     : https://prove2.me/theorems/ac6f6529-15a1-5a91-895e-2ac8429d3d7a
-- title:
--   End On Id
-- statement:
--   Definitions and structural lemmas for End On Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndOnId.lean

import Mathlib
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZHAbove
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
namespace GlobalTheory.Poinc.Sep.Spz
section Two
variable {B : Scheme.{0}} (H : Over B) [GrpObj H]
  {V₁ : Type} [CommRing V₁] [IsDomain V₁] [IsLocalRing V₁] {D₁ : DegData V₁ (maximalIdeal V₁)}
  {A₁ : PolAV (Sp (FractionRing V₁))} {G₁ : Over (Sp V₁)} [GrpObj G₁] [IsCommMonObj G₁]
  {V₂ : Type} [CommRing V₂] [IsDomain V₂] [IsLocalRing V₂] {D₂ : DegData V₂ (maximalIdeal V₂)}
  {A₂ : PolAV (Sp (FractionRing V₂))} {G₂ : Over (Sp V₂)} [GrpObj G₂] [IsCommMonObj G₂]
def Spread₂ (U₁ : Unif (maximalIdeal V₁) D₁ A₁ G₁) (ξ₁ : Sp V₁ ⟶ B) (β₁ : G₁.left ⟶ H.left)
    (U₂ : Unif (maximalIdeal V₂) D₂ A₂ G₂) (ξ₂ : Sp V₂ ⟶ B) (β₂ : G₂.left ⟶ H.left)
    (ρ : D₂.toPre.X →+ D₁.toPre.X) : Prop :=
  ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (ψ : Sp W ⟶ B)
    (GW : Over (Sp W)) (_ : GrpObj GW) (_ : IsCommMonObj GW) (φW : GW.left ⟶ H.left)
    (j : splitTorus (Sp W) D₁.toPre.X ⟶ GW)
    (Ω : Type) (_ : Field Ω) (α : W →+* Ω) (b₁ : V₁ →+* Ω) (hb₁ : ∀ x ∈ maximalIdeal V₁ ^ (0 + 1), b₁ x = 0)
    (GΩ : Over (Sp Ω)) (_ : GrpObj GΩ) (n : GΩ.left ⟶ GW.left) (hn : IsGrpPullback GΩ GW (spMap α) n)
    (n₁ : GΩ.left ⟶ G₁.left) (hn₁ : IsGrpPullback GΩ G₁ (spMap b₁) n₁)
    (κ : Type) (_ : Field κ) (c : W →+* κ) (b₂ : V₂ →+* κ) (hb₂ : ∀ x ∈ maximalIdeal V₂ ^ (0 + 1), b₂ x = 0)
    (Gκ : Over (Sp κ)) (_ : GrpObj Gκ) (m : Gκ.left ⟶ GW.left) (hm : IsGrpPullback Gκ GW (spMap c) m)
    (m₂ : Gκ.left ⟶ G₂.left) (hm₂ : IsGrpPullback Gκ G₂ (spMap b₂) m₂),
    IsGrpPullback GW H ψ φW ∧ IsMonHom j ∧ Function.Injective α ∧ IsLocalHom c ∧
      spMap α ≫ ψ = spMap b₁ ≫ ξ₁ ∧ spMap c ≫ ψ = spMap b₂ ≫ ξ₂ ∧ n ≫ φW = n₁ ≫ β₁ ∧ m ≫ φW = m₂ ≫ β₂ ∧
      GlobalTheory.TorusPart.pullTorus hn j = GlobalTheory.TorusPart.gtTorus (U₁.gt 0) hb₁ hn₁ ∧
      GlobalTheory.TorusPart.pullTorus hm j = GlobalTheory.SplitTorus.torusMap _ ρ ≫ GlobalTheory.TorusPart.gtTorus (U₂.gt 0) hb₂ hm₂
def TorAt (U : Unif (maximalIdeal V₁) D₁ A₁ G₁) (F : Type) [Field F] [Algebra (FractionRing V₁) F] (k : ℕ) (z : F)
    (c : D₁.toPre.X →+ ℤ) (x : TFK (R := V₁) F ⟶ A₁.A) : Prop :=
  ∃ (τ : Multiplicative D₁.toPre.X →* Fˣ) (q : QkPt D₁.toPre F k),
    (∀ χ, (τ (Multiplicative.ofAdd χ) : F) = z ^ c χ) ∧ q.y = 0 ∧ IsTor τ q.g ∧ QkToAkU U.toUnifPre F k q x
end Two
section Model
open Classical
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J} (FinalForm : ZHOut ρ M U₀ EE)
def EndOn (f : ρ.P.A ⟶ ρ.P.A) (Fm : FinalForm.G ⟶ FinalForm.G) : Prop :=
  ((Over.pullback FinalForm.u₀).map f).left ≫ FinalForm.φ = FinalForm.φ ≫ Fm.left
def SecOn (a : S.Gam) (Wo : M.Z.Opens) (h : Wo.toScheme ⟶ FinalForm.G.left) : Prop :=
  h ≫ FinalForm.G.hom = Wo.ι ∧
    ∀ (x : Sp Ω ⟶ Wo.toScheme) (x' : Sp Ω ⟶ pullback ρ.P.A.hom FinalForm.u₀), x ≫ Wo.ι = M.pt → x' ≫ FinalForm.φ ≫ FinalForm.G.hom = M.pt →
      x' ≫ pullback.fst _ _ = spMap S.R.val.toRingHom ≫ (ρ.pt a).left → x ≫ h = x' ≫ FinalForm.φ
def Link {T : Scheme.{0}} (x : T ⟶ M.Z) (u : T ⟶ Sp S.R) (A : Over T) [GrpObj A] (φ : A.left ⟶ ρ.P.A.left)
    (gm : A.left ⟶ FinalForm.G.left) : Prop :=
  IsGrpPullback A FinalForm.G x gm ∧
    (∀ (f : ρ.P.A ⟶ ρ.P.A) (Fm : FinalForm.G ⟶ FinalForm.G), EndOn FinalForm f Fm → ∀ (T' : Scheme.{0}) (p p' : T' ⟶ A.left),
      p' ≫ A.hom = p ≫ A.hom → p' ≫ φ = p ≫ φ ≫ f.left → p' ≫ gm = p ≫ gm ≫ Fm.left) ∧
    ∀ (a : S.Gam) (Wo : M.Z.Opens) (h : Wo.toScheme ⟶ FinalForm.G.left), SecOn FinalForm a Wo h →
      ∀ (T' : Scheme.{0}) (p : T' ⟶ A.left) (x' : T' ⟶ Wo.toScheme), x' ≫ Wo.ι = p ≫ A.hom ≫ x →
        p ≫ φ = p ≫ A.hom ≫ u ≫ (ρ.pt a).left → p ≫ gm = x' ≫ h
end Model
end GlobalTheory.Poinc.Sep.Spz


