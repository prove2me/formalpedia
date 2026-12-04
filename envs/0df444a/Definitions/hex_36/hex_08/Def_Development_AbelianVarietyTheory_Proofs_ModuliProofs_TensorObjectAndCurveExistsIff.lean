-- Prove2me | Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TensorObjectAndCurveExistsIff
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_TensorObjectAndCurveExistsIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:29:40.357548+00:00
-- url     : https://prove2.me/theorems/3608cc57-feee-5e5e-b000-4a92e639c1e8
-- title:
--   Tensor Object And Curve Exists Iff
-- statement:
--   Definitions and structural lemmas for Tensor Object And Curve Exists Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TensorObjectAndCurveExistsIff.lean

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_cf.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_PositiveSignKForm
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_98.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHalfChar
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_25.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsExpPush
import Definitions.hex_ca.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHermFormCurve
import Definitions.hex_aa.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieMultTensorOfFinrank
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsTenBaseChange
import Definitions.hex_49.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllMapCancelAndSabMapCancel
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaUniformisationComplexAbelianVarieties
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
import Definitions.hex_f1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriodStatement
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtDvrOfCardTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_07.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCmEllipticCurveWithPeriodStatement
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CM.ExCompare
open GlobalTheory.IndefiniteRowSideFullHecke.PositiveSignKForm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
section Comparison₂
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n} {Pe : (FU.Di i).La →+ (Fin g → ℂ)}
  {hP : IsPeriod (FU.Di i) ty Pe}
end Comparison₂
section CMStatement
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n} {Pe : (FU.Di i).La →+ (Fin g → ℂ)}
  {hP : IsPeriod (FU.Di i) ty Pe}
def PointFirst (Z : CMLat hP D.p D.q) (k : IntermediateField ℚ ℂ) : Prop :=
  ∃ (K₁ : IntermediateField ℚ ℂ) (_ : NumberField K₁) (hk : KA l ≤ K₁) (ρ : 𝓞 K₁)
    (X : CMObj H K₁ ρ (algebraMap K₁ ℂ) D.p D.q) (y : Sp K₁ ⟶ Xo.X) (t₀ : SAB H (Sp K₁))
    (m : SABMap t₀ Xo.univ.t y) (m' : SABMap t₀ X.B.t (spMap (algebraMap (𝓞 K₁) K₁)))
    (gA : Bool → ℕ) (tyA : ∀ b, Fin (gA b) → (E →+* ℂ)) (PA : ∀ b, (Z.D₁ b).La →+ (Fin (gA b) → ℂ))
    (e : ∀ b, (Fin (gA b) → ℂ) → (Over.mk (spMap ((algebraMap K₁ ℂ).comp (algebraMap (𝓞 K₁) K₁))) ⟶ (X.A b).t.G))
    (F : ∀ j : Fin D.p ⊕ Fin D.q, (Fin (gA j.isLeft) → ℂ) →ₗ[ℂ] (Fin g → ℂ)),
    k ≤ K₁ ∧ ((ρ : K₁) : ℂ) = H.rt0 ∧ X.hh = Z.hh ∧
    y ≫ Xo.s = spMap (IntermediateField.inclusion hk).toRingHom ∧ spMap (algebraMap K₁ ℂ) ≫ y = FU.u i Pe ∧
    (∀ b, IsTypeFn H (Z.D₁ b).p (Z.D₁ b).q (tyA b) ∧ IsExp (X.A b) _ (Z.D₁ b) (tyA b) (PA b) (e b)) ∧
    (∀ j a, F j (PA _ a) = Pe (Z.f j a)) ∧
    ∀ (j : Fin D.p ⊕ Fin D.q) (z : Fin (gA j.isLeft) → ℂ) (x : Sp ℂ ⟶ t₀.G.left),
      x ≫ t₀.G.hom = spMap (algebraMap K₁ ℂ) →
      x ≫ m'.φ = (e _ z ≫ X.φ j).left → x ≫ m.φ = (FU.ex i Pe (F j z)).left
def PointSecond (Z : CMLat hP D.p D.q) (K' : IntermediateField ℚ ℂ) : Prop :=
  ∃ (K₁ : IntermediateField ℚ ℂ) (_ : NumberField K₁) (hK : KA l ≤ K₁) (ρ : 𝓞 K₁)
    (X : CMObj H K₁ ρ (algebraMap K₁ ℂ) D.p D.q) (y : Sp K₁ ⟶ Xo.X) (t : SAB H (Sp K₁))
    (m : SABMap t Xo.univ.t y) (n : SABMap t X.B.t (spMap (algebraMap (𝓞 K₁) K₁)))
    (eB : (Fin g → ℂ) → (Over.mk (spMap ((algebraMap K₁ ℂ).comp (algebraMap (𝓞 K₁) K₁))) ⟶ X.B.t.G)),
    K' ≤ K₁ ∧ algebraMap K₁ ℂ (ρ : K₁) = H.rt0 ∧
    y ≫ Xo.s = spMap (IntermediateField.inclusion hK).toRingHom ∧
    spMap (algebraMap K₁ ℂ) ≫ y = FU.u i Pe ∧
    (∀ z, ∃ x : Sp ℂ ⟶ t.G.left, x ≫ n.φ = (eB z).left ∧ x ≫ m.φ = (FU.ex i Pe z).left) ∧
    TiedToLattices Z X eB
end CMStatement
def PointFor (r : ℕ → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n)
    (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty Pe) (Z : CMLat hP D.p D.q)
    (k : IntermediateField ℚ ℂ), r (D.p + D.q) → FiniteDimensional ℚ k → PointSecond Z k
section Tensor
end Tensor
section TensorStatement
def TensorFirst (D : Datum H) (l : Level H) (k : IntermediateField ℚ ℂ) : Prop :=
  ∃ (K₁ : IntermediateField ℚ ℂ) (_ : NumberField K₁) (hk : KA l ≤ K₁) (ω : 𝓞 K₁) (C : Ell H (𝓞 K₁) ω) (ε : ℤˣ)
    (h : D.La → D.La → OK H) (T : PAT H (Sp (𝓞 K₁)))
    (o : Obj D l (baseKA l) (spMap (IntermediateField.inclusion hk).toRingHom)),
    k ≤ K₁ ∧ C.IsPrincipalAt ((algebraMap K₁ ℂ).comp (algebraMap (𝓞 K₁) K₁)) ∧
    IsKForm D ε h ∧ Nonempty (IsTen C D h T) ∧ Nonempty (SABMap o.t T.t (spMap (algebraMap (𝓞 K₁) K₁)))
variable {M : Type} [Field M] [NumberField M] {ω : 𝓞 M}
def Fits (D : Datum H) (C : Ell H (𝓞 M) ω) (σ : M →+* ℂ) : Prop :=
  ((D.q = 0 ∧ σ ((2 * ω - 1 : 𝓞 M) : M) = H.rt0) ∨ (D.p = 0 ∧ σ ((2 * ω - 1 : 𝓞 M) : M) = -H.rt0)) ∧
    C.IsPrincipalAt (σ.comp (algebraMap (𝓞 M) M))
def TensorSecond (D : Datum H) (l : Level H) (C : Ell H (𝓞 M) ω) (σ : M →+* ℂ) : Prop :=
  ∃ (ε : ℤˣ) (T : PAT H (Sp (𝓞 M))), IsPosSign D ε ∧ Nonempty (IsTen C D (kForm D ε) T) ∧
    ∃ (K₁ : IntermediateField ℚ ℂ) (hK : KA l ≤ K₁) (jM : M →+* K₁)
      (o : Obj D l (baseKA l) (spMap (IntermediateField.inclusion hK).toRingHom)),
      FiniteDimensional ℚ K₁ ∧ (algebraMap K₁ ℂ).comp jM = σ ∧
      Nonempty (SABMap o.t T.t (spMap (jM.comp (algebraMap (𝓞 M) M))))
end TensorStatement
def TensorForSomeCurve (r : ℕ → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H), r (D.p + D.q) →
    D.p = 0 ∨ D.q = 0 → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (ω : 𝓞 M) (C : Ell H (𝓞 M) ω) (σ : M →+* ℂ),
      Fits D C σ ∧ TensorSecond D l C σ
def CurveExists : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (_ : Level H), 1 ≤ D.p + D.q →
    D.p = 0 ∨ D.q = 0 → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (ω : 𝓞 M) (C : Ell H (𝓞 M) ω) (σ : M →+* ℂ),
      Fits D C σ
def CurveIndependent : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H), 1 ≤ D.p + D.q →
    ∀ (M : Type) [Field M] [NumberField M] (ω : 𝓞 M) (C : Ell H (𝓞 M) ω) (σ : M →+* ℂ)
      (M' : Type) [Field M'] [NumberField M'] (ω' : 𝓞 M') (C' : Ell H (𝓞 M') ω') (σ' : M' →+* ℂ),
      Fits D C σ → Fits D C' σ' → TensorSecond D l C σ → TensorSecond D l C' σ'
def FirstFor (r : ℕ → Prop) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H)
    (k : IntermediateField ℚ ℂ), r (D.p + D.q) → FiniteDimensional ℚ k → D.p = 0 ∨ D.q = 0 → TensorFirst D l k) ∧
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n)
    (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty Pe) (Z : CMLat hP D.p D.q)
    (k : IntermediateField ℚ ℂ), r (D.p + D.q) → FiniteDimensional ℚ k → PointFirst Z k
end GlobalTheory.CM.ExCompare
end


