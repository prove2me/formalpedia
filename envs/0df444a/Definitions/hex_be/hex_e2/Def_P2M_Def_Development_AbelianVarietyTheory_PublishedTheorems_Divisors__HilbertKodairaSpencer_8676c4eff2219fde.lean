-- Prove2me | Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:59:54.509919+00:00
-- url     : https://prove2.me/theorems/bee25ea4-0a6d-5463-a362-3c78c44383ea
-- title:
--   Hilbert Kodaira Spencer
-- statement:
--   Definitions and structural lemmas for Hilbert Kodaira Spencer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/HilbertKodairaSpencer.lean

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_1f.hex_d6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsRapoportOfBasis_2953127d8fedddfd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
def IsFineModuli {B : Type} [CommRing B] {M : Scheme.{0}} (s : M ⟶ Sp B) {N : ℕ} {U : Obj F 𝔠 M}
    (α : U.Level N) : Prop :=
  ∀ (S : Scheme.{0}) (t : S ⟶ Sp B) (X : Obj F 𝔠 S) (β : X.Level N),
    ∃! b : S ⟶ M, b ≫ s = t ∧ Obj.IsLevelPull β α b
def IsRelCI {B : Type} [CommRing B] {M : Scheme.{0}} (s : M ⟶ Sp B) (n : ℕ) : Prop :=
  (∀ (K : Type) [Field K] (t : Sp K ⟶ Sp B), topologicalKrullDim ↥(pullback s t) = n) ∧
    ∀ x : M, ∃ (V : M.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (c : ℕ) (g : Fin c → MvPolynomial (Fin (c + n)) B)
      (e : Γ(M, V) ≃+* MvPolynomial (Fin (c + n)) B ⧸ Ideal.span (Set.range g)),
      ∀ b : B, e (constFn s V b) = Ideal.Quotient.mk _ (MvPolynomial.C b)
def Obj.IsLinearKS {R : Type} [CommRing R] (X : Obj F 𝔠 (Sp R)) (κ : Fil X.A →ₗ[R] X.Lie) : Prop :=
  ∀ (a : 𝓞 F) (x y : Fil X.A), (y : HdR X.A) = act (dp0 R) (𝟙 _) X.rm a x → κ y = a • κ x
def Obj.HasKS {R : Type} [CommRing R] {X : Obj F 𝔠 (Sp R)} {X' : Obj F 𝔠 (Sp (DualNumber R))}
    {i : X.A.left ⟶ X'.A.left} (h : X.IsPullBy X' (DeRham.epsRed R) i) (κ : Fil X.A →ₗ[R] X.Lie) : Prop :=
  ∀ x : Fil X.A, IsKSValue h.grp (x : HdR X.A) (κ x).hom
def TorusPointsExist : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (e : Fin (Module.finrank ℚ F) ≃ (F →+* ℝ))
    (𝔞 𝔟 : FracId F), ∀ z ∈ halfSpace F,
    ∃ (X : Obj F (𝔞 * 𝔟⁻¹) (Sp ℂ)) (δ : X.DetGen), X.IsRapoport ∧ IsTorusPoint e 𝔞 𝔟 z X δ.1
def QExpansionOnAll : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], 2 ≤ Module.finrank ℚ F →
    ∀ (e : Fin (Module.finrank ℚ F) ≃ (F →+* ℝ)) (𝔞 𝔟 : FracId F) (k : ℕ) (R₀ : Subring ℂ)
      (g : ((F →+* ℝ) → ℂ) → ℂ) (a : (𝔞 * 𝔟).elt → ℂ),
      IsHolForm 𝔞 𝔟 k g → HasFourier 𝔞 𝔟 g a → (∀ ξ, a ξ ∈ R₀) →
      ∃! r : Rule (trivialObjectCondition (𝔞 * 𝔟⁻¹)) R₀ k, r.HasValues e 𝔞 𝔟 g
end GlobalTheory.RealMult
namespace GlobalTheory.Published
def DelignePappasModel : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (N : ℕ), 3 ≤ N →
    ∃ (M : Scheme.{0}) (s : M ⟶ Sp (Localization.Away (N : ℤ))) (U : Obj F 𝔠 M) (α : U.Level N),
      IsFineModuli s α ∧ IsSeparated s ∧ QuasiCompact s ∧ LocallyOfFinitePresentation s ∧
      Flat s ∧ IsRelCI s (Module.finrank ℚ F) ∧
      (∃ V : M.Opens, (V : Set M) = U.rapLocus ∧ SmoothOfRelativeDimension (Module.finrank ℚ F) (V.ι ≫ s) ∧
        M.basicOpen ((discr F : ℤ) : Γ(M, ⊤)) ≤ V ∧
        ∀ (K : Type) [Field K] (t : Sp K ⟶ Sp (Localization.Away (N : ℤ))) (y : ↥(pullback s t)),
          pullback.fst s t y ∉ V → 2 ≤ ringKrullDim ((pullback s t).presheaf.stalk y)) ∧
      (∀ (K : Type) [Field K] (t : Sp K ⟶ Sp (Localization.Away (N : ℤ))), Geo.Tor.IsNormalScheme (pullback s t)) ∧
      ∀ (B : Type) [CommRing B] [IsDomain B] [CharZero B] [Algebra (Localization.Away (N : ℤ)) B]
        [IsCyclotomicExtension {N} (Localization.Away (N : ℤ)) B]
        (x : ↥(pullback s (spMap (algebraMap (Localization.Away (N : ℤ)) B))))
        (K : Type) [Field K] (t : Sp K ⟶ Sp B),
        IsIrreducible (pullback.fst (pullback.snd s (spMap (algebraMap (Localization.Away (N : ℤ)) B))) t ⁻¹'
          connectedComponent x)
def HilbertQExpansion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], 2 ≤ Module.finrank ℚ F →
    ∀ (e : Fin (Module.finrank ℚ F) ≃ (F →+* ℝ)) (𝔞 𝔟 : FracId F) (k : ℕ) (R₀ : Subring ℂ)
      (g : ((F →+* ℝ) → ℂ) → ℂ) (a : (𝔞 * 𝔟).elt → ℂ),
      IsHolForm 𝔞 𝔟 k g → HasFourier 𝔞 𝔟 g a → (∀ ξ, a ξ ∈ R₀) →
      ∃! r : Rule (rapObj (𝔞 * 𝔟⁻¹)) R₀ k, r.HasValues e 𝔞 𝔟 g
def GoetzkyKoecher : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], 2 ≤ Module.finrank ℚ F →
    ∀ (𝔞 𝔟 : FracId F) (k : ℕ) (g : ((F →+* ℝ) → ℂ) → ℂ), IsHolForm 𝔞 𝔟 k g →
      (∃! a, HasFourier 𝔞 𝔟 g a) ∧
      ∀ a, HasFourier 𝔞 𝔟 g a → ∀ ξ, a ξ ≠ 0 → ξ = 0 ∨ IsTotPos (ξ : F)
def HilbertKodairaSpencer : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (R : Type) [CommRing R]
    (X : Obj F 𝔠 (Sp R)), X.IsRapoport →
    (∀ (X' : Obj F 𝔠 (Sp (DualNumber R))) (i : X.A.left ⟶ X'.A.left) (h : X.IsPullBy X' (DeRham.epsRed R) i),
      ∃! κ, X.IsLinearKS κ ∧ Obj.HasKS h κ) ∧
    (∀ κ, X.IsLinearKS κ → ∃ (X' : Obj F 𝔠 (Sp (DualNumber R))) (i : X.A.left ⟶ X'.A.left)
      (h : X.IsPullBy X' (DeRham.epsRed R) i), Obj.HasKS h κ) ∧
    ∀ (X' X'' : Obj F 𝔠 (Sp (DualNumber R))) (i' : X.A.left ⟶ X'.A.left) (i'' : X.A.left ⟶ X''.A.left)
      (h' : X.IsPullBy X' (DeRham.epsRed R) i') (h'' : X.IsPullBy X'' (DeRham.epsRed R) i'') κ, Obj.HasKS h' κ → Obj.HasKS h'' κ →
      ∃ ψ : X'.A.left ⟶ X''.A.left, X'.IsPullBy X'' (𝟙 _) ψ ∧ i' ≫ ψ = i''
def RealMultDeRhamRank : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (R : Type) [CommRing R] [IsLocalRing R]
    (X : Obj F 𝔠 (Sp R)),
    letI := tensorModule (dp0 R) (𝟙 _) X.rm
    Nonempty (Module.Basis (Fin 2) (R ⊗[ℤ] 𝓞 F) (HdR X.A))
def HilbertBlumenthal : Prop :=
  DelignePappasModel ∧ HilbertQExpansion ∧ GoetzkyKoecher ∧ HilbertKodairaSpencer ∧ RealMultDeRhamRank
end GlobalTheory.Published


