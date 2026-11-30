-- Prove2me | Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:50.202654+00:00
-- url     : https://prove2.me/theorems/6e700243-24f5-5855-95d9-54706473cf65
-- title:
--   Kernel Rank Multiplication Char P
-- statement:
--   Definitions and structural lemmas for Kernel Rank Multiplication Char P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankMultiplicationCharP.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
namespace PositivityTheory.Xgn.JetKernelRank
section Weyl
open Module
variable {k C : Type} [Field k] [CommRing C] [Algebra k C]
end Weyl
section Hopf
open Module TensorProduct Coalgebra Bialgebra WithConv
variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]
noncomputable def inv (D : H →ₗ[k] k) : H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ D.lTensor H ∘ₗ comul
end Hopf
section Coef
open TensorProduct TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {B : Type} [CommRing B] [Algebra k B]
abbrev Sq (k : Type) [Field k] (r : ℕ) : Type := TrivSqZeroExt k (Fin r → k)
variable (k r B) in

noncomputable def c0 : B ⊗[k] Sq k r →ₐ[k] B :=
  (Algebra.TensorProduct.rid k k B).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k B) (fstHom k k _))
noncomputable def co (i : Fin r) : B ⊗[k] Sq k r →ₗ[k] B :=
  (TensorProduct.rid k B).toLinearMap ∘ₗ (LinearMap.proj i ∘ₗ sndHom k (Fin r → k)).lTensor B
@[simp] theorem constant_term_tensor (b : B) (x : Sq k r) : c0 k r B (b ⊗ₜ[k] x) = x.fst • b := by simp [c0]
@[simp] theorem co_tmul (i : Fin r) (b : B) (x : Sq k r) : co i (b ⊗ₜ[k] x) = x.snd i • b := by simp [co]
noncomputable def dir (l : Fin r → k) : Sq k r →ₐ[k] DualNumber k := TrivSqZeroExt.map (dotProductBilin k k l)
end Coef
end PositivityTheory.Xgn.JetKernelRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
namespace PositivityTheory.Xgn.JetKernelRank
noncomputable section
section Pair
open ReciprocityTheory.ChartRestriction.G.DVR
def AdSum {S : Scheme.{0}} {G : Over S} [GrpObj G] (f g : G ⟶ G) {K : Type} [Fintype K]
    (φ : K → ((G ⊗ G).left ⟶ G.left)) (ε : K → ℤ) : Prop :=
  ∀ {T : Over S} (x y : T ⟶ G) (U : Type) [CommGroup U] (h : (T.left ⟶ G.left) → U),
    ∏ i, h ((lift x y).left ≫ φ i) ^ ε i = h (x * (y ≫ g)).left * (h x.left)⁻¹ *
      (h (y ≫ g).left)⁻¹ * ((h ((x ≫ f) * y).left)⁻¹ * h (x ≫ f).left * h y.left)
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] (hA : IsAbelianScheme G) {L : LB G.left}
  (hL : L.IsLB) {f g : G ⟶ G} [IsMonHom f] [IsMonHom g] {K : Type} [Fintype K]
  {φ : K → ((G ⊗ G).left ⟶ G.left)} {ε : K → ℤ} {w : LB.Gen (LB.LinComb L φ ε)} (hw : w.IsGen) (hW : AdSum f g φ ε)
include hA hL hw hW
end Pair
section Ker
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD TensorProduct
variable {k : Type} [Field k]
abbrev Ov (k : Type) [Field k] (R : Type) [CommRing R] [Algebra k R] : Over (Sp k) := overAt (𝟙 (Sp k)) R
variable {G : Over (Sp k)} [GrpObj G] {f : G ⟶ G} {A : Type} [CommRing A] [Algebra k A]
variable {κ : Ov k A ⟶ G} (h₁ : κ ≫ f = 1)
  (h₂ : ∀ (T : Over (Sp k)) (x : T ⟶ G), x ≫ f = 1 → ∃! y : T ⟶ Ov k A, y ≫ κ = x)
include h₁ h₂
end Ker
section Eval
open MvPolynomial Formalism.L2.Pj
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
theorem span_sq {I : Type} (c : I → R) (hc : ∀ i j, c i * c j = 0) : Ideal.span (Set.range c) ^ 2 = ⊥ := by
  rw [pow_two, Ideal.span_mul_span', Ideal.span_eq_bot]
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact hc i j
variable (k) in

def th1 {d : ℕ} (m : ℕ) (a : Fin d → R) (ha : ∀ i j, a i * a j = 0) : Jet k (Fin 1 × Fin d) (m + 1) →ₐ[k] R :=
  liftJet (aeval fun q => a q.2) (by
    simp only [aeval_X]
    exact le_bot_iff.1 ((Ideal.pow_le_pow_right (by omega)).trans (span_sq _ fun i j => ha _ _).le))
variable (k) in

def th2 {d : ℕ} (a b : Fin d → R) (ha : ∀ i j, a i * a j = 0) (hb : ∀ i j, b i * b j = 0) :
    Jet k (Fin 2 × Fin d) 3 →ₐ[k] R :=
  liftJet (aeval fun q => ![a, b] q.1 q.2) (by
    simp only [aeval_X]
    have : Ideal.span (Set.range fun q : Fin 2 × Fin d => ![a, b] q.1 q.2) ≤
        Ideal.span (Set.range a) ⊔ Ideal.span (Set.range b) := Ideal.span_le.2 (by
      rintro _ ⟨⟨l, i⟩, rfl⟩
      fin_cases l
      · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
    refine le_bot_iff.1 ((Ideal.pow_right_mono this _).trans
      ((Ideal.sup_pow_add_le_pow_sup_pow (n := 2) (m := 2)).trans ?_))
    rw [span_sq _ ha, span_sq _ hb, bot_sup_eq])
end Eval
section Chart
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {k : Type} [Field k]
  {t : SAB H (Sp k)} {d : ℕ} (g : GermAt t (𝟙 (Sp k)) d) {R : Type} [CommRing R] [Algebra k R]
def cp (a : Fin d → R) (ha : ∀ i j, a i * a j = 0) : Ov k R ⟶ t.G := hm (th1 k 2 a ha) ≫ g.x 3
variable {K : Type} [Fintype K] {φ : K → ((t.G ⊗ t.G).left ⟶ t.G.left)} {ε : K → ℤ}
  (w : LB.Gen (LB.LinComb t.PP.L φ ε))
def Chi (x v : Ov k R ⟶ t.G) (c : R) : Prop :=
  ∀ (T : Over (Sp k)) (ρ : T ⟶ Ov k R) z J, Good t.PP.L z J →
    (val₂ w z J (ρ ≫ x) (ρ ≫ v)).val = cst (V := R) ρ.left z c
variable {w}
variable {f f' : t.G ⟶ t.G} [IsMonHom f] [IsMonHom f'] (hA : IsAbelianScheme t.G) (hw : w.IsGen)
  (hW : AdSum f f' φ ε)
include hw hW
include hA
end Chart
end
end PositivityTheory.Xgn.JetKernelRank


