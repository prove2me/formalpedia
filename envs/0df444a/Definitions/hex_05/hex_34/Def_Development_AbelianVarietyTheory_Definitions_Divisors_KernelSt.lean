-- Prove2me | Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:13:56.515564+00:00
-- url     : https://prove2.me/theorems/0534b844-9c07-51f9-90ef-04a302d00735
-- title:
--   Kernel St
-- statement:
--   Definitions and structural lemmas for Kernel St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KernelSt.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_ee.hex_f7.Thm_ReciprocityTheory_L2DbarEstimates_I_cutoff
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChernReg GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovHt GlobalTheory.LieHt
namespace GlobalTheory.HeightParts
def KernelSt : Prop :=
  ∀ (k : Type) [CommRing k] (Y : Scheme.{0}) (p : Y ⟶ Sp k) (σ : k →+* ℂ) (d : ℕ) [SmoothOfRelativeDimension d p]
    (a : ChartForm p σ d) (E : ChartMap p σ d), IsKaehlerForm (AnRead.all p σ d) a → IsExph a E →
    ∀ (c : AlgChart p σ d) (Kc : Set (V d)), IsCompact Kc → Kc ⊆ c.e.target →
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ y ∈ c.e.source, c.e y ∈ Kc → ∀ t : ℝ, 0 < t → t ≤ t₀ →
      Metric.ball (c.e y) (C * t) ⊆ c.e.target ∧
      (∀ ξ, a c y ξ < 1 → E c y (t • ξ) ∈ c.e.source ∧ c.e (E c y (t • ξ)) ∈ Metric.ball (c.e y) (C * t)) ∧
      ∀ f : CxPts p σ → ℝ, IntegrableOn (f ∘ c.e.symm) (Metric.ball (c.e y) (C * t)) →
        Integrable (fun ξ => f (E c y (t • ξ)) * ChernReg.cutoff (a c y ξ)) ∧
        |rho a E f y t| ≤ C / t ^ (2 * d) * ∫ v in Metric.ball (c.e y) (C * t), |f (c.e.symm v)|
def OnCore (Q : ∀ (D : D7) (O : Setup D) (x : ToroidalCompactificationData O.s), PolOf x O.Φ → Prop) : Prop :=
  ∀ (D : D7) (O : Setup D) (x : ToroidalCompactificationData O.s) (P : PolOf x O.Φ), O.CoreWith x P → 2 < D.R.f * (O.N - 1) →
    (∃ (A : SlopeTestRemainingChoices O.Y) (T : Real0 O.Y) (H : Ht O.Y), Nonempty (O.Reads A T H)) → Q D O x P
abbrev psi {D : D7} (O : Setup D) (x : ToroidalCompactificationData O.s) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (τ : D.what₂.Tau) (i : Fin O.N) :
    Pts (O.var c) σ → ℝ := phW (metsOf x O.Φ) (refMet x O.Φ) c σ (fund τ i)
def SizeSt : Prop := OnCore fun _ O x _ => ∃ C : ℝ, 0 ≤ C ∧ ∀ c σ τ i, ∀ y ∈ offBd O.Φ c σ,
  -(C * Real.log (O.met.r c σ y)) ≤ psi O x c σ τ i y ∧ psi O x c σ τ i y ≤ C
def ConstSt : Prop := OnCore fun _ O x P => CommonConst (metsOf x O.Φ) (refMet x O.Φ) P.om P.exph P.a P.K P.δ
def GradSt : Prop := OnCore fun _ O x P => ∃ C μ : ℝ, 0 ≤ C ∧ 0 ≤ μ ∧ ∀ c σ τ i (ch : AlgChart (O.var c).str σ (O.var c).dim),
  ∀ y ∈ ch.e.source, y ∈ offBd O.Φ c σ → DifferentiableAt ℝ (psi O x c σ τ i ∘ ch.e.symm) (ch.e y) ∧
    ∀ ξ : V (O.var c).dim, |fderiv ℝ (psi O x c σ τ i ∘ ch.e.symm) (ch.e y) ξ| ≤
      C * O.met.r c σ y ^ μ * Real.exp (O.met.r c σ y / 2) * √(P.om c σ ch y ξ.ofLp)
def LowSt : Prop := OnCore fun _ O x P => ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
  ∀ c σ τ (i : Fin O.N), (i : ℕ) + 1 < O.N → ∀ y,
    -(C * Real.log (Real.log (1 / t))) ≤ P.regFund c σ τ i t y ∧ P.regFund c σ τ i t y ≤ C ∧
      (y ∈ offBd O.Φ c σ → psi O x c σ τ i y ≤ P.regFund c σ τ i t y)
def HessSt : Prop := OnCore fun _ O x P => ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
  ∀ c σ τ (i : Fin O.N), (i : ℕ) + 1 < O.N → ((O.var c).an σ).SmoothOn Set.univ (P.regFund c σ τ i t) ∧
    ∀ ch : AlgChart (O.var c).str σ (O.var c).dim, ∀ y ∈ ch.e.source, ∀ ξ,
      -(C * (Real.log (Real.log (1 / t)) / Real.log (1 / t)) * P.om c σ ch y ξ) ≤
        thW (refMet x O.Φ) c σ (fund τ i) ch y ξ + ddcForm (P.regFund c σ τ i t) ch y ξ
def CloseSt : Prop := OnCore fun _ O x P => ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
  ∀ c σ τ (i : Fin O.N), (i : ℕ) + 1 < O.N → ∀ y ∈ offBd O.Φ c σ, O.met.r c σ y ≤ Real.log (1 / t) →
    P.regFund c σ τ i t y ≤ psi O x c σ τ i y + t ^ ((1 : ℝ) / 3)
def CentSt : Prop := OnCore fun _ O x _ => ∀ c σ τ (i : Fin O.N), (i : ℕ) + 1 = O.N →
  ((O.var c).an σ).SmoothOn Set.univ (extBd O.Φ (psi O x c σ τ i)) ∧
    ∀ ch : AlgChart (O.var c).str σ (O.var c).dim, ∀ y ∈ ch.e.source, ∀ ξ,
      thW (refMet x O.Φ) c σ (fund τ i) ch y ξ + ddcForm (extBd O.Φ (psi O x c σ τ i)) ch y ξ = 0
section Heights
variable {D : D7} (O : Setup D) (m : ∀ c, Mets (O.Φ.C c) (cxSt D.what₂.LL)) (y : Pt O.s)
def stepHt (τ : D.host.E →+* ℂ) (k : ℕ) : ℝ :=
  -∑ i ∈ Finset.range k, (adlOf (O.Φ.C _) (m _) (Finsupp.single (ArIn.ind ∅, none, .inl (τ, i)) 1)).ht (basePt O.Φ y)
def omHt : ℝ := (adlOf (O.Φ.C _) (m _) (detOmSym D.host.E (D.R.f * O.N))).ht (basePt O.Φ y)
def ReadsAt {K : Type} [Field K] [NumberField K] {g : ℕ} (h : HermFam K (Fin g → K)) (L : Submodule (𝓞 K) (Fin g → K))
    (C : ℝ) : Prop :=
  |deg h L + omHt O m y| ≤ C ∧ ∀ τ, ∀ k ≤ O.S.Dw.mult τ, ∃ W ≤ L, latRank K W = k ∧ |deg h W + stepHt O m y τ k| ≤ C
abbrev ref0 : ∀ c, Mets (O.Φ.C c) (cxSt D.what₂.LL) := fun c _ => O.met.h0 c
example : omHt O O.met.hm y = O.faltAt _ (basePt O.Φ y) := rfl
end Heights
def PtInt : Prop := OnObj fun D O _ _ H _ => ∃ C : ℝ, ∀ y : Pt O.s, y ∈ H.int →
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (F : SemiFib K) (h : HermFam K (Fin F.P₀.g → K)),
    F.P₀.g = D.R.f * O.N ∧ F.IsHerm h ∧ ReadsAt O O.met.hm y h F.lieLat C
def PtBd : Prop := OnObj fun D O _ _ H _ => ∃ C : ℝ, 1 ≤ C ∧ ∀ y : Pt O.s, y ∉ H.int →
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (F : SemiFib K) (h' : HermFam K (Fin F.P₀.g → K))
    (h : HermFam K (Fin (D.R.f * O.N) → K)) (L : Submodule (𝓞 K) (Fin (D.R.f * O.N) → K)) (r : ℕ)
    (ε : Fin r → Fin (D.R.f * O.N) → K) (q : (Fin (D.R.f * O.N) → K) →ₗ[K] (Fin F.P₀.g → K)),
    F.IsHerm h' ∧ ReadsAt O (ref0 O) y h L C ∧ TorusExt h L ε q h' F.lieLat C
def StepInt : Prop := OnObj fun _ O _ _ H _ => ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Pt O.s, y ∈ H.int →
  -H.falt y ≤ C * Real.log (2 + max (H.falt y) 0) ∧
    ∀ τ, ∀ k ≤ O.S.Dw.mult τ, -(C * Real.log (2 + max (H.falt y) 0)) ≤ stepHt O O.met.hm y τ k
def StepBd : Prop := OnObj fun _ O _ _ H _ => ∃ C : ℝ, 1 ≤ C ∧ ∀ y : Pt O.s, y ∉ H.int → -C ≤ H.hA y ∧
  ∀ τ, ∀ k ≤ O.S.Dw.mult τ, -(C * Real.log (2 + C + H.hA y)) - C ≤ stepHt O (ref0 O) y τ k
open Classical in

def FlatHt : Prop := OnObj fun D O _ _ H _ => ∃ C : ℝ, ∀ (τ : D.what₂.Tau) (y : Pt O.s),
  |H.h0 (fun τ' _ => if τ' = τ then 1 else 0) y| ≤ C ∧ (y ∈ H.int → |H.hH (fun τ' _ => if τ' = τ then 1 else 0) y| ≤ C)
def OmCmp : Prop := OnObj fun _ O _ _ H _ => ∃ C : ℝ, ∀ y : Pt O.s, |omHt O (ref0 O) y| ≤ C * (|H.hA y| + 1)
def FaltSt : Prop := OnObj fun _ _ _ _ H _ => HtFalt H
end GlobalTheory.HeightParts
end


