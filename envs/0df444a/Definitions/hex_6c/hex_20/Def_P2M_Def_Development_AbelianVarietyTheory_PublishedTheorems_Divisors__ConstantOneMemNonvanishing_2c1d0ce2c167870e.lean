-- Prove2me | Definitions.hex_6c.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConstantOneMemNonvanishing_2c1d0ce2c167870e
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConstantOneMemNonvanishing_2c1d0ce2c167870e
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:16:44.274562+00:00
-- url     : https://prove2.me/theorems/6c20db2f-f293-5b50-84cc-994fd9a989fc
-- title:
--   Constant One Mem Nonvanishing
-- statement:
--   Definitions and structural lemmas for Constant One Mem Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConstantOneMemNonvanishing.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_ArInt_Model_IsConst_tens
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_06.hex_c5.Thm_GlobalTheory_SecAff_pull_id
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_74.hex_24.Thm_GlobalTheory_SheafPull_pull_id
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_TorusCoord_IsPointOf_isPull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_d3.hex_66.Thm_GlobalTheory_VB_IsFrame_deg_eq_zero
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_36.hex_fa.Thm_GlobalTheory_Vert_firstChernCongr
import Theorems.hex_45.hex_3c.Thm_GlobalTheory_Vert_firstChernTensor
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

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
open Set Matrix
open GlobalTheory.HermFrame
namespace GlobalTheory.CxForm
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.ArInt
structure BottChern where

  bc : ∀ {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}, HermSeq A r s → A.Fld

  isRealForm : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {n r s : ℕ} {A : HolAtlas M n}
    (T : HermSeq A r s), A.IsRealForm 1 (bc T)

  ddc_bc : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {n r s : ℕ} {A : HolAtlas M n}
    (T : HermSeq A r s) (a : T.κ) (x : A.Pt), x.pt ∈ T.U a → A.ddc (bc T) x =
      (A.chern (T.sub a) 2 x + A.chern (T.sub a) 1 x * A.chern (T.quot a) 1 x + A.chern (T.quot a) 2 x -
        A.chern (T.mid a) 2 x : Ev n)

  pull : ∀ {M M' : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [TopologicalSpace M'] [T2Space M']
    [SecondCountableTopology M'] {n n' r s : ℕ} {A : HolAtlas M n} {A' : HolAtlas M' n'} (T : HermSeq A r s)
    (T' : HermSeq A' r s) (f : M' → M), A.IsHolo A' f → T'.IsPull T f → A'.IsExact (bc T' - A.pullback A' f (bc T))

  split : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {n r s : ℕ} {A : HolAtlas M n}
    (T : HermSeq A r s), T.IsSplit → A.IsExact (bc T)
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {D D' : ℕ}
abbrev IsRegVar.coeFld (h : IsRegVar p D) (w : ∀ σ, (h.atlas σ).Pt → Ev D) : h.Fld := fun σ x => w σ x
structure ArRing (B : BottChern) (h : IsRegVar p D) where

  CH : Type

  [ring : CommRing CH]

  [alg : Algebra ℚ CH]

  gr : ℕ → Submodule ℚ CH

  [graded : GradedAlgebra gr]

  gr_eq_bot : ∀ j, D + 1 < j → gr j = ⊥

  om : CH →ₐ[ℚ] ∀ σ, (h.atlas σ).Pt → Ev D

  om_isArForm : ∀ j, ∀ x ∈ gr j, h.IsArForm j (h.coeFld (om x))

  om_closed : ∀ x σ, (h.atlas σ).del (h.coeFld (om x) σ) = 0 ∧ (h.atlas σ).dbar (h.coeFld (om x) σ) = 0

  a : h.Fld →ₗ[ℚ] CH

  a_mem : ∀ j η, h.IsArForm j η → a η ∈ gr (j + 1)

  a_exact : ∀ j η, h.IsArForm j η → (∀ σ, (h.atlas σ).IsExact (η σ)) → a η = 0

  om_a : ∀ j η, h.IsArForm j η → ∀ σ, h.coeFld (om (a η)) σ = (h.atlas σ).ddc (η σ)

  a_mul : ∀ j η, h.IsArForm j η → ∀ x, a η * x = a (η * h.coeFld (om x))

  deg : CH →ₗ[ℚ] ℝ

  deg_eq_zero : ∀ j, j ≠ D + 1 → ∀ x ∈ gr j, deg x = 0

  deg_a : ∀ η, h.IsArForm D η → deg (a η) = 1 / 2 * h.integral η

  c1 : HermLB p → CH

  constant_one_mem_nonvanishing : ∀ L, c1 L ∈ gr 1

  firstChernCongr : ∀ L M, L.Isometric M → c1 L = c1 M

  firstChernTensor : ∀ L M, c1 (L.tens M) = c1 L + c1 M

  chernForm_firstChernClass : ∀ (L : HermLB p) σ (x : (h.atlas σ).Pt) (i : L.B.ι), x.pt ∈ ptsIn p σ (L.B.U i) →
    om (c1 L) σ x = ofValues (ddc (fun v => (L.φ σ).φ i (x.ch.symm v)) x.crd)

  firstChernRaise : ∀ (L : HermLB p) u hu hc, c1 (L.raise u hu hc) = c1 L + a fun σ => (h.atlas σ).fn (u σ)

  degreeFirstChernPow : ∀ [IsIntegral X] (L : HermLB p) (t : ℝ), L.IsSelfInter t → deg (c1 L ^ (D + 1)) = t

  cl : ∀ {r : ℕ}, HermVB p r → ℕ → CH

  cl_mem : ∀ {r} (E : HermVB p r) j, cl E j ∈ gr j

  cl_zero : ∀ {r} (E : HermVB p r), cl E 0 = 1

  cl_one : ∀ {r} (E : HermVB p r), cl E 1 = c1 E.det

  cl_eq_zero : ∀ {r} (E : HermVB p r) j, r < j → cl E j = 0

  cl_congr : ∀ {r} (E E' : HermVB p r) (φ : E.E ≅ E'.E), E.h.IsIsometry E'.h φ → ∀ j, cl E j = cl E' j

  om_cl : ∀ {r} (E : HermVB p r) j σ (x : (h.atlas σ).Pt) (c : Chart E.E r), x.pt ∈ ptsIn p σ c.U →
    om (cl E j) σ x = (h.atlas σ).chern ((E.h.met σ).G c) j x

  whitney : ∀ {S : ShortComplex X.Modules} (hS : S.ShortExact) {r s : ℕ} {h₁ : VMetric p S.X₁ r}
    {h₂ : VMetric p S.X₂ (r + s)} {h₃ : VMetric p S.X₃ s} (H₁ : h₁.IsCInf) (H₂ : h₂.IsCInf) (H₃ : h₃.IsCInf),
    ∃ η, h.IsArForm 1 η ∧ (∀ σ, (h.atlas σ).IsExact (η σ - B.bc (h.seq hS H₁ H₂ H₃ σ))) ∧
      cl ⟨_, h₁, H₁⟩ 2 + cl ⟨_, h₁, H₁⟩ 1 * cl ⟨_, h₃, H₃⟩ 1 + cl ⟨_, h₃, H₃⟩ 2 - cl ⟨_, h₂, H₂⟩ 2 = a η
attribute [instance] ArRing.ring ArRing.alg ArRing.graded
def IsRegVar.pullFld (h : IsRegVar p D) (h' : IsRegVar q D') (π : Y ⟶ X) (hπ : π ≫ p = q) (η : h.Fld) : h'.Fld :=
  fun σ => (h.atlas σ).pullback (h'.atlas σ) (PtsOver.map π hπ _) (η σ)
structure ArRing.IsPull {B : BottChern} {h : IsRegVar p D} {h' : IsRegVar q D'} (R : ArRing B h) (R' : ArRing B h')
    (π : Y ⟶ X) (hπ : π ≫ p = q) (f : R.CH →ₐ[ℚ] R'.CH) : Prop where

  mem : ∀ j, ∀ x ∈ R.gr j, f x ∈ R'.gr j

  om : ∀ x, h'.coeFld (R'.om (f x)) = h.pullFld h' π hπ (h.coeFld (R.om x))

  a : ∀ j η, h.IsArForm j η → f (R.a η) = R'.a (h.pullFld h' π hπ η)

  c1 : ∀ L, f (R.c1 L) = R'.c1 (L.pull π hπ)

  cl : ∀ {r} (E : HermVB p r) j, f (R.cl E j) = R'.cl (E.pull π hπ) j
structure ArChow (B : BottChern) (k : Type) [CommRing k] where

  ring : ∀ {X : Scheme.{0}} {p : X ⟶ Sp k} {D : ℕ} (h : IsRegVar p D), ArRing B h

  pull : ∀ {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {D D' : ℕ} (h : IsRegVar p D) (h' : IsRegVar q D')
    (π : Y ⟶ X), π ≫ p = q → ((ring h).CH →ₐ[ℚ] (ring h').CH)

  isPull : ∀ {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {D D' : ℕ} (h : IsRegVar p D) (h' : IsRegVar q D')
    (π : Y ⟶ X) (hπ : π ≫ p = q), (ring h).IsPull (ring h') π hπ (pull h h' π hπ)

  pull_id : ∀ {X : Scheme.{0}} {p : X ⟶ Sp k} {D : ℕ} (h : IsRegVar p D),
    pull h h (𝟙 X) (Category.id_comp p) = AlgHom.id ℚ _

  pull_comp : ∀ {X Y Z : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {t : Z ⟶ Sp k} {D D' D'' : ℕ} (h : IsRegVar p D)
    (h' : IsRegVar q D') (h'' : IsRegVar t D'') (π : Y ⟶ X) (hπ : π ≫ p = q) (ρ : Z ⟶ Y) (hρ : ρ ≫ q = t),
    pull h h'' (ρ ≫ π) (by rw [Category.assoc, hπ, hρ]) = (pull h' h'' ρ hρ).comp (pull h h' π hπ)
end GlobalTheory.CxForm
namespace GlobalTheory.Published
open GlobalTheory.CxForm
def ArithChowRing : Prop := ∃ B : BottChern, ∀ (k : Type) [CommRing k], Nonempty (ArChow B k)
end GlobalTheory.Published
namespace GlobalTheory.CxForm.ArRing
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt MvPolynomial
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {D : ℕ} {B : BottChern} {h : IsRegVar p D}
  (R : ArRing B h) (L : HermLB p) {ι : Type} [Fintype ι]
end GlobalTheory.CxForm.ArRing


