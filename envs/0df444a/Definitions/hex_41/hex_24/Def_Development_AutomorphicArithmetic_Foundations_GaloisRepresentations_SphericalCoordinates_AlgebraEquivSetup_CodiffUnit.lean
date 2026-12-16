-- Prove2me | Definitions.hex_41.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_CodiffUnit
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_CodiffUnit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:28.59905+00:00
-- url     : https://prove2.me/theorems/4124b32c-6c60-5dc2-a188-d11aeba2ac22
-- title:
--   Codiff Unit
-- statement:
--   Definitions and structural lemmas for Codiff Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/CodiffUnit.lean

import Mathlib
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_DatumToG
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_IsLatticeEmb_gram_herm
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open scoped TensorProduct
namespace UpperTheory.Gal.W2.Seed
def BarEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  ∃ bar : 𝓞 E ≃+* 𝓞 E, ∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)
def QuadEx : Prop := ∀ d : ℕ, 0 < d → ∃ (tr nm : ℤ) (f : ℚ), tr ^ 2 - 4 * nm < 0 ∧ ((tr ^ 2 - 4 * nm : ℤ) : ℚ) = f ^ 2 * (-(d : ℚ)) ∧
  ∀ (q : ℕ) [Fact q.Prime], IsSquare (-(d : ℚ_[q])) → ¬ (q : ℤ) ∣ tr ^ 2 - 4 * nm ∧ ∃ r : ℤ, (q : ℤ) ∣ r ^ 2 - tr * r + nm
def OmegaEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E),
  (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → ∀ (d : ℕ) (x : E), 0 < d → x ^ 2 = -(d : E) →
  ∀ (tr nm : ℤ) (f : ℚ), ((tr ^ 2 - 4 * nm : ℤ) : ℚ) = f ^ 2 * (-(d : ℚ)) →
  ∃ ω : 𝓞 E, ω + bar ω = (tr : 𝓞 E) ∧ ω * bar ω = (nm : 𝓞 E)
def CEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (τ₀ : E →+* ℂ) (M : ℕ), 0 < M →
  ∃ c : 𝓞 E, IsCMField.complexConj E (c : E) = c ∧ (τ₀ (c : E)).re < 0 ∧
    (∀ τ : E →+* ℂ, InfinitePlace.mk τ ≠ InfinitePlace.mk τ₀ → 0 < (τ (c : E)).re) ∧ ∃ b : 𝓞 E, c = 1 + (M : 𝓞 E) * b
def UnitMod : Prop := ∀ (E : Type) [Field E] [NumberField E] (M : ℕ) (c b : 𝓞 E), c ≠ 0 → c = 1 + (M : 𝓞 E) * b →
  ∃ e : ℕ, e.Coprime M ∧ ∃ c' : 𝓞 E, c * c' = (e : 𝓞 E)
def InCodiff {E : Type} [Field E] [NumberField E] (y : E) : Prop := ∀ x : 𝓞 E, ∃ m : ℤ, Algebra.trace ℚ E (y * x) = m
def GenCodiff {E : Type} [Field E] [NumberField E] (M : ℕ) (y : E) : Prop :=
  InCodiff y ∧ ∃ e : ℕ, e.Coprime M ∧ ∀ z : E, InCodiff z → ∃ x : 𝓞 E, (e : E) * z = y * x
def CodiffGen : Prop := ∀ (E : Type) [Field E] [NumberField E] (M : ℕ), 0 < M → ∃ y : E, GenCodiff M y
def CodiffUnit : Prop := ∀ (E : Type) [Field E] [NumberField E] (M : ℕ), 0 < M → ∀ (y t : E), GenCodiff M y → InCodiff t →
  (∀ P : Ideal (𝓞 E), P.IsMaximal → (M : 𝓞 E) ∈ P → ∃ s u : 𝓞 E, s ∉ P ∧ u ∉ P ∧ (s : E) * t = (u : E) * y) → GenCodiff M t
def IdemEx : Prop := ∀ (E : Type) [Field E] [NumberField E] (bar : 𝓞 E ≃+* 𝓞 E) (ω : 𝓞 E) (tr nm : ℤ), (∀ x, bar (bar x) = x) →
  ω + bar ω = (tr : 𝓞 E) → ω * bar ω = (nm : 𝓞 E) → ∀ M : ℕ, 0 < M →
  (∀ q : ℕ, q.Prime → q ∣ M → ¬ (q : ℤ) ∣ tr ^ 2 - 4 * nm ∧ ∃ r : ℤ, (q : ℤ) ∣ r ^ 2 - tr * r + nm) →
  ∃ ε : 𝓞 E, ∀ P : Ideal (𝓞 E), P.IsMaximal → (M : 𝓞 E) ∈ P → ε + bar ε - 1 ∈ P ∧ ε * bar ε ∈ P
def RealGen : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E),
  (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → ∀ M : ℕ, 0 < M → ∀ ε : 𝓞 E,
  (∀ P : Ideal (𝓞 E), P.IsMaximal → (M : 𝓞 E) ∈ P → ε + bar ε - 1 ∈ P ∧ ε * bar ε ∈ P) →
  ∃ t : E, IsCMField.complexConj E t = t ∧ GenCodiff M t
def PosGen : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (M : ℕ), 0 < M → ∀ t : E,
  IsCMField.complexConj E t = t → GenCodiff M t →
  ∃ t' : E, IsCMField.complexConj E t' = t' ∧ GenCodiff M t' ∧ ∀ τ : E →+* ℂ, 0 < (τ t').re
def DeltaEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E),
  (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → ∀ (ω : 𝓞 E) (tr nm : ℤ),
  ω + bar ω = (tr : 𝓞 E) → ω * bar ω = (nm : 𝓞 E) → tr ^ 2 - 4 * nm < 0 → ∀ M : ℕ, IsCoprime (tr ^ 2 - 4 * nm) (M : ℤ) →
  ∀ t : E, IsCMField.complexConj E t = t → GenCodiff M t → (∀ τ : E →+* ℂ, 0 < (τ t).re) → ∀ τ₀ : E →+* ℂ,
  ∃ δ : E, IsCMField.complexConj E δ = -δ ∧ GenCodiff M δ ∧ ∀ τ : E →+* ℂ, τ (ω : E) = τ₀ (ω : E) → (τ δ).im < 0
def PerfOf : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (M : ℕ), GenCodiff M A.δ →
  (∃ e : ℕ, e.Coprime M ∧ ∃ c' : 𝓞 E, A.c * c' = (e : 𝓞 E)) → ∀ q : ℕ, q ∣ M → A.PerfAt q
def PerfCof : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E),
  ∃ e : ℕ, 0 < e ∧ ∀ q : ℕ, e.Coprime q → A.PerfAt q
def ArithEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (d : ℕ), (0 < d ∧ ∃ x : E, x ^ 2 = -(d : E)) →
  ∀ (τ₀ : E →+* ℂ) (Q : Finset ℕ), (∀ q ∈ Q, ∃ _ : Fact q.Prime, IsSquare (-(d : ℚ_[q]))) →
  ∃ A : Arith E, A.τ₀ = τ₀ ∧ (∀ (q : ℕ) [Fact q.Prime], IsSquare (-(d : ℚ_[q])) → A.SplitK q) ∧ ∀ q ∈ Q, A.Good q
def FormOKSt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ), A.FormOK n
def FormPerfSt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n q : ℕ), A.PerfAt q → A.FormPerf n q
def SigSt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ), 1 ≤ n → A.SigOK n
abbrev Phi {E : Type} [Field E] [NumberField E] [IsCMField E] (A : Arith E) : Type := {τ : E →+* ℂ // τ (A.ω : E) = A.τ₀ (A.ω : E)}
def RealIso : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ),
  ∃ Θ : ℝ ⊗[ℤ] (Fin n → 𝓞 E) ≃ₗ[ℝ] (Phi A × Fin n → ℂ), ∀ (x : Fin n → 𝓞 E) τ i, Θ (1 ⊗ₜ x) (τ, i) = τ.1 (x i : E)
open Classical in

def TraceType : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E),
  (∀ x : E, ((Algebra.trace ℚ E x : ℚ) : ℝ) = ∑ τ : Phi A, 2 * (τ.1 x).re) ∧
  (∀ f : (E →+* ℂ) → ℂ, ∑ τ ∈ Finset.univ.filter (fun τ : E →+* ℂ => τ (A.ω : E) = (starRingEnd ℂ) (A.τ₀ (A.ω : E))), f τ =
    ∑ τ : Phi A, f (ComplexEmbedding.conjugate τ.1)) ∧
  (∀ v : InfinitePlace E, ∃! τ : Phi A, InfinitePlace.mk τ.1 = v) ∧ (A.τ₀ (A.ω : E)).im ≠ 0
open Classical in

def FormCoord : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ)
  (Θ : ℝ ⊗[ℤ] (Fin n → 𝓞 E) ≃ₗ[ℝ] (Phi A × Fin n → ℂ)), (∀ (x : Fin n → 𝓞 E) τ i, Θ (1 ⊗ₜ x) (τ, i) = τ.1 (x i : E)) →
  ∀ x y, (A.EF n).baseChange ℝ x y =
    ∑ k : Phi A × Fin n, 2 * (k.1.1 A.δ * k.1.1 (A.hd n k.2 : E) * Θ x k * (starRingEnd ℂ) (Θ y k)).re
def HdSign : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ) (τ : E →+* ℂ) (i : Fin n),
  (τ (A.hd n i : E)).im = 0 ∧ (τ A.δ).re = 0 ∧
  (InfinitePlace.mk τ = InfinitePlace.mk A.τ₀ ∧ (i : ℕ) = 0 → 0 < (τ (A.hd n i : E)).re) ∧
  (¬ (InfinitePlace.mk τ = InfinitePlace.mk A.τ₀ ∧ (i : ℕ) = 0) → (τ (A.hd n i : E)).re < 0)
def DiagTrace : Prop := ∀ (I : Type) [Fintype I] (a : I → ℂ) (M : (I → ℂ) →ₗ[ℝ] (I → ℂ)), (∀ z k, M z k = a k * z k) →
  LinearMap.trace ℝ _ M = 2 * (∑ k, a k).re
def DomSt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ), 1 ≤ n → A.Dom n
def KqEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E),
  ∃ Kq : Subfield E, (A.ω : E) ∈ Kq ∧ (Module.finrank ℚ Kq = 2 ∧ ∀ τ : E →+* ℂ, ∃ x ∈ Kq, (τ x).im ≠ 0) ∧
    ∀ x ∈ Kq, ∃ a b : ℚ, x = a + b * (A.ω : E)
def UEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (p : ℕ) [Fact p.Prime], A.SplitK p →
  ∀ Kq : Subfield E, ∀ hω : (A.ω : E) ∈ Kq, (∀ x ∈ Kq, ∃ a b : ℚ, x = a + b * (A.ω : E)) → ∀ τ : E →+* PadicAlgCl p,
  ∃ (u : Kq →+* ℚ_[p]) (ρ : ℤ_[p]), LiesOver Kq u τ ∧ u ⟨A.ω, hω⟩ = (ρ : ℚ_[p])
def OrbEx : Prop := ∀ (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] (Kq : Subfield E) (u : Kq →+* ℚ_[p])
  (τ₁ : E →+* PadicAlgCl p), LiesOver Kq u τ₁ →
  ∃ (m : ℕ) (emb : Fin m → (E →+* PadicAlgCl p)) (w : Fin m), emb w = τ₁ ∧ (∀ i, LiesOver Kq u (emb i)) ∧
    (∀ i j (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      ((σ : PadicAlgCl p ≃+* PadicAlgCl p) : PadicAlgCl p →+* PadicAlgCl p).comp (emb i) = emb j → i = j) ∧
    ∀ τ : E →+* PadicAlgCl p, LiesOver Kq u τ → ∃ i, ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      τ = ((σ : PadicAlgCl p ≃+* PadicAlgCl p) : PadicAlgCl p →+* PadicAlgCl p).comp (emb i)
def LiftEx : Prop := ∀ (E : Type) [Field E] [NumberField E] (τ₀ : E →+* ℂ),
  ∃ (s : E →+* AlgebraicClosure ℚ) (iotaC : AlgebraicClosure ℚ →+* ℂ), ∀ x, iotaC (s x) = τ₀ x
def AtPEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (p : ℕ) [Fact p.Prime], A.SplitK p →
  Nonempty (A.AtP p)
def RepEx : Prop := ∀ (E : Type) [Field E] [NumberField E] (n : ℕ),
  ∃ (β : ℚ ⊗[ℤ] (Fin n → 𝓞 E) ≃ₗ[ℚ] (Fin n → E)), ∀ (v : Fin n → 𝓞 E) i, β (1 ⊗ₜ v) i = (v i : E)
def RepOK {E : Type} [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ)
    (rep : Matrix (Fin n) (Fin n) E →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] (Fin n → 𝓞 E))) : Prop :=
  ∃ β : ℚ ⊗[ℤ] (Fin n → 𝓞 E) ≃ₗ[ℚ] (Fin n → E), (∀ (v : Fin n → 𝓞 E) i, β (1 ⊗ₜ v) i = (v i : E)) ∧
    ∀ x z, β (rep x z) = x *ᵥ β z
def RepLaws : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ)
  (rep : Matrix (Fin n) (Fin n) E →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] (Fin n → 𝓞 E))), RepOK A n rep →
  Function.Injective rep ∧
  (∀ M : Module.End ℚ (ℚ ⊗[ℤ] (Fin n → 𝓞 E)), (∃ x, rep x = M) ↔ ∀ b : 𝓞 E,
    M * (DistribMulAction.toLinearMap ℤ (Fin n → 𝓞 E) b).baseChange ℚ =
      (DistribMulAction.toLinearMap ℤ (Fin n → 𝓞 E) b).baseChange ℚ * M) ∧
  (∀ c : 𝓞 E, rep (algebraMap E _ (c : E)) = (DistribMulAction.toLinearMap ℤ (Fin n → 𝓞 E) c).baseChange ℚ) ∧
  ∀ (x : Matrix (Fin n) (Fin n) (𝓞 E)) (v : Fin n → 𝓞 E),
    rep (x.map (algebraMap (𝓞 E) E)) ((1 : ℚ) ⊗ₜ[ℤ] v) = (1 : ℚ) ⊗ₜ[ℤ] (x *ᵥ v)
def RepAdj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ)
  (rep : Matrix (Fin n) (Fin n) E →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] (Fin n → 𝓞 E))), RepOK A n rep →
  ∀ x v w, (A.EF n).baseChange ℚ (rep x v) w = (A.EF n).baseChange ℚ v (rep (hermStar (A.H n) (A.det_ne n) x).unop w)
def Orient : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ) (hn : 1 ≤ n) (hs : A.SigOK n)
  (p : ℕ) [Fact p.Prime] (P : A.AtP p)
  (rep : Matrix (Fin n) (Fin n) E →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] (Fin n → 𝓞 E))), RepOK A n rep →
  ∃ J : ℝ ⊗[ℚ] (A.grp hn hs P).C, J * J = -1 ∧ (starT (A.grp hn hs P).star ℝ J).unop = -J ∧
    (∀ x, x ≠ 0 → 0 < ((A.EF n).baseChange ℚ).baseChange ℝ (actOn (C := (A.grp hn hs P).C) rep ℝ J x) x) ∧
    ∀ v : InfinitePlace E, (open scoped Classical ComplexOrder in
      ((if v.embedding (A.ω : E) = A.τ₀ (A.ω : E) then -Complex.I else Complex.I) •
        ((A.grp hn hs P).gram v * (A.grp hn hs P).psiR v J)).PosDef)
def SetupEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime], 1 ≤ n →
  A.Good p → Nonempty (Setup A n p)
def SetupBasic : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime]
  (S : Setup A n p), S.G.a = 1 ∧ sigPosH (S.G.gram_herm (InfinitePlace.mk A.τ₀)) = 1 ∧
    (2 < Module.finrank ℚ E → S.D.Compact ∧ S.D.CompactB)
end UpperTheory.Gal.W2.Seed


