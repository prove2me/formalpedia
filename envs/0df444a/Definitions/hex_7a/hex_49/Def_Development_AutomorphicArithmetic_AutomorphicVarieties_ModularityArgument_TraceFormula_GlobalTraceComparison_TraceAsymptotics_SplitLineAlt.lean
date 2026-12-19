-- Prove2me | Definitions.hex_7a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_SplitLineAlt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_SplitLineAlt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:53:12.829553+00:00
-- url     : https://prove2.me/theorems/7a494a5c-d333-54eb-ac38-b46fa0173bcb
-- title:
--   Split Line Alt
-- statement:
--   Definitions and structural lemmas for Split Line Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/SplitLineAlt.lean

import Definitions.hex_c8.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_StableBlock
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_52.hex_87.Thm_GlobalTheory_InertParity_Ev_pow
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_LFun_IsHeckeF_pow
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_ba.hex_4d.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_pow
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB.G8
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def famU (Z T : Finset (Pl E)) (f : ∀ w : Pl E, GLw n w → ℂ) (e₁ e₂ : Pl E → Ex (Fin (n + 1))) (k : ℕ) (w : Pl E) :
    UL n w → ℂ :=
  if w ∈ Z then fun x => f w x.1 else if w ∈ T then fun x => fn1 n w (((e₁ w).pow k).mul ((e₂ w).pow k)) x.1
  else (KL n w : Set _).indicator 1
def val1 (T : Finset (Pl E)) (e₁ e₂ : Pl E → Ex (Fin (n + 1))) (B : Pl E → Multiset ℂˣ) : ℂ :=
  ∏ w ∈ T, ev1 n w (e₁ w) (B w) * ev1 n w (e₂ w) (inv (B (cPl w)))
def un (μ : HChar E) (a b : ℕ) (w : Pl E) (B₁ B₂ : Multiset ℂˣ) : Multiset ℂˣ :=
  B₁.map (· * μ.val w ^ b) + B₂.map (· * μ.val w ^ a)
def ct0 (μ : HChar E) {a b : ℕ} (h : a + b = n) (f : ∀ w : Pl E, GLw n w → ℂ) (w : Pl E) : GLw a w × GLw b w → ℂ :=
  ctMu h w (μ.loc w) fun x : UL n w => f w x.1
def ExAct : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (e : Ex (Fin (n + 1))), IsHecke (KGL w n) (fn1 n w e) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLw n w) V) (x : V) (B : Multiset ℂˣ), IsSatVecGL w ρ x B →
    levOp ρ (KGL w n) (KGL w n) (fn1 n w e) LinearMap.id x = ev1 n w e B • x
def ExHecke2 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (w : Pl E) (e : Ex (Fin (a + 1) × Fin (b + 1))), IsHecke (K2 a b w) (fn2 a b w e)
def CtEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), IsSplitAt w → ∀ μ : HChar E, μ.UnrAt w → ∀ (n a b : ℕ) (h : a + b = n),
  ∃ t : Fin (n + 1) → Ex (Fin (a + 1) × Fin (b + 1)),
    (∀ e, (ctMu h w (μ.loc w) fun x : UL n w => fn1 n w e x.1) = fn2 a b w (e.bind t)) ∧
    ∀ e B₁ B₂, B₁.card = a → B₂.card = b → ev2 a b w (e.bind t) B₁ B₂ = ev1 n w e (un μ a b w B₁ B₂)
def MuConj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (μ : HChar E) (e : InfinitePlace E → ℤ), IsMu μ e → ∀ w : Pl E, IsSplitAt w → μ.UnrAt w →
  μ.val (cPl w) = (μ.val w)⁻¹
def Places : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], (∃ S : Set (Pl E), IsSection S) ∧ (∀ w : Pl E, cPl (cPl w) = w ∧ (IsSplitAt w ↔ cPl w ≠ w)) ∧
  {w : Pl E | IsSplitAt w}.Infinite ∧
  ∀ S : Set (Pl E), IsSection S → ∀ w, (w ∈ S ∨ cPl w ∈ S) ∧ (w ∈ S → cPl w ∈ S → cPl w = w)
def RegCt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), IsSplitAt w → ∀ (μ : HChar E) (n a b : ℕ) (h : a + b = n) (f : ∀ w : Pl E, GLw n w → ℂ),
  (∀ y, f w y ≠ 0 → y.val.charpoly.Separable) → RegAt2 a b w (ct0 μ h f w)
def LevelFn : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (τ : SmIrr (GLw n w)), ∃ f, Lc (KGL w n) f ∧ trc τ.ρ (KGL w n) f ≠ 0
def RegFn : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (τ : SmIrr (GLw n w)) (B : Multiset ℂˣ), HasSatGL w τ.ρ B →
  ∃ f, Lc (KGL w n) f ∧ trc τ.ρ (KGL w n) f ≠ 0 ∧ ∀ y, f y ≠ 0 → y.val.charpoly.Separable
def TrAvg : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E), IsSplitAt w → ∀ (μ : HChar E) (τ : SmIrr (GLw n w)) (f : ∀ w : Pl E, GLw n w → ℂ),
  Lc (KGL w n) (f w) → trc τ.ρ (KGL w n) (fun g => ct0 μ (Nat.add_zero n) f w (g, 1)) = trc τ.ρ (KGL w n) (f w)
def SplitLine : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (τ : SmIrr (GLw n w)), fixed τ.ρ (KGL w n) ≠ ⊥ →
  Module.finrank ℂ (fixed τ.ρ (KGL w n)) = 1 ∧ ∃ B, HasSatGL w τ.ρ B
def InertLine : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (n : ℕ) (w : Pl E), ¬ IsSplitAt w → ∀ σ : SmIrr (UL n w),
  fixed σ.ρ (KL n w) ≠ ⊥ → FiniteDimensional ℂ (fixed σ.ρ (KL n w)) → Module.finrank ℂ (fixed σ.ρ (KL n w)) = 1
def UConj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (σ : Submodule ℂ (UA E n → ℂ)) (w : Pl E), IsSplitAt w → ∀ (τ : SmIrr (GLw n w)) (B : Multiset ℂˣ),
  IsCompAlong σ (locU n w) ((cLoc w).comp (locU n w).subtype) τ.ρ → HasSatGL w τ.ρ B →
  ∃ τ' : SmIrr (GLw n (cPl w)), IsCompAlong σ (locU n (cPl w)) ((cLoc (cPl w)).comp (locU n (cPl w)).subtype) τ'.ρ ∧
    HasSatGL (cPl w) τ'.ρ (inv B)
def Choice : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n, (∀ w, ¬ IsSplitAt w → ∃ B, (CG.mk π).HasSat w B) →
  ∀ (μ : HChar E) (e : InfinitePlace E → ℤ), IsMu μ e →
  ∃ (S : Set (Pl E)) (Z : Finset (Pl E)) (B : Pl E → Multiset ℂˣ) (τ : ∀ w : Pl E, SmIrr (GLw n w)) (f : ∀ w : Pl E, GLw n w → ℂ),
    IsSection S ∧ SplitIn S Z ∧ (∀ w, Off Z w → (CG.mk π).HasSat w (B w) ∧ μ.UnrAt w) ∧
    (∀ w ∈ Z, π.IsLocComp w (τ w) ∧ Lc (KGL w n) (f w) ∧ trc (τ w).ρ (KGL w n) (f w) ≠ 0) ∧
    ∃ w ∈ Z, ∀ y, f w y ≠ 0 → y.val.charpoly.Separable
def RChoice : Prop := Places → LevelFn → RegFn → Choice
def UEval : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n → ∀ S : Set (Pl E), IsSection S →
  ∀ (lam : InfinitePlace E → DomWeight n) (Z : Finset (Pl E)), SplitIn S Z → ∀ f : ∀ w : Pl E, GLw n w → ℂ,
    (∀ w ∈ Z, Lc (KGL w n) (f w)) → (∃ w ∈ Z, ∀ y, f w y ≠ 0 → y.val.charpoly.Separable) →
    ∃ (K' : ∀ w : Pl E, Subgroup (UL n w)) (ι : Type) (_ : Fintype ι) (σ : ι → Submodule ℂ (UA E n → ℂ)) (A : ι → ℂ)
      (B : ι → Pl E → Multiset ℂˣ), IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' ∧
      (∀ i, IsAutRepU (σ i) ∧ (∀ w : Pl E, ¬ IsSplitAt w → IsUnramU (σ i) w) ∧ ∀ w, Off Z w → IsSplitAt w →
        ∃ τ : SmIrr (GLw n w), IsCompAlong (σ i) (locU n w) ((cLoc w).comp (locU n w).subtype) τ.ρ ∧ HasSatGL w τ.ρ (B i w)) ∧
      ∀ T : Finset (Pl E), SplitIn S T → Disjoint T Z → ∀ e₁ e₂ k, GlobalTheory.BCT.IsTest (KL n) K' (famU Z T f e₁ e₂ k) ∧
        geomU S lam (famU Z T f e₁ e₂ k) = ∑ i, A i * val1 T e₁ e₂ (B i) ^ k
def RUEval : Prop := USide → Places → ExAct → SplitLine → InertLine → UConj → UEval
def FamMatch : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (n : ℕ) (μ : HChar E) (e : InfinitePlace E → ℤ), IsMu μ e →
  ∀ S : Set (Pl E), IsSection S → ∀ Z : Finset (Pl E), SplitIn S Z → (∀ w, Off Z w → μ.UnrAt w) →
  ∀ f : ∀ w : Pl E, GLw n w → ℂ, (∀ w ∈ Z, Lc (KGL w n) (f w)) → ∀ (a b : ℕ) (h : a + b = n),
    (∀ w ∈ Z, Lc (K2 a b w) (ct0 μ h f w)) ∧
    ∃ t : Pl E → Fin (n + 1) → Ex (Fin (a + 1) × Fin (b + 1)), ∀ T : Finset (Pl E), SplitIn S T → Disjoint T Z → ∀ e₁ e₂,
      (∀ B₁ B₂ : Pl E → Multiset ℂˣ, (∀ w, Off Z w → (B₁ w).card = a ∧ (B₂ w).card = b) →
        val T (fun w => (e₁ w).bind (t w)) (fun w => (e₂ w).bind (t w)) B₁ B₂ =
          val1 T e₁ e₂ fun w => un μ a b w (B₁ w) (B₂ w)) ∧
      ∀ k, IsTestP (fam Z T (ct0 μ h f) (fun w => (e₁ w).bind (t w)) (fun w => (e₂ w).bind (t w)) k) ∧ ∀ w ∈ S,
        Match n a b w (μ.loc w) (famU Z T f e₁ e₂ k w)
          (fam Z T (ct0 μ h f) (fun w => (e₁ w).bind (t w)) (fun w => (e₂ w).bind (t w)) k w) ∧
        fam Z T (ct0 μ h f) (fun w => (e₁ w).bind (t w)) (fun w => (e₂ w).bind (t w)) k w =
          if IsSplitAt w then ctMu h w (μ.loc w) (famU Z T f e₁ e₂ k w) else (K2 a b w : Set _).indicator 1
def RFamMatch : Prop := MatchUnit → MatchSplit → Places → ExAct → ExHecke2 → CtEx → MuConj → FamMatch
def Ends : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (h : a + b = n), (a = 0 ∨ b = 0) → ∀ (μ : HChar E) (e : InfinitePlace E → ℤ) (S : Set (Pl E))
  (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b) (lam : InfinitePlace E → DomWeight n)
  (l₀ : InfinitePlace E → DomWeight 0) (f : ∀ w : Pl E, UL n w → ℂ) (Φ : ∀ w : Pl E, GLw a w × GLw b w → ℂ)
  (Φ' : ∀ w : Pl E, GLw n w × GLw 0 w → ℂ),
  (∀ v, (infOfWeight (l₁ v)).map (· + (b : ℂ) * (e v : ℂ) / 2) + (infOfWeight (l₂ v)).map (· + (a : ℂ) * (e v : ℂ) / 2) =
    infOfWeight (lam v)) →
  (∀ w ∈ S, Φ w = if IsSplitAt w then ctMu h w (μ.loc w) (f w) else (K2 a b w : Set _).indicator 1) →
  (∀ w ∈ S, Φ' w = if IsSplitAt w then ctMu (Nat.add_zero n) w (μ.loc w) (f w) else (K2 n 0 w : Set _).indicator 1) →
  geomSt2 S l₁ l₂ Φ = geomSt2 S lam l₀ Φ'
def TwData : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ), a + b = n → 1 ≤ a → 1 ≤ b → ∀ (μ : HChar E) (D₁ : CD E a) (D₂ : CD E b),
  ∃ D : CD E n, (∀ π : CuspSub E n, ¬ D.Has π) ∧
    ∀ w B₁ B₂, μ.UnrAt w → D₁.Sat w B₁ → D₂.Sat w B₂ → D.Sat w (un μ a b w B₁ B₂)
def Sep : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Set (Pl E)), IsSection S → ∀ (Z : Finset (Pl E)) (I : Type) [Finite I]
  (B : Pl E → Multiset ℂˣ) (C : I → Pl E → Multiset ℂˣ),
  (∀ j, ∃ w, Off Z w ∧ IsSplitAt w ∧ (B w).card = n ∧ (C j w).card = n ∧ C j w ≠ B w) →
  ∃ (T : Finset (Pl E)) (e₁ e₂ : Pl E → Ex (Fin (n + 1))), SplitIn S T ∧ Disjoint T Z ∧ val1 T e₁ e₂ B = 1 ∧
    ∀ j, val1 T e₁ e₂ (C j) = 0
def RSep : Prop := Places → Sep
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm


