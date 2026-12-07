-- Prove2me | Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:52:30.080214+00:00
-- url     : https://prove2.me/theorems/cea3894c-aa3a-561e-9f0c-a400e2a27df3
-- title:
--   Monodromy Free Of Eigenvalue Ratio
-- statement:
--   Definitions and structural lemmas for Monodromy Free Of Eigenvalue Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/MonodromyFreeOfEigenvalueRatio.lean

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_26.hex_42.Thm_GlobalTheory_DivDual_Dv_mul
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_DoubleCosetComm_InDC_mul
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_7f.hex_2b.Thm_GlobalTheory_HeckeSplit_IsHeckeChar_mul
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_6f.hex_b3.Thm_GlobalTheory_RowTie_EigTwist_eig_lpTw
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_UnRep_FullReps_Bd_mul
import Theorems.hex_d1.hex_3a.Thm_GlobalTheory_VecInv_Stab_mul
import Theorems.hex_b5.hex_47.Thm_GlobalTheory_VecInv_UnrOff_mul
import Theorems.hex_ac.hex_1c.Thm_GlobalTheory_WeilDeligne_WD_card_eig
import Theorems.hex_c3.hex_1f.Thm_GlobalTheory_WeilDeligne_WD_charPol_lpSum
import Theorems.hex_67.hex_54.Thm_GlobalTheory_WeilDeligne_WD_charPol_monic
import Theorems.hex_a6.hex_b4.Thm_GlobalTheory_WeilDeligne_WD_lpDim_sum
import Theorems.hex_65.hex_96.Thm_GlobalTheory_WeilDeligne_WD_lpDim_tw
import Theorems.hex_9b.hex_fa.Thm_GlobalTheory_WeilDeligne_WD_lpDim_zero
import Theorems.hex_bd.hex_0d.Thm_GlobalTheory_WeilDeligne_WD_monomial_sum_iff
import Theorems.hex_e5.hex_57.Thm_GlobalTheory_WeilDeligne_WD_monomial_twist_iff
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_79.hex_3c.Thm_GlobalTheory_WeilDeligne_norm_qPow
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
namespace UpperTheory.GalN
section Lin
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Lin
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
def EV (a : WDRep h V) (χ : ↥(Ine (F := E) A) → ℂ) (v : V) : Prop := ∀ s, a.ρ (ineIncl h s) v = χ s • v
def Win (a : WDRep h V) (S : Set ℝ) : Prop :=
  ∀ χ, (∀ v, EV a χ v → a.N v = 0) → ∀ r v, EV a χ v → v ∈ absSpace (a.ρ (frob h)) r → v ≠ 0 → r ∈ S
def Shape (y : WD h) : Prop :=
  ∃ L : List (WD h), (∀ z ∈ L, ∃ (t : WD h) (s : ℝ), t.tempered ∧ |s| < 1 / 2 ∧ z = t.lpTw s) ∧ y = sumList L
def window (w : HeightOneSpectrum (𝓞 E)) : Set ℝ :=
  Set.Ioo (((normV w : ℕ) : ℝ) ^ (-(1 / 2) : ℝ)) (((normV w : ℕ) : ℝ) ^ (1 / 2 : ℝ))
theorem eig_sum (x y : WD h) (g : Weil h) : (x.lpSum y).eig g = x.eig g + y.eig g := by
  rw [WD.eig, WD.eig, WD.eig, WD.charPol_lpSum]
  exact Polynomial.roots_mul ((WD.charPol_monic x g).mul (WD.charPol_monic _ g)).ne_zero
theorem Shape.eig {y : WD h} (hy : Shape y) {φ : Weil h} (hφ : deg φ = 1) {α : ℂ} (hα : α ∈ y.eig φ) :
    ∃ (t : WD h) (s : ℝ) (β : ℂ), t.tempered ∧ |s| < 1 / 2 ∧ t.lpDim ≤ y.lpDim ∧ (y.mono0 → t.mono0) ∧ β ∈ t.eig φ ∧
      ‖α‖ = ‖β‖ * ((normV w : ℕ) : ℝ) ^ s := by
  obtain ⟨L, hL, rfl⟩ := hy
  induction L with
  | nil =>
    have := WD.card_eig (WD.lpZero h) φ
    rw [WD.lpDim_zero, Multiset.card_eq_zero] at this
    exact absurd (this ▸ hα : α ∈ (0 : Multiset ℂ)) (Multiset.notMem_zero _)
  | cons z L ih =>
    change α ∈ (z.lpSum (sumList L)).eig φ at hα
    change ∃ (t : WD h) (s : ℝ) (β : ℂ), _ ∧ _ ∧ _ ≤ (z.lpSum (sumList L)).lpDim ∧ ((z.lpSum (sumList L)).mono0 → _) ∧ _
    rw [eig_sum, Multiset.mem_add] at hα
    rw [WD.lpDim_sum, WD.monomial_sum_iff]
    rcases hα with hα | hα
    · obtain ⟨t, s, ht, hs, rfl⟩ := hL z List.mem_cons_self
      rw [GlobalTheory.RowTie.EigTwist.eig_lpTw _ hφ] at hα
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
      exact ⟨t, s, β, ht, hs, by rw [WD.lpDim_tw]; omega, fun m => (WD.monomial_twist_iff _ _).1 m.1, hβ,
        by rw [norm_mul, ← coe_qPow, norm_qPow]⟩
    · obtain ⟨t, s, β, ht, hs, hd, hm, k⟩ := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hα
      exact ⟨t, s, β, ht, hs, by omega, fun m => hm m.2, k⟩
end UpperTheory.GalN


