-- Prove2me | solution 1 for UpperTheory.TorsionCardinalitySetup.Setup.core1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:21:16.063757+00:00
-- url     : https://prove2.me/submissions/a640ae49-d120-46ac-8313-cd763ede061b

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
import Theorems.hex_54.hex_c4.Thm_UpperTheory_TorsionCardinalitySetup_kill_of_pow
import Theorems.hex_b4.hex_79.Thm_UpperTheory_TorsionCardinalitySetup_Setup_mem_W
import Theorems.hex_40.hex_e5.Thm_UpperTheory_TorsionCardinalitySetup_Setup_ps_zero
import Theorems.hex_6d.hex_b1.Thm_UpperTheory_TorsionCardinalitySetup_Setup_ps_surj
import Theorems.hex_26.hex_5b.Thm_UpperTheory_TorsionCardinalitySetup_mem_smul_top
import Theorems.hex_7a.hex_5f.Thm_UpperTheory_TorsionCardinalitySetup_Setup_kill_Q
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_4b.hex_f7.Thm_GlobalTheory_PerfdLat_ConstTate_mem_W
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open UpperTheory UpperTheory.TorsionCardinalitySetup
variable {R La V P : Type} [CommRing R] [AddCommGroup La] [Module R La] [AddCommGroup V] [Module R V] [Group P]
variable {Λ : Submodule R V} {ι : La →ₗ[R] V} {H₀ U U' J : V →ₗ[R] V} {M : ℕ}
namespace UpperTheory.TorsionCardinalitySetup
namespace Setup
theorem _root_.solution [IsDedekindDomain R] [IsNoetherian R La] (S : Setup Λ ι H₀ U U' J M) (ev : La → P) (act : R → P → P) (Kp : P → Prop)
    (ev_lin : ∀ c x, ev (c • x) = act c (ev x))
    (ev_ker : ∀ x, ev x = 1 → ∃ y, x = M • y)
    (ev_ker' : ∀ y, ev (M • y) = 1)
    (ev_K : ∀ x, Kp (ev x) ↔ ∃ v ∈ Λ, H₀ (U (ι x)) = M • v)
    (K_ev : ∀ g, Kp g → ∃ x, g = ev x)
    (𝔴 𝔟 : Ideal R) [h𝔴 : 𝔴.IsMaximal] (h𝔟 : 𝔟 ≠ ⊥) (s : R) (hs : s ∉ 𝔴)
    (kill : ∀ y ∈ 𝔴, ∀ v ∈ Λ, ∃ v' ∈ Λ, H₀ v' = (s * y) • v)
    (other : ∀ 𝔞 : Ideal R, 𝔞 ⊔ 𝔴 = ⊤ → 𝔟 ≤ 𝔞 → ∀ v ∈ Λ, H₀ v - v ∈ 𝔞 • Λ)
    (g : P) (hg : Kp g) (hb : ∀ b ∈ 𝔟, act b g = 1) : ∀ y ∈ 𝔴, act y g = 1 := by
  intro y hy
  obtain ⟨x, rfl⟩ := K_ev g hg
  have hxW : x ∈ Wm Λ ι J := (S.mem_W x).2 ((ev_K x).1 hg)
  have hkill : ∀ c : R, act c (ev x) = 1 → c • Ps Λ ι H₀ J ⟨x, hxW⟩ = 0 := by
    intro c hc
    rw [← map_smul]
    apply (S.ps_zero _).2
    obtain ⟨z, hz⟩ := ev_ker (c • x) (by rw [ev_lin]; exact hc)
    exact ⟨z, hz⟩
  have hback : ∀ c : R, c • Ps Λ ι H₀ J ⟨x, hxW⟩ = 0 → act c (ev x) = 1 := by
    intro c hc
    rw [← map_smul] at hc
    obtain ⟨z, hz⟩ := (S.ps_zero _).1 hc
    have hz' : c • x = M • z := hz
    rw [← ev_lin, hz', ev_ker']
  haveI : IsNoetherian R (Qt Λ H₀) :=
    isNoetherian_of_surjective _ (LinearMap.range_eq_top.2 (S.ps_surj))
  apply hback
  refine kill_of_pow 𝔴 𝔟 h𝔟 s hs (S.kill_Q 𝔴 s kill) ?_ _ (fun b hb' => hkill b (hb b hb')) y hy
  intro 𝔞 h1 h2
  rw [eq_top_iff]
  intro t _
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rw [mem_smul_top]
  have h3 := other 𝔞 h1 h2 v.1 v.2
  have hv : v.1 = H₀ v.1 - (H₀ v.1 - v.1) := by abel
  rw [hv]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨v.1, v.2, rfl⟩) (Submodule.mem_sup_right h3)
end Setup
end UpperTheory.TorsionCardinalitySetup
