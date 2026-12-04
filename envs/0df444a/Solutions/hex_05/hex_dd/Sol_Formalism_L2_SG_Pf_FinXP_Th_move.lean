-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.Th_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:20:21.063708+00:00
-- url     : https://prove2.me/submissions/03be4226-7c40-4e8c-b057-223f3c8fbe78

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_bc.hex_90.Thm_Formalism_L2_SG_Pf_FinXP_Hp_le_orthF
import Theorems.hex_71.hex_69.Thm_Formalism_L2_SG_Pf_FinXP_Hp_le_orthG
import Theorems.hex_e9.hex_13.Thm_Formalism_L2_SG_Pf_FinXP_Hp_move
import Theorems.hex_c5.hex_4a.Thm_Formalism_L2_SG_Pf_FinXP_mem_map_iff
import Theorems.hex_4f.hex_c5.Thm_Formalism_L2_SG_Pf_FinXP_key_mod
import Theorems.hex_45.hex_78.Thm_Formalism_L2_SG_Pf_FinXP_mem_ThPairs
import Theorems.hex_d7.hex_70.Thm_Formalism_L2_SG_Pf_FinXP_mem_Th
import Theorems.hex_15.hex_3c.Thm_Formalism_L2_SG_Pf_Xsp_DC
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_69.hex_9b.Thm_Formalism_YangianSpanCharacter_P_key_mod
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_b8.hex_59.Thm_PI_ScalarPairDr_W_mem_ThPairs
import Theorems.hex_f6.hex_4b.Thm_PI_UnitaryGroupMassFormula_BetaIndep_mem_ThPairs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {G₁ G₂ K₁ K₂ : LFlag S r T'}
    {n₁ n₂ m₁ m₂ β τ : S.V ≃ₗ[E] S.V}
    (hn₁ : n₁ ∈ NLam Λ F) (hn₂ : n₂ ∈ NLam Λ F) (hm₁ : m₁ ∈ NLam Λ G₁) (hm₂ : m₂ ∈ NLam Λ G₂)
    (hf₁ : ∀ a, frame K₁ a = n₁ (m₁ (frame G₁ a))) (hz₁ : K₁.zt = n₁ (m₁ G₁.zt))
    (hf₂ : ∀ a, frame K₂ a = n₂ (m₂ (frame G₂ a))) (hz₂ : K₂.zt = n₂ (m₂ G₂.zt))
    (hLF : IsLift Λ F) (hL₁ : IsLift Λ G₁) (hL₂ : IsLift Λ G₂)
    (hsF : Xsp F ≤ spanE S (XLam Λ F)) (hs₁ : Xsp G₁ ≤ spanE S (XLam Λ G₁))
    (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hβX : (Xsp G₁).map (β : S.V →ₗ[E] S.V) = Xsp G₂)
    (hτX : ∀ x ∈ Xsp G₁, τ x ∈ Xsp G₁) (hτ : ∀ x ∈ orth S (Xsp G₁), τ x - x ∈ Xsp G₁) :
    Th Λ F K₁ K₂ (n₂ * m₂ * β * τ * m₁⁻¹ * n₁⁻¹) = (Th Λ F G₁ G₂ β).map (n₁ : S.V →ₗ[E] S.V) := by
  have hH₁ := Hp_move hn₁ hm₁ hf₁ hz₁ hLF hL₁
  have hH₂ := Hp_move hn₂ hm₂ hf₂ hz₂ hLF hL₂
  have hX₂ : Xsp K₂ = (Xsp G₂).map (n₂ : S.V →ₗ[E] S.V) := Xsp_DC hm₂ hf₂
  have happ : ∀ x, (n₂ * m₂ * β * τ * m₁⁻¹ * n₁⁻¹) (n₁ x) = n₂ (m₂ (β (τ (m₁.symm x)))) := by
    intro x
    show n₂ (m₂ (β (τ (m₁.symm (n₁.symm (n₁ x)))))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hXX : ∀ {x₁ x₂ : S.V}, x₁ ∈ orth S (Xsp F) → x₂ ∈ orth S (Xsp F) →
      (n₁ x₁ - n₂ x₂ ∈ Xsp F ↔ x₁ - x₂ ∈ Xsp F) := by
    intro x₁ x₂ h1 h2
    have a := hn₁.2.2 x₁ h1
    have b := hn₂.2.2 x₂ h2
    constructor
    · intro c
      have : x₁ - x₂ = (n₁ x₁ - n₂ x₂) - (n₁ x₁ - x₁) + (n₂ x₂ - x₂) := by abel
      rw [this]; exact add_mem (sub_mem c a) b
    · intro c
      have : n₁ x₁ - n₂ x₂ = (x₁ - x₂) + (n₁ x₁ - x₁) - (n₂ x₂ - x₂) := by abel
      rw [this]; exact sub_mem (add_mem c a) b
  ext y
  rw [mem_Th, Submodule.mem_map]
  constructor
  · rintro ⟨y₂, hp⟩
    rw [mem_ThPairs] at hp
    obtain ⟨hy, hy₂, h12, hb⟩ := hp
    rw [hH₁, mem_map_iff] at hy
    rw [hH₂, mem_map_iff] at hy₂
    refine ⟨n₁.symm y, ?_, n₁.apply_symm_apply y⟩
    rw [mem_Th]
    refine ⟨n₂.symm y₂, ?_⟩
    rw [mem_ThPairs]
    have e1 : n₁ (n₁.symm y) = y := n₁.apply_symm_apply y
    have e2 : n₂ (n₂.symm y₂) = y₂ := n₂.apply_symm_apply y₂
    refine ⟨hy, hy₂, (hXX (Hp_le_orthF _ hsF hy) (Hp_le_orthF _ hsF hy₂)).1 (by rw [e1, e2]; exact h12), ?_⟩
    set x₁ := n₁.symm y with hx₁def
    set x₂ := n₂.symm y₂ with hx₂def
    have hx₁ : x₁ ∈ Hp Λ F G₁ := hy
    rw [← e1, ← e2, happ, hX₂, mem_map_iff, map_sub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hb
    have hk := key_mod hm₁ hm₂ hβ hβX hτX hτ (Hp_le_orthG F hs₁ hx₁)
    have : β x₁ - x₂ = (m₂ (β (τ (m₁.symm x₁))) - x₂) - (m₂ (β (τ (m₁.symm x₁))) - β x₁) := by abel
    rw [this]; exact sub_mem hb hk
  · rintro ⟨x₁, hx, rfl⟩
    rw [mem_Th] at hx
    obtain ⟨x₂, hp⟩ := hx
    rw [mem_ThPairs] at hp
    obtain ⟨hx₁, hx₂, h12, hb⟩ := hp
    refine ⟨n₂ x₂, ?_⟩
    rw [mem_ThPairs]
    refine ⟨hH₁ ▸ Submodule.mem_map_of_mem hx₁, hH₂ ▸ Submodule.mem_map_of_mem hx₂,
      (hXX (Hp_le_orthF _ hsF hx₁) (Hp_le_orthF _ hsF hx₂)).2 h12, ?_⟩
    show (n₂ * m₂ * β * τ * m₁⁻¹ * n₁⁻¹) (n₁ x₁) - n₂ x₂ ∈ Xsp K₂
    rw [happ, hX₂, mem_map_iff, map_sub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    have hk := key_mod hm₁ hm₂ hβ hβX hτX hτ (Hp_le_orthG F hs₁ hx₁)
    have : m₂ (β (τ (m₁.symm x₁))) - x₂ = (m₂ (β (τ (m₁.symm x₁))) - β x₁) + (β x₁ - x₂) := by abel
    rw [this]; exact add_mem hk hb
end Formalism.L2.SG.Pf.FinXP
