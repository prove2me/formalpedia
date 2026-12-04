-- Prove2me | solution 1 for GlobalTheory.RealQuot.rad_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:39:22.017357+00:00
-- url     : https://prove2.me/submissions/03468f47-ff2d-4e24-8426-3ae6ae66d774

import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open GlobalTheory GlobalTheory.RealQuot
namespace GlobalTheory.RealQuot
theorem _root_.solution : ∀ (ι Q Pi : Type) [AddCommGroup Q] [Module ℂ Q] [AddCommGroup Pi] [Module ℂ Pi] (ρ : ι → Module.End ℂ Q)
  (C : Submodule ℂ Q) (σ : ι → Module.End ℂ Pi) (β : Q →ₗ[ℂ] Pi),
  (∀ i, β ∘ₗ ρ i = σ i ∘ₗ β) → C ≤ LinearMap.ker β → GlobalTheory.RealQuot.rad ρ C ≠ ⊤ →
  (∀ N : Submodule ℂ Pi, GlobalTheory.RealQuot.IsStab σ N → ∃ N' : Submodule ℂ Pi, GlobalTheory.RealQuot.IsStab σ N' ∧ IsCompl N N') →
  GlobalTheory.RealQuot.rad ρ C ≤ LinearMap.ker β := by
  intro ι Q Pi _ _ _ _ ρ C σ β hi hk hrad hss
  by_contra hne
  have hKs : IsStab ρ (LinearMap.ker β) := fun i x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, hi i, LinearMap.comp_apply, hx, map_zero]
  have hK : LinearMap.ker β ≠ ⊤ := fun h => hne (h ▸ le_top)
  have hTs : IsStab σ ((rad ρ C).map β) := by
    rintro i _ ⟨x, hx, rfl⟩
    exact ⟨ρ i x, isStab_rad ρ C i x hx, by rw [← LinearMap.comp_apply, hi i, LinearMap.comp_apply]⟩
  obtain ⟨N', hN's, hc⟩ := hss _ hTs
  have hUs : IsStab ρ (N'.comap β) := fun i x hx => by
    show β (ρ i x) ∈ N'
    rw [← LinearMap.comp_apply, hi i, LinearMap.comp_apply]
    exact hN's i _ hx
  have hCU : C ≤ N'.comap β := fun x hx => by
    show β x ∈ N'
    rw [LinearMap.mem_ker.1 (hk hx)]
    exact N'.zero_mem
  have hsup : rad ρ C ⊔ N'.comap β = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : β x ∈ (rad ρ C).map β ⊔ N' := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨t, ht, n, hn, htn⟩ := Submodule.mem_sup.1 h1
    obtain ⟨r, hr, rfl⟩ := ht
    have h2 : x - r ∈ N'.comap β := by
      show β (x - r) ∈ N'
      rw [map_sub, ← htn, add_sub_cancel_left]
      exact hn
    have h3 := Submodule.add_mem_sup hr h2
    rwa [add_sub_cancel] at h3
  by_cases hU : N'.comap β = ⊤
  · apply hne
    intro x hx
    have h1 : β x ∈ (rad ρ C).map β := ⟨x, hx, rfl⟩
    have h2 : β x ∈ N' := by
      have : x ∈ N'.comap β := hU ▸ Submodule.mem_top
      exact this
    have h3 : β x ∈ (rad ρ C).map β ⊓ N' := Submodule.mem_inf.2 ⟨h1, h2⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at h3
    exact h3
  · exact hrad (eq_top_iff.2 (hsup ▸ sup_le le_rfl (le_sSup ⟨hUs, hCU, hU⟩)))
end GlobalTheory.RealQuot
