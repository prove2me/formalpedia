-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.eq_one_of_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:17.896655+00:00
-- url     : https://prove2.me/submissions/a123a76c-c7f7-47ad-bd6a-63719d7224e4

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
import Theorems.hex_a5.hex_c5.Thm_GroundTheory_PAdicHodge_EigenWitt_isSepClosure_padicAlgCl
import Theorems.hex_5c.hex_a3.Thm_GroundTheory_LocalField_dense_weilSubgroup
import Theorems.hex_ef.hex_98.Thm_GroundTheory_LocalField_mem_weilSubgroup_iff_unramifiedDegree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
open ValuativeRel
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution (ρ : Gal(PadicAlgCl p/L) →* ℂ_[p]) (hρ : Continuous ρ)
    {σ₀ : Gal(PadicAlgCl p/L)}
    (hσ₀ : unramifiedDegree L (PadicAlgCl p) σ₀ = Multiplicative.ofAdd 1) (h₀ : ρ σ₀ = 1)
    (hI : ∀ σ, unramifiedDegree L (PadicAlgCl p) σ = 1 → ρ σ = 1) (σ : Gal(PadicAlgCl p/L)) :
    ρ σ = 1 := by
  have := isSepClosure_padicAlgCl (L := L)
  let H : Subgroup Gal(PadicAlgCl p/L) :=
    { carrier := {τ | ρ τ = 1}
      mul_mem' := fun {a b} (ha : ρ a = 1) (hb : ρ b = 1) => show ρ (a * b) = 1 by
        rw [map_mul, ha, hb, one_mul]
      one_mem' := map_one ρ
      inv_mem' := fun {a} (ha : ρ a = 1) => show ρ a⁻¹ = 1 by
        calc ρ a⁻¹ = ρ a⁻¹ * ρ a := by rw [ha, mul_one]
          _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one] }
  have hclosed : IsClosed (H : Set Gal(PadicAlgCl p/L)) := isClosed_eq hρ continuous_const
  have hW : (weilSubgroup L (PadicAlgCl p) : Set Gal(PadicAlgCl p/L)) ⊆ H := by
    intro τ hτ
    obtain ⟨n, hn⟩ := mem_weilSubgroup_iff_unramifiedDegree.1 hτ
    have hdeg : unramifiedDegree L (PadicAlgCl p) (σ₀ ^ n) = unramifiedDegree L (PadicAlgCl p) τ := by
      rw [map_zpow, hσ₀, hn, ← ofAdd_zsmul, zsmul_one]
    have h1 : unramifiedDegree L (PadicAlgCl p) ((σ₀ ^ n)⁻¹ * τ) = 1 := by
      rw [map_mul, map_inv, hdeg, inv_mul_cancel]
    have hσ₀H : σ₀ ∈ H := h₀
    have hpow : σ₀ ^ n ∈ H := H.zpow_mem hσ₀H n
    have hrest : (σ₀ ^ n)⁻¹ * τ ∈ H := hI _ h1
    have := H.mul_mem hpow hrest
    rwa [mul_inv_cancel_left] at this
  have hsub : closure (weilSubgroup L (PadicAlgCl p) : Set Gal(PadicAlgCl p/L)) ⊆ H :=
    closure_minimal hW hclosed
  rw [(dense_weilSubgroup L (PadicAlgCl p)).closure_eq] at hsub
  exact hsub (Set.mem_univ σ)
end GroundTheory.PAdicHodge.EigenWitt
