-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_linear_lift_of_additive_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:45.043728+00:00
-- url     : https://prove2.me/submissions/64759620-222f-4afc-b32d-e65c1a627d7e

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Theorems.hex_13.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_linear_unique
import Theorems.hex_f5.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_ex_inj_near
import Theorems.hex_22.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_ex_differentiableAt
import Theorems.hex_25.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_exists_local_linear
import Theorems.hex_7c.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_isDerivAt0_comp_lin
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open ExpLift
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (g n : ℕ) (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (B : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (R →+* ℂ)) (e : FamExp G M B ψ) (m : ℕ) (B' : Set (Fin n → ℂ)) (u : ∀ b : Fin n → ℂ, (Fin m → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G)), IsOpen B' → B' ⊆ B → (∀ b ∈ B', ∀ z w, u b (z + w) = u b z * u b w) → IsHolTo (B' ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin m → ℂ) => (u bz.1 bz.2).left) → ∃ h : (Fin n → ℂ) → ((Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ)), (∀ z, DifferentiableOn ℂ (fun b => h b z) B') ∧ ∀ b ∈ B', (∀ z, e.ex b (h b z) = u b z) ∧ (∀ h' : (Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ), (∀ z, e.ex b (h' z) = u b z) → h' = h b) ∧ ∀ z v, IsDerivAt0 (fun z => (u b z).left) z v ↔ IsDerivAt0 (fun z => (e.ex b z).left) (h b z) v := by
  intro R _ G _ _ g n M B ψ e m B' u hB' hsub hu hhol
  classical
  have hloc := fun b (hb : b ∈ B') => exists_local_linear e u hsub hu hhol hb
  have huniq : ∀ b ∈ B', ∀ h₁ h₂ : (Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ), (∀ z, e.ex b (h₁ z) = u b z) →
      (∀ z, e.ex b (h₂ z) = u b z) → h₁ = h₂ := by
    intro b hb h₁ h₂ e₁ e₂
    obtain ⟨W, -, hbW, r, hr, hinj⟩ := ex_inj_near e (hsub hb)
    exact linear_unique (e.ex b) hr (hinj b hbW) h₁ h₂ (fun z => (e₁ z).trans (e₂ z).symm)
  have hexl : ∀ b ∈ B', ∃ L : (Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ z, e.ex b (L z) = u b z := by
    intro b hb
    obtain ⟨W, -, hbW, -, hl, hl1, -⟩ := hloc b hb
    exact ⟨hl b, hl1 b hbW⟩
  let h : (Fin n → ℂ) → ((Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ)) := fun b =>
    if hb : ∃ L : (Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ z, e.ex b (L z) = u b z then hb.choose else 0
  have hh : ∀ b ∈ B', ∀ z, e.ex b (h b z) = u b z := by
    intro b hb
    have hx := hexl b hb
    rw [show h b = hx.choose from dif_pos hx]
    exact hx.choose_spec
  refine ⟨h, ?_, fun b hb => ⟨hh b hb, fun h' hh' => huniq b hb h' (h b) hh' (hh b hb), fun z v => ?_⟩⟩
  · intro z b₀ hb₀
    obtain ⟨W, hW, hb₀W, hWB, hl, hl1, hl2⟩ := hloc b₀ hb₀
    have heq : (fun b => hl b z) =ᶠ[𝓝 b₀] fun b => h b z := by
      filter_upwards [hW.mem_nhds hb₀W] with b hb
      rw [huniq b (hWB hb) (hl b) (h b) (hl1 b hb) (hh b (hWB hb))]
    exact (((hl2 z b₀ hb₀W).differentiableAt (hW.mem_nhds hb₀W)).congr_of_eventuallyEq
      heq.symm).differentiableWithinAt
  · have hfun : (fun z => (u b z).left) = fun z => (e.ex b (h b z)).left := by
      funext z
      rw [hh b hb z]
    rw [hfun]
    exact isDerivAt0_comp_lin (fun z => (e.ex b z).left)
      (fun U f hU => ex_differentiableAt e (hsub hb) U f hU) (h b) z v
end GlobalTheory.CompanionTheory.Ar.Flat
