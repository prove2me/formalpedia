-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.exists_local_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:49:49.398883+00:00
-- url     : https://prove2.me/submissions/b2eb8853-b66c-45b5-82be-b5e2e7b2afc9

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Theorems.hex_d8.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_box_of_eventually
import Theorems.hex_f5.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_lift_of_local
import Theorems.hex_f5.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_ex_inj_near
import Theorems.hex_fb.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_exists_local_log
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g n : ℕ}
  {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
theorem _root_.solution (e : FamExp G M B ψ) {m : ℕ} {B' : Set (Fin n → ℂ)}
    (u : ∀ b : Fin n → ℂ, (Fin m → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G)) (hsub : B' ⊆ B)
    (hu : ∀ b ∈ B', ∀ z w, u b (z + w) = u b z * u b w)
    (hhol : IsHolTo (B' ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin m → ℂ) => (u bz.1 bz.2).left))
    {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B') :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ b₀ ∈ W ∧ W ⊆ B' ∧
      ∃ hl : (Fin n → ℂ) → ((Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ)), (∀ b ∈ W, ∀ z, e.ex b (hl b z) = u b z) ∧
        ∀ z, DifferentiableOn ℂ (fun b => hl b z) W := by
  obtain ⟨k, hk0, hev⟩ := exists_local_log e u hsub hu hhol hb₀
  obtain ⟨W₁, hW₁, hb₀W₁, r₀, hr₀, hinj⟩ := ex_inj_near e (hsub hb₀)
  have hkc : ContinuousAt k (b₀, 0) := hev.self_of_nhds.1.continuousAt
  have hsmall : ∀ᶠ bz in 𝓝 (b₀, (0 : Fin m → ℂ)), k bz ∈ ball (0 : Fin g → ℂ) (r₀ / 2) :=
    hkc.eventually_mem (by rw [hk0]; exact ball_mem_nhds _ (half_pos hr₀))
  obtain ⟨W₂, hW₂, hb₀W₂, r, hr, hbox⟩ := box_of_eventually (hev.and hsmall)
  have hWB : ∀ b ∈ W₂, b ∈ B' := fun b hb => (hbox b hb 0 (mem_ball_self hr)).1.2.2
  obtain ⟨hl, hl1, hl2⟩ := lift_of_local (P := fun b => Over.mk (spMap (ψ b)) ⟶ G) e.ex u k
    (hW₁.inter hW₂) hr hr₀
    (fun b hb => e.add b (hsub (hWB b hb.2)))
    (fun b hb => hu b (hWB b hb.2))
    (fun b hb => hinj b hb.1)
    (fun b hb z hz => ⟨(hbox b hb.2 z hz).1.1, (hbox b hb.2 z hz).1.2.1, (hbox b hb.2 z hz).2⟩)
  exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hb₀W₁, hb₀W₂⟩, fun b hb => hWB b hb.2, hl, hl1, hl2⟩
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
