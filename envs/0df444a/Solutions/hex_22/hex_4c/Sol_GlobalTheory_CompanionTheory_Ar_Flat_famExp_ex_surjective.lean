-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.famExp_ex_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:38:20.799392+00:00
-- url     : https://prove2.me/submissions/05327e13-f107-425a-ba47-ed706f3c4e7c

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Definitions.hex_01.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiAbelianExponentialAlongDisc
import Definitions.hex_57.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExponentialSurjectiveSemiabelian
import Theorems.hex_10.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_linear_lift_of_additive_family
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_a5.hex_f8.Thm_GlobalTheory_RelExp_exists_exp_along_disc
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open ExpOnto
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (g n : ℕ)
    (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (B : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (R →+* ℂ))
    (e : FamExp G M B ψ), IsSemiAbelian G → ∀ b ∈ B, Function.Surjective (e.ex b) := by
  intro R _ G _ _ g n M B ψ e hG b hb
  have hc : IsHolTo (Metric.ball (0 : ℂ) 1) (fun _ : ℂ => spMap (ψ b)) :=
    fun U f => ⟨Metric.isOpen_ball.inter isOpen_const, differentiableOn_const _⟩
  obtain ⟨m, ρ, u, hρ, -, -, hu, -⟩ := GlobalTheory.RelExp.exists_exp_along_disc (Sp R) G (fun _ => spMap (ψ b)) 1 hG one_pos hc
  obtain ⟨hadd, hsurj, hhol, -⟩ := hu 0 (Metric.mem_ball_self hρ)
  obtain ⟨h, -, hh⟩ := exists_linear_lift_of_additive_family R G g 0 M Set.univ (fun _ => ψ b) (atPoint e hb) m Set.univ
    (fun _ z => u 0 z) isOpen_univ subset_rfl (fun _ _ z w => hadd z w)
    (isHolTo_const_param (V := Fin 0 → ℂ) (X := G.left) (c := fun z => (u 0 z).left) hhol)
  intro x
  obtain ⟨z, rfl⟩ := hsurj x
  exact ⟨h 0 z, (hh 0 trivial).1 z⟩
end GlobalTheory.CompanionTheory.Ar.Flat
