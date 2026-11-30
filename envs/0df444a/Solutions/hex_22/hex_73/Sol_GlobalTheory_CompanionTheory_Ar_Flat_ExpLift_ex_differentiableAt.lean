-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.ex_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:51:23.802025+00:00
-- url     : https://prove2.me/submissions/88d28522-d15e-4596-94fd-4180e40712e1

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution (e : FamExp G M B ψ) {b : Fin n → ℂ} (hb : b ∈ B) (U : G.left.Opens)
    (f : Γ(G.left, U)) (h : ⊤ ≤ (e.ex b 0).left ⁻¹ᵁ U) :
    DifferentiableAt ℂ (fun z => valAt' (e.ex b z).left U f) 0 := by
  obtain ⟨hS, hD⟩ := e.hol U f
  have hmem : (b, (0 : Fin g → ℂ)) ∈ B ×ˢ Set.univ ∧ ⊤ ≤ (e.ex b 0).left ⁻¹ᵁ U :=
    ⟨⟨hb, Set.mem_univ _⟩, h⟩
  have hDa := (hD _ hmem).differentiableAt (hS.mem_nhds hmem)
  exact hDa.comp (0 : Fin g → ℂ) ((differentiableAt_const b).prodMk differentiableAt_id)
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
