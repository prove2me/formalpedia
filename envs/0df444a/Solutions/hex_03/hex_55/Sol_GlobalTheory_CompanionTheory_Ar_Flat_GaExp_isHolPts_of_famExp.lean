-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GaExp.isHolPts_of_famExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:03:31.549463+00:00
-- url     : https://prove2.me/submissions/79cc0b7f-56ba-46e6-bceb-3b84794ebd31

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_25.hex_e4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHolPtsOfFamExp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GaExp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieInh
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G] {g n : ℕ} {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)}
  {ψ : (Fin n → ℂ) → (R →+* ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.GaExp
theorem _root_.solution (e : FamExp G M B ψ) : IsHolPts B ψ := by
  have hS : ∀ r : R, IsOpen {bz : (Fin n → ℂ) × (Fin g → ℂ) | bz ∈ B ×ˢ Set.univ ∧
        ⊤ ≤ (e.ex bz.1 bz.2).left ⁻¹ᵁ ⊤} ∧
      DifferentiableOn ℂ (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => ψ bz.1 r)
        {bz : (Fin n → ℂ) × (Fin g → ℂ) | bz ∈ B ×ˢ Set.univ ∧ ⊤ ≤ (e.ex bz.1 bz.2).left ⁻¹ᵁ ⊤} := by
    intro r
    obtain ⟨ho, hd⟩ := e.hol ⊤ (cst G r)
    refine ⟨ho, hd.congr fun p _ => ?_⟩
    show ψ p.1 r = valAt' (e.ex p.1 p.2).left ⊤ (cst G r)
    rw [valAt'_top, ev_cst (ψ p.1) (e.ex p.1 p.2).left (Over.w (e.ex p.1 p.2)) r]
  have hmap : ∀ b ∈ B, ((b, (0 : Fin g → ℂ)) : (Fin n → ℂ) × (Fin g → ℂ)) ∈
      {bz : (Fin n → ℂ) × (Fin g → ℂ) | bz ∈ B ×ˢ Set.univ ∧ ⊤ ≤ (e.ex bz.1 bz.2).left ⁻¹ᵁ ⊤} :=
    fun b hb => ⟨⟨hb, Set.mem_univ _⟩, le_top⟩
  have hcont : Continuous fun b : Fin n → ℂ => ((b, (0 : Fin g → ℂ)) : (Fin n → ℂ) × (Fin g → ℂ)) :=
    continuous_id.prodMk continuous_const
  refine ⟨?_, fun r => ?_⟩
  · have h := (hS 0).1.preimage hcont
    convert h using 1
    ext b
    exact ⟨fun hb => hmap b hb, fun hb => hb.1.1⟩
  · have hdiff : DifferentiableOn ℂ (fun b : Fin n → ℂ => ((b, (0 : Fin g → ℂ)) : (Fin n → ℂ) × (Fin g → ℂ))) B :=
      (differentiable_id.prodMk (differentiable_const _)).differentiableOn
    exact (hS r).2.comp hdiff hmap
end GlobalTheory.CompanionTheory.Ar.Flat.GaExp
