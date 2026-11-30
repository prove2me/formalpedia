-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.WeilPull.exists_gen_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:05:45.70806+00:00
-- url     : https://prove2.me/submissions/88f8a8e1-4a33-4506-9ef8-af429ba55554

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ca.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIff
import Theorems.hex_75.hex_71.Thm_P2M_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_gen_back__6d2fc6546ced
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilPull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.WeilPull
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (w : LB.Iso L' (L.pull F)) (hw : PGen w)
    {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (φ' : K → (Y' ⟶ X')) (ε : K → ℤ) (h : Y' ⟶ Y) (ρ : Y ⟶ Y')
    (hρ : h ≫ ρ = 𝟙 Y') (hc : ∀ k, ρ ≫ φ' k ≫ F = φ k) (a : LB.Gen (LB.LinComb L' φ' ε)) (ha : a.IsGen) :
    ∃ t : LB.Gen (LB.LinComb L φ ε), t.IsGen ∧ PMaps w φ' φ ε a t h := by
  obtain ⟨t, ht, m⟩ := exists_gen_back₀ hL hL' w hw φ (fun k => ρ ≫ φ' k) ε
    (fun k => by rw [Category.assoc]; exact hc k) (LB.pullGen L' φ' ε a ρ) (pullGen_isGen _ _ _ _ ha _)
  refine ⟨t, ht, fun Z r z p q hp hq => ?_⟩
  have e₀ : (r ≫ h) ≫ ρ = r := by rw [Category.assoc, hρ, Category.comp_id]
  have e₂ : ∀ k, (r ≫ h) ≫ ρ ≫ φ' k = r ≫ φ' k := fun k => by rw [← Category.assoc, e₀]
  have eρ : ρ ((r ≫ h) z) = r z := by
    show ((r ≫ h) ≫ ρ) z = r z
    rw [e₀]
  have pe : ∀ k, (ρ ≫ φ' k) ((r ≫ h) z) = φ' k (r z) := fun k => by
    show φ' k (ρ ((r ≫ h) z)) = _
    rw [eρ]
  have e := m Z (r ≫ h) z p q (fun k => by
    show F ((ρ ≫ φ' k) ((r ≫ h) z)) ∈ L.U (p k)
    rw [pe]; exact hp k) (fun k => by
    show (ρ ≫ φ' k) ((r ≫ h) z) ∈ L'.U (q k)
    rw [pe]; exact hq k)
  rw [Category.comp_id] at e
  refine e.trans ?_
  simp only [e₂]
  congr 1
  have hm : (r ≫ h) z ∈ ρ ⁻¹ᵁ LB.wchart L' φ' q := by
    show ρ ((r ≫ h) z) ∈ LB.wchart L' φ' q
    rw [eρ]; exact Set.mem_iInter.2 hq
  refine (gm_res (r ≫ h) z _ (Set.mem_iInter.2 fun k => by
      show (ρ ≫ φ' k) ((r ≫ h) z) ∈ L'.U (q k)
      rw [pe]; exact hq k) _).trans
    ((gm_pull (r ≫ h) ρ z _ hm _).trans ?_)
  rw [e₀]
  rfl
end GlobalTheory.CompanionTheory.Ar.WeilPull
