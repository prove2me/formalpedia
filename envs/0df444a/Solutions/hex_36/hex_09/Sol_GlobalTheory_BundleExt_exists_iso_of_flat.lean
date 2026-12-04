-- Prove2me | solution 1 for GlobalTheory.BundleExt.exists_iso_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:29:29.668963+00:00
-- url     : https://prove2.me/submissions/a9bb6ce6-9f70-4db5-809a-78aa19768a04

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
import Theorems.hex_e1.hex_d4.Thm_GlobalTheory_BundleExt_exists_push
import Theorems.hex_9a.hex_59.Thm_GlobalTheory_BundleExt_exists_local_unit
import Theorems.hex_c4.hex_5d.Thm_GlobalTheory_BundleExt_exists_iso_of_local
import Theorems.hex_e1.hex_fb.Thm_GlobalTheory_BundleExt_gm_eq_of_dense
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_5d.hex_18.Thm_GlobalTheory_RigidSections_exists_push
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_2a.hex_a0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull__6a8fb3a1b1a4
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BundleExt
open TopologicalSpace
variable {X₀ X Y : Scheme.{0}}
namespace GlobalTheory.BundleExt
theorem _root_.solution [IsIntegral X] [IsLocallyNoetherian X] (q₀ : X₀ ⟶ X) [IsOpenImmersion q₀] [IsDominant q₀]
    {L : LB Y} {L' : LB X} (hL : L.IsLB) (hL' : L'.IsLB) (ψ : X ⟶ Y) (F : X₀ ⟶ Y) (hF : F = q₀ ≫ ψ)
    (w : LB.Iso (L'.pull q₀) (L.pull F)) (hw : w.IsGen)
    (H : ∀ x : X, x ∉ Set.range q₀ → ∃ (T : Scheme.{0}) (g : T ⟶ X) (j : L.ι) (k : L'.ι) (v : Γ(T, ⊤)ˣ), Flat g ∧
      x ∈ Set.range g ∧ ψ x ∈ L.U j ∧ x ∈ L'.U k ∧ ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ X₀), r ≫ q₀ = ρ ≫ g →
        ∀ z : Z, Geo.Tor.gw w r z j (fun _ => k) = gm ρ z ⊤ v) :
    ∃ w' : LB.Iso L' (L.pull ψ), w'.IsGen ∧ ∀ (T : Scheme.{0}) (g : T ⟶ X) (j : L.ι) (k : L'.ι) (v : Γ(T, ⊤)ˣ),
      Flat g → (∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ X₀), r ≫ q₀ = ρ ≫ g →
        ∀ z : Z, Geo.Tor.gw w r z j (fun _ => k) = gm ρ z ⊤ v) →
      ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (z : Z), ψ (g (ρ z)) ∈ L.U j → g (ρ z) ∈ L'.U k →
        Geo.Tor.gw w' (ρ ≫ g) z j k = gm ρ z ⊤ v := by
  subst hF
  have : IsSchemeTheoreticallyDominant q₀ := .of_isDominant _
  obtain ⟨w', hw', e⟩ := exists_iso_of_local q₀ ψ w ((isGen_iff w).1 hw) fun x => by
    by_cases hx : x ∈ Set.range q₀
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨j, hj⟩ := exists_chart hL (ψ (q₀ y))
      obtain ⟨k, hk⟩ := exists_chart hL' (q₀ y)
      obtain ⟨c, hc⟩ := exists_push q₀ ((L.pull (q₀ ≫ ψ)).U (fun _ => j) ⊓ (L'.pull q₀).U (fun _ => k))
        (w.s (fun _ => j, fun _ => k))
      exact ⟨j, k, _, c, ⟨y, ⟨mem_pull₂.2 hj, mem_pull.2 hk⟩, rfl⟩, hj, hk, fun Z r z _ h₁ h₂ =>
        hc Z r z ⟨mem_pull₂.2 h₁, mem_pull.2 h₂⟩⟩
    · obtain ⟨T, g, j, k, v, hg, ⟨p, rfl⟩, hj, hk, hv⟩ := H x hx
      obtain ⟨y, hy⟩ := q₀.denseRange.exists_mem_open (ψ ⁻¹ᵁ L.U j ⊓ L'.U k).isOpen ⟨g p, hj, hk⟩
      obtain ⟨V, c, hV, hc⟩ := exists_local_unit q₀ ((L.pull (q₀ ≫ ψ)).U (fun _ => j) ⊓ (L'.pull q₀).U (fun _ => k))
        ⟨y, mem_pull₂.2 hy.1, mem_pull.2 hy.2⟩ (w.s (fun _ => j, fun _ => k)) g v hv p
      exact ⟨j, k, V, c, hV, hj, hk, fun Z r z h h₁ h₂ => hc Z r z h ⟨mem_pull₂.2 h₁, mem_pull.2 h₂⟩⟩
  refine ⟨w', hw', fun T g j k v hg hv Z ρ z hj hk => ?_⟩
  refine gm_eq_of_dense q₀ g _ v (fun Z ρ r z hr hz => ?_) ρ z ⟨mem_pull.2 hj, hk⟩
  have hp : q₀ (r z) = g (ρ z) := congrArg (fun f => f z) hr
  rw [← hv Z ρ r hr z, ← e Z r z j k (by rw [hp]; exact mem_pull.1 hz.1) (by rw [hp]; exact hz.2), hr]
  rfl
end GlobalTheory.BundleExt
