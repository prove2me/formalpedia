-- Prove2me | solution 1 for P2M_LateralTheory_E_ProjectiveLineCharts__transport_3f8f72ce1281
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:36:22.687952+00:00
-- url     : https://prove2.me/submissions/5c4afac8-8791-4d76-a8c8-061fd2ef2986

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
import Theorems.hex_7f.hex_c3.Thm_P2M_LateralTheory_E_ProjectiveLineCharts__res_app_6401a63bb7f8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.ProjectiveLineCharts₂
namespace LateralTheory.E.ProjectiveLineCharts₂
theorem _root_.solution {X Y : Scheme.{0}} (g : X ⟶ Y) {U V : Y.Opens} (s : Γ(Y, U)) (s' : Γ(Y, V))
    (h1 : U ⊔ V = ⊤) (h2 : Y.basicOpen s = U ⊓ V) (h3 : Y.basicOpen s' = U ⊓ V)
    (h4 : Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s *
      Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op s' = 1) :
    g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤ ∧ X.basicOpen (g.app U s) = g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ∧
    X.basicOpen (g.app V s') = g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ∧
    X.presheaf.map (homOfLE (inf_le_left : g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)).op (g.app U s) *
      X.presheaf.map (homOfLE (inf_le_right : g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ≤ g ⁻¹ᵁ V)).op (g.app V s') = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Scheme.Hom.preimage_sup, h1]; rfl
  · rw [← Scheme.preimage_basicOpen, h2]; rfl
  · rw [← Scheme.preimage_basicOpen, h3]; rfl
  · erw [res_app g inf_le_left s, res_app g inf_le_right s', ← map_mul, h4]
    exact map_one _
end LateralTheory.E.ProjectiveLineCharts₂
