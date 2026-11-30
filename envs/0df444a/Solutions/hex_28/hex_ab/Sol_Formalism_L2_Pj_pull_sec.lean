-- Prove2me | solution 1 for Formalism.L2.Pj.pull_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:39:20.198686+00:00
-- url     : https://prove2.me/submissions/afc3531f-bf81-4acd-8eae-00c5eb1b2b63

import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace Formalism.L2.Pj
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (G : SAB H (Sp R)) (t' : SAB H (Sp S)) {f : Sp S ⟶ Sp R}
    (m2 : SABMap t' G f) (θ : LB.Sec G.PP.L) :
    ∃ (w2 : LB.Iso t'.PP.L (G.PP.L.pull m2.φ)) (σ' : LB.Sec t'.PP.L),
      RigIso m2 w2 ∧ IsoMaps w2 σ' (thfPull G.PP.L m2.φ θ) := by
  obtain ⟨w2, hgen, hrig, -⟩ := m2.lin
  obtain ⟨σ', hσ'⟩ := sec_pull_down ((ReciprocityTheory.ChartRestriction.G.Geo.Tor.isGen_iff w2).1 hgen) G.PP.isLB t'.PP.isLB θ
  refine ⟨w2, σ', ⟨hgen, hrig⟩, fun i k => fn_ext fun y hy => ?_⟩
  have h1 : m2.φ y ∈ G.PP.L.U (i PUnit.unit) := mem_pull.1 hy.1
  have key := hσ' _ (𝟙 _) y (i PUnit.unit) k h1 hy.2
  have hl : gs (𝟙 _) y _ ((thfPull G.PP.L m2.φ θ).f i) = gs (𝟙 _ ≫ m2.φ) y _ (θ.f (i PUnit.unit)) :=
    gs_appLE m2.φ _ _ _ (𝟙 _) y hy.1 _
  rw [gs_res (𝟙 _) y _ hy, hl, key, gs_mul (𝟙 _) y _ hy, gs_res (𝟙 _) y _ hy]
  congr 1
  exact (gs_unit (𝟙 _) y _ hy (w2.s (i, k))).symm
end Formalism.L2.Pj
