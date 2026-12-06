-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.coverOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:05:01.620959+00:00
-- url     : https://prove2.me/submissions/d7a4eab4-b26e-4f11-b9d4-1fe521156cca

import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOf
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GaloisActionWeightSpectralE1Apply
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_0c.hex_4a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOfPf
import Theorems.hex_6e.hex_8b.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_CoverOfPf_isHT_tr
import Theorems.hex_7c.hex_b0.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_CoverOfPf_etMat_tr
import Theorems.hex_c2.hex_e9.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_CoverOfPf_hodgeMat_tr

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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
open CoverOfPf
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution : CoverOf := by
  intro hG l _ K H J ι hcov n
  obtain ⟨hfr, Φ, hHT, hnat⟩ := hG l K n
  obtain ⟨MZ, eZ, ⟨hSm, hd, -⟩, hqZ, hj⟩ := hcov
  obtain ⟨FZ, -⟩ := hfr MZ hSm hd
  refine ⟨trFrame FZ eZ hqZ, Φ MZ hSm hd FZ, isHT_tr FZ eZ hqZ _ (hHT MZ hSm hd FZ), fun j => ?_⟩
  obtain ⟨W, c, G, hG1, hG2, a, I, hI, σ, hgal, hspl, MW, eW, ⟨hSmW, hdW, -⟩, ⟨uc, huc, hc⟩, hi⟩ := hj j
  have hqW : eW.hom ≫ c ≫ H.q = MW.q := by
    rw [← Category.assoc, ← hc, Category.assoc, hqZ, CrystallineSemistableComparison.Model.genMap_q]
  have hσ : ∀ i, (σ i ≫ H.t (ι j)) ≫ H.q = c ≫ H.q := by
    intro i
    obtain ⟨ui, hui, h⟩ := hi i
    rw [← cancel_epi eW.hom, hqW, ← Category.assoc, ← Category.assoc, Category.assoc eW.hom, ← h, Category.assoc, hqZ,
      CrystallineSemistableComparison.Model.genMap_q]
  obtain ⟨FW, -⟩ := hfr MW hSmW hdW
  refine ⟨W, c, G, hG1, hG2, a, I, hI, σ, hσ, hgal, hspl, trFrame FW eW hqW, Φ MW hSmW hdW FW, ?_, fun i => ?_⟩
  · rw [etMat_tr FZ FW eZ hqZ eW hqW rfl (CrystallineSemistableComparison.Model.genMap_q uc huc) hc,
      hodgeMat_tr FZ FW eZ hqZ eW hqW rfl (CrystallineSemistableComparison.Model.genMap_q uc huc) hc]
    exact hnat MZ MW hSm hSmW hd hdW FZ FW uc huc
  · obtain ⟨ui, hui, h⟩ := hi i
    rw [etMat_tr FZ FW eZ hqZ eW hqW (hσ i) (CrystallineSemistableComparison.Model.genMap_q ui hui) h,
      hodgeMat_tr FZ FW eZ hqZ eW hqW (hσ i) (CrystallineSemistableComparison.Model.genMap_q ui hui) h]
    exact hnat MZ MW hSm hSmW hd hdW FZ FW ui hui
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
