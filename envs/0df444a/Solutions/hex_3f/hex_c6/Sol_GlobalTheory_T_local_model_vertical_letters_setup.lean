-- Prove2me | solution 1 for GlobalTheory.T.local_model_vertical_letters_setup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:15:12.392742+00:00
-- url     : https://prove2.me/submissions/8f8f280e-0891-410b-9a8d-4ee3bf8b2bae

import Mathlib
import Definitions.hex_14.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelVerticalLettersSetup
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelVerticalLettersSetupStatement
import Theorems.hex_7c.hex_60.Thm_GlobalTheory_ChainPts_PullHT_isHTPair_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} (Z : GlobalTheory.LocM.Mdl Y i₀) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B₁ B : GlobalTheory.Vert.Model O) (g : GlobalTheory.Vert.Model.Hom B B₁) (h₁ : B₁.X ⟶ Z.X) {r : ℕ} (x : Fin r → Letter Dw) (lw oo : EPres B₁ (𝓞 E)), IsHTPair Z h₁ x lw oo → ∃ lw' oo' : EPres B (𝓞 E), IsHTPair Z (g.f ≫ h₁) x lw' oo' := by
  first | exact @GlobalTheory.ChainPts.PullHT.isHTPair_pull | exact GlobalTheory.ChainPts.PullHT.isHTPair_pull | (intros; apply GlobalTheory.ChainPts.PullHT.isHTPair_pull <;> assumption)
end _root_.GlobalTheory.T
