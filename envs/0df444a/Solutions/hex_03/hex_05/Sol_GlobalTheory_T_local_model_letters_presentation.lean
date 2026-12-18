-- Prove2me | solution 1 for GlobalTheory.T.local_model_letters_presentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T10:52:35.828726+00:00
-- url     : https://prove2.me/submissions/2a39ce6c-4f65-4385-82b5-9bd205b319cb

import Mathlib
import Definitions.hex_04.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPresentation
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_ff.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPresentationStatement
import Theorems.hex_19.hex_56.Thm_GlobalTheory_ChainPts_DualPres_exists_dual_pres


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
open GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (Z : LocM.Mdl Y i₀) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}
  (h : B.X ⟶ Z.X) {r : ℕ} (x : Fin r → Letter Dw) (oo : EPres B (𝓞 E)) (π : Γ(B.X, ⊤)) (u : oo.E ⟶ oo.E'),
  u ≫ oo.ψ = smulA _ π → IsEqLatPres Z h (fun k => x k.rev) true oo →
    ∃ (lw : EPres B (𝓞 E)) (wl : lw.E ⟶ lw.E'), lw.ψ ≫ wl = smulA _ π ∧ IsEqLatPres Z h x false lw := by
  first | exact @GlobalTheory.ChainPts.DualPres.exists_dual_pres | exact GlobalTheory.ChainPts.DualPres.exists_dual_pres | (intros; apply GlobalTheory.ChainPts.DualPres.exists_dual_pres <;> assumption)
end _root_.GlobalTheory.T
