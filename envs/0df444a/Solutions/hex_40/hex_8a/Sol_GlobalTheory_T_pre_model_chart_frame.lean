-- Prove2me | solution 1 for GlobalTheory.T.pre_model_chart_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:14:19.319055+00:00
-- url     : https://prove2.me/submissions/b1c15af0-4926-456b-bda4-2699f72e2c34

import Mathlib
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartFrame
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_64.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartFrameStatement
import Theorems.hex_9d.hex_79.Thm_GlobalTheory_FlagEmb_QuotLine_exists_isLine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : Pre Y i₀) (L : FinLB (Y Z.i).X) (aff : ∀ i, IsAffineOpen (L.U i)) (M : ℕ) (crd : Crd (Y Z.i).t L M) (ι : Fin Z.m → Fin L.n) (ρ : ∀ a, Γ((Y Z.i).X, L.U (ι a)) →+* Γ(Z.X, (Z.U a).1)) (g : ∀ en : En Dw.mult, Z.X ⟶ PSpace (Z.i.c.V W) (plN M en.1)), Comparison₂ Z L aff crd ι ρ g → ∀ en₀ en₁ : En Dw.mult, en₁.1 = en₀.1 + 1 → ∃ (L' : FinLB Z.X) (ix : Fin L'.n → Fin L.n) (q₀ : Fin L'.n → Fin (plN M en₀.1 + 1)) (q₁ : Fin L'.n → Fin (plN M en₁.1 + 1)) (r : ∀ (a : Fin Z.m) (i : Fin L'.n), Γ(Z.X, (Z.U a).1 ⊓ L'.U i)ˣ), IsLine Z L aff crd g en₀ en₁ L' ix q₀ q₁ r := by
  first | exact @GlobalTheory.FlagEmb.QuotLine.exists_isLine | exact GlobalTheory.FlagEmb.QuotLine.exists_isLine | (intros; apply GlobalTheory.FlagEmb.QuotLine.exists_isLine <;> assumption)
end _root_.GlobalTheory.T
