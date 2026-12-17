-- Prove2me | solution 1 for GlobalTheory.T.flag_torus_algebraically_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:13.117367+00:00
-- url     : https://prove2.me/submissions/f3fc8c49-1a9d-4e9f-8c7f-529566b1cd83

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagTorusAlgebraicallyClosed
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_db.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagTorusAlgebraicallyClosedStatement
import Theorems.hex_a4.hex_5c.Thm_GlobalTheory_ShFam_Horiz_carriedC_flagTor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (σ : c.F →+* ℂ) (N : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ N) (Φ : FlagTor Z e U), Formalism.L2.PjFree.GoodEmb c σ → Formalism.L2.PjFree.IsUnf U → FnAlgClosed Xo c → ∀ k (y : (U.X k).dom), CarriedC (Φ.C k) (U.un k y) := by
  first | exact @GlobalTheory.ShFam.Horiz.carriedC_flagTor | exact GlobalTheory.ShFam.Horiz.carriedC_flagTor | (intros; apply GlobalTheory.ShFam.Horiz.carriedC_flagTor <;> assumption)
end _root_.GlobalTheory.T
