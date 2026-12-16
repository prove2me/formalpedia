-- Prove2me | solution 1 for GlobalTheory.DetLine.WedgePer.relab_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:48:29.350505+00:00
-- url     : https://prove2.me/submissions/4e9b8576-ab00-4018-8532-add9835c00bc

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomologyWedgeCoordinateNonzero
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d2.hex_b2.Thm_GlobalTheory_DerivEig_eq_of_relab_eq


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open scoped Matrix
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.WedgePer
open GlobalTheory.DetLine.WedgeCoord GlobalTheory.ShFam.HodgeSeq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
  {c : Coeff l} {e : c.F →+* ℂ} {τ : E →+* ℂ} {Di : Datum H} {x : Hor.Idx D τ → Di.La}
  {hm : Matrix (Hor.Idx D τ) (Hor.Idx D τ) E} {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} {P : Di.La →+ (Fin g → ℂ)}
  {W : Pad.Letter D → Fin g → ℂ} {Q : Di.La →+ (Pad.Letter D → ℂ)}
namespace GlobalTheory.DetLine.WedgePer
theorem _root_.solution (c : Coeff l) (e : c.F →+* ℂ) : Function.Injective (Formalism.L2.PjFree.relab (E := E) c e) :=
  fun _ _ h => GlobalTheory.DerivEig.eq_of_relab_eq c e fun a => by rw [h]
end GlobalTheory.DetLine.WedgePer
