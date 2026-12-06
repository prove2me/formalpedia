-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RuleVal.ofAt_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:40:38.420285+00:00
-- url     : https://prove2.me/submissions/a66ccdff-f0c5-40a3-b00b-0aec700db736

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_b5.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsEigFrameOfFrPt
import Definitions.hex_1b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormLeOneIffLogValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
theorem _root_.solution (V : Type) [CommRing V] {G : Over (Sp V)} (f : epsOver V V ⟶ G) :
    (ofAt V ≫ f).left = f.left := Category.id_comp _
end GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
