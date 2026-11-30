-- Prove2me | solution 1 for GlobalTheory.FrameCompare.realises_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:56:09.691117+00:00
-- url     : https://prove2.me/submissions/24a2676c-f005-44ae-beeb-6a10fc7f2cb6

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_58.hex_42.Thm_GlobalTheory_FrameCompare_hasUnits_iff_of_biext
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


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
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ}

variable {t x0} {j : JetPts t.G x0 d} (e : FrameFam t.G x0 t.PP.L j)
namespace GlobalTheory.FrameCompare
theorem _root_.solution [StarRing (𝓞 E)] (B : Germ.FB S d (𝓞 E)) : Realises t x0 j e B ↔
    ((∀ a : 𝓞 E, star a = H.bar a) ∧ IsFormalParam t.G x0 j ∧ LawIs t.G x0 j B.G.F ∧
      ∀ a, EndIs t.G x0 j (t.act.act a) (B.A.act a)) ∧
    IsFrameG t x0 d (ptsOf t x0 j) B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad (frEquiv t x0 j e) ∧
    FrTrunc t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) :=
  ⟨fun ⟨s, p, l, a, h⟩ => ⟨⟨s, p, l, a⟩, (hasUnits_iff_of_biext e p.2.1 B).1 h⟩,
    fun ⟨⟨s, p, l, a⟩, h⟩ => ⟨s, p, l, a, (hasUnits_iff_of_biext e p.2.1 B).2 h⟩⟩
end GlobalTheory.FrameCompare
