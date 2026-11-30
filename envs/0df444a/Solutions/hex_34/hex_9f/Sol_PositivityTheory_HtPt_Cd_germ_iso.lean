-- Prove2me | solution 1 for PositivityTheory.HtPt.Cd.germ_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:02:39.46731+00:00
-- url     : https://prove2.me/submissions/9385e9a0-97f5-45a1-9e95-5f5baeea72dc

import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_1b.hex_b9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ActGeneratorZero
import Theorems.hex_29.hex_7c.Thm_PositivityTheory_HtPt_Cd_exists_coord
import Theorems.hex_2b.hex_ca.Thm_PositivityTheory_HtPt_Cd_coord_tan
import Theorems.hex_24.hex_a5.Thm_PositivityTheory_HtPt_Cd_iso_of_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.HtPt.Cd
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X0 : Scheme.{0}) (t : SAB H X0), PowFns t → ∀ (S : Type) [CommRing S] [IsLocalRing S] (x : Sp S ⟶ X0) (d : ℕ) (g g₂ : GermAt t x d), ∃ (φ ψ : Germ.Pt S 1 d) (lam : Germ.PS S 2 d), IsIso g.B g₂.B φ ψ lam ∧ ∀ l, IsCombAtG t x g.tg (fun j => lin φ 1 j l) (g₂.tg l) := by
  intro E _ _ _ H _ hs X0 t hp S _ _ x d g g₂
  obtain ⟨φ, hφ⟩ := exists_coord g g₂
  obtain ⟨ψ, hψ⟩ := exists_coord g₂ g
  obtain ⟨lam, h⟩ := iso_of_coord hφ hs hp hψ
  exact ⟨φ.1, ψ.1, lam, h, coord_tan hφ⟩
end PositivityTheory.HtPt.Cd
