-- Prove2me | solution 1 for GlobalTheory.GoodPtsModel.good_iff_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:02:54.806753+00:00
-- url     : https://prove2.me/submissions/3db254c0-9a79-4faf-85b6-d9875b888681

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.GoodPtsModel
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {la : HeightOneSpectrum (𝓞 c.F)}
namespace GlobalTheory.GoodPtsModel
theorem _root_.solution {T : CDVR} {io : c.F →+* T.Fr} (y : IntFr Xo c T io) :
    Good y ↔ ∃ (G : SAB H (Sp T.V)) (t' : SAB H (Sp T.Fr))
      (_ : SABMap t' Xo.univ.t (letI := io.toAlgebra; y.1.x))
      (_ : SABMap t' G (spMap (algebraMap T.V T.Fr))), IsAbelianScheme G.G := by
  unfold Good
  constructor
  · rintro ⟨G, t', m₁, m₂, hp⟩
    obtain ⟨hc, hs, -, -, hg, -⟩ := G.semi
    exact ⟨G, t', m₁, m₂, ⟨hc, hs, hp, hg⟩⟩
  · rintro ⟨G, t', m₁, m₂, ha⟩
    exact ⟨G, t', m₁, m₂, ha.proper⟩
end GlobalTheory.GoodPtsModel
