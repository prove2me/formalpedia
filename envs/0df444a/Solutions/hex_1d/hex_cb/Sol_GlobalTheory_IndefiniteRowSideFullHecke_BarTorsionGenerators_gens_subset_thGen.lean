-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.gens_subset_thGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:51:06.877149+00:00
-- url     : https://prove2.me/submissions/2e46d54f-d2d7-462d-8f60-0d9f651a63b5

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BarTorsionGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H}
namespace GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
theorem _root_.solution (Xo : Moduli Dw l) (c : Coeff l) (nab : NabV Xo c) (α : 𝓞 E)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : gens Xo c nab α a n ⊆ thGen Xo c nab a n := by
  rintro f ⟨x, P, -, hP, hf⟩
  exact ⟨x, P, hP, hf⟩
end GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
