-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.c_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:25:48.034133+00:00
-- url     : https://prove2.me/submissions/71435e48-26f6-4094-b554-7b22dbb36241

import Definitions.hex_1c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusMatchPf
import Definitions.hex_0d.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusLinv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) (hσ : GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (τ : (U.X k).Ψ) : 0 < (U.X k).c τ := by
  unfold Data.c
  have : τ.1 (U.X k).ξ0 ≠ 0 := (map_ne_zero τ.1).mpr (U.X k).ξ0_ne
  have := norm_pos_iff.mpr this
  linarith
end ReciprocityTheory.ChartRestriction.G.PullbackSections
