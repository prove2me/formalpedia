-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.Linv_Lmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:02:17.624136+00:00
-- url     : https://prove2.me/submissions/56a6fb71-c714-4090-a196-59eee3529148

import Definitions.hex_1c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusMatchPf
import Definitions.hex_0d.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusLinv
import Theorems.hex_df.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wt_ne_zero
import Theorems.hex_b0.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Lmap_apply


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
theorem _root_.solution (hx : (U.X k).IsOrtho x.1) (z : Fin W.g → ℂ) : Linv hU hσ W A (Lmap hU hσ W A z) = z := by
  funext j
  show Lmap hU hσ W A z ((letT hU hσ W A).symm j) / wt hU A ((letT hU hσ W A).symm j) = z j
  rw [Lmap_apply, Equiv.apply_symm_apply, mul_div_cancel_left₀ _ (wt_ne_zero hU A hx _)]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
