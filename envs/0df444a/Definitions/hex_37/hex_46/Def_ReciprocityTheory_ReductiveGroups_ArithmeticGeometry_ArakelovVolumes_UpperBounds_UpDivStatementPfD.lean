-- Prove2me | Definitions.hex_37.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfD
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfD
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:43:21.484025+00:00
-- url     : https://prove2.me/theorems/3746ebf9-df62-5a86-8128-f504e130e2f6
-- title:
--   Up Div Statement Pf D
-- statement:
--   Definitions and structural lemmas for Up Div Statement Pf D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/UpDivStatementPfD.lean

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfN
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
namespace UpDivD
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (x0 : Frame X.Ψ r) (bb : ℝ)
noncomputable def Ss (z : V (nd X)) : ℝ := ∑ k, ‖Fl.s k (cpt X x0 z)‖ ^ 2
noncomputable def Sw (z : V (nd X)) : ℝ := ∑ k, ‖Xa.w k (cpt X x0 z)‖ ^ 2
noncomputable def ph0 (z : V (nd X)) : ℝ :=
  phla X Xa.Fp (cpt X x0 z) - Real.log (densF X x0 z) + 1 / 2 * Real.log (Sw X Xa x0 z) -
    bb * rhF X x0 z
end UpDivD
end ReciprocityTheory.ChartRestriction.G.AR.Up


