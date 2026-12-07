-- Prove2me | solution 1 for GlobalTheory.TrueGeo.GenAt.unitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:46:58.604177+00:00
-- url     : https://prove2.me/submissions/a60dd7ba-a5e4-4821-8a39-1a723e04dd09

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Theorems.hex_e5.hex_ca.Thm_GlobalTheory_Cartier_unitAt_iff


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TopForm Formalism.BasicNotions
open scoped ComplexOrder
open GlobalTheory GlobalTheory.TrueGeo
open Res
variable {F : Type} [Field F] [NumberField F] (Y : Var F)
variable (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ} (w : Fin n → Y.Fn)
  (c : Fin Y.dim → Fin n → 𝓞 E)
variable {Y E w c} {x : Y.X} {y : GeomPt Y E} {k k' : Fin n} {g g' e : Y.Fnˣ} {Δ : Y.Dv} {f f' : Y.Fn}
omit [NumberField F]
namespace GlobalTheory.TrueGeo
namespace GenAt
theorem _root_.solution (h : GenAt Y w x k) (h' : GenAt Y w x k') : UnitAt x (w k / w k') :=
  (unitAt_iff (div_ne_zero h.1 h'.1)).2 ⟨h'.2 k, by rw [inv_div]; exact h.2 k'⟩
end GenAt
end GlobalTheory.TrueGeo
