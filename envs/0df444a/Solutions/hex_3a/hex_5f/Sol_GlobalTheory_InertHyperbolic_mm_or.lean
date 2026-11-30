-- Prove2me | solution 1 for GlobalTheory.InertHyperbolic.mm_or
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:57:17.967088+00:00
-- url     : https://prove2.me/submissions/4c9c1efa-36d5-4aad-815d-7e7d8a327abf

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMatrixStandardToHyperbolicInertPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.InertHyperbolic
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.InertHyperbolic
theorem _root_.solution {x y : C} (h : V.MM (x * y)) : V.MM x ∨ V.MM y := by
  unfold VF.MM at *
  by_contra hn
  push Not at hn
  rw [V.v.map_mul] at h
  exact absurd h (not_lt.2 (add_nonpos hn.1 hn.2))
end GlobalTheory.InertHyperbolic
