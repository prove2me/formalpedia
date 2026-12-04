-- Prove2me | solution 1 for GlobalTheory.ZH.SecComb.ring_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:33:12.575629+00:00
-- url     : https://prove2.me/submissions/49b5b0c3-11cc-4d47-b4f1-1b41358cc9bb

import Mathlib
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitValue
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinCombValueAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.SecComb
open GlobalTheory.ZH.SecValue
namespace GlobalTheory.ZH.SecComb
theorem _root_.solution {B B' C I : Type} [CommRing B] [CommRing B'] [CommRing C] [Fintype I] (f' : B' →+* C) (f : B →+* C)
    (u : C) {c s : I → B} {c' s' : I → B'} {t : B} {t' : B'} (ht : t = ∑ l, c l * s l) (ht' : t' = ∑ l, c' l * s' l)
    (hc : ∀ l, f' (c' l) = f (c l)) (h : ∀ l, f' (s' l) = u * f (s l)) : f' t' = u * f t := by
  rw [ht, ht', map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, h, hc, mul_left_comm]
end GlobalTheory.ZH.SecComb
