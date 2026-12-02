-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfLinear.mm_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T22:45:40.678012+00:00
-- url     : https://prove2.me/submissions/c4fb81f9-423b-497d-8312-a07611545016

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
theorem _root_.solution {A B : C} (hA : V.Ge 0 A) (hB : V.Ge 0 B) (h : V.MM (A - B)) : V.MM (A ^ V.l - B ^ V.l)  := by
  have hl : (∑ i ∈ Finset.range V.l, A ^ i * B ^ (V.l - 1 - i)) * (A - B) = A ^ V.l - B ^ V.l :=
    geom_sum₂_mul A B V.l
  rw [← hl]
  unfold VF.MM
  rw [AddValuation.map_mul]
  have hA' : (0 : WithTop ℝ) ≤ V.v A := by simpa [VF.Ge] using hA
  have hB' : (0 : WithTop ℝ) ≤ V.v B := by simpa [VF.Ge] using hB
  have h1 : (0 : WithTop ℝ) ≤ V.v (∑ i ∈ Finset.range V.l, A ^ i * B ^ (V.l - 1 - i)) := by
    refine AddValuation.map_le_sum _ (fun i _ => ?_)
    rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow]
    exact add_nonneg (nsmul_nonneg hA' _) (nsmul_nonneg hB' _)
  have h2 : (0 : WithTop ℝ) < V.v (A - B) := h
  exact lt_of_lt_of_le h2 (le_add_of_nonneg_left h1)

