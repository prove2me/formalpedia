-- Prove2me | solution 1 for GlobalTheory.PlaceRing.natCast_mem_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:24:10.980526+00:00
-- url     : https://prove2.me/submissions/b1028e63-20e3-4d90-80d8-0292381a91ef

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaximalIdealIffNormLt
import Theorems.hex_72.hex_41.Thm_GlobalTheory_PlaceRing_mem_maximalIdeal_iff_norm_lt
import Theorems.hex_86.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_inv_p_lt_one
import Theorems.hex_8a.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_norm_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceRing
open IsDedekindDomain NumberField ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen GlobalTheory.EigenLieCompare
namespace GlobalTheory.PlaceRing
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    ((p : ℕ) : 𝓞_ℂ_[p]) ∈ IsLocalRing.maximalIdeal 𝓞_ℂ_[p] := by
  rw [mem_maximalIdeal_iff_norm_lt]
  have h : (((p : ℕ) : 𝓞_ℂ_[p]) : ℂ_[p]) = ((p : ℕ) : ℂ_[p]) := by push_cast; rfl
  rw [h, GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen.norm_p]
  exact GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen.inv_p_lt_one p
end GlobalTheory.PlaceRing
