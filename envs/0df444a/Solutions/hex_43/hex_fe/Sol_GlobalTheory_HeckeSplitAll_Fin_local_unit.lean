-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.Fin.local_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:16:48.704859+00:00
-- url     : https://prove2.me/submissions/8447466b-fdfb-439b-a52c-187b260b1f5e

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Fin
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.HeckeSplitAll.Fin
theorem _root_.solution {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {s y n m : K}
    (hs : v s ≤ 1) (hm : v m ≤ v s) (hm1 : v m ≤ 1) (hn : v n ≤ 1) (hlt : ¬ v (n * m) < 1) (hy : v y = 1) :
    v (s * y⁻¹) = 1 ∧ v (s * y⁻¹ - 1) ≤ v n := by
  rw [not_lt, v.map_mul] at hlt
  have h1 : 1 ≤ v m := hlt.trans (mul_le_of_le_one_left' hn)
  have h2 : 1 ≤ v n := hlt.trans (mul_le_of_le_one_right' hm1)
  have h3 : v (s * y⁻¹) = 1 := by rw [v.map_mul, map_inv₀, hy, inv_one, mul_one]; exact le_antisymm hs (h1.trans hm)
  exact ⟨h3, (v.map_sub_le h3.le v.map_one.le).trans h2⟩
end GlobalTheory.HeckeSplitAll.Fin
