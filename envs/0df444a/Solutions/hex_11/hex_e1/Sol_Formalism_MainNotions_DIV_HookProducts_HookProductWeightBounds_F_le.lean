-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.F_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:45.522339+00:00
-- url     : https://prove2.me/submissions/b7744d0c-c8a0-47ed-888f-205742d468f4

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Theorems.hex_5f.hex_cf.Thm_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_gC_nonneg
import Theorems.hex_52.hex_bd.Thm_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_wj_bounds
import Theorems.hex_e8.hex_8b.Thm_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_FInert_le
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_fe.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_le
import Theorems.hex_59.hex_e8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_one
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
theorem _root_.solution (hFD : L.FDef) (hS : SizesAt L) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (w : D.what₂.places.Pl) :
    L.F j w ≤ gC L (16 * Formalism.MainNotions.DIV.Proofs.szPol L ^ 7 * L.sc.b) (D.what₂.places.resChar w) := by
  classical
  obtain ⟨hN, -, hK, -, -, -, -, -, hLa, -, hBot, -, -, hEta, -⟩ := hS
  set Pz := Formalism.MainNotions.DIV.Proofs.szPol L with hPz
  have hP1 : 1 ≤ Pz := one_le_szPol L
  have hb1 := one_le_b L
  have hC : 0 ≤ 16 * Pz ^ 7 * L.sc.b := by positivity
  have hW := wj_bounds hN hK hLa hBot hEta j
  have hW0 : 0 ≤ 4 * Pz ^ 5 * L.sc.b := by positivity
  have hk : 1 ≤ (D.R.k : ℝ) := k_one hK
  have hkP : (D.R.k : ℝ) ≤ Pz := k_le L
  have hp := D.what₂.places.resChar_prime w
  have hp0 : (0 : ℝ) < D.what₂.places.resChar w := by exact_mod_cast hp.pos
  have hg0 := gC_nonneg L hC (D.what₂.places.resChar w)
  rw [hFD j hj w]
  unfold Fval FvalP
  split_ifs with h1 h2 h3
  ·
    unfold FTypeG
    have hd : (0 : ℝ) ≤ (fockDeg D j : ℝ) := by
      have : (0 : ℤ) ≤ fockDeg D j := by
        unfold fockDeg
        exact Finset.sum_nonneg fun τ _ => add_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)
          (Finset.sum_nonneg fun a _ => abs_nonneg _)
      exact_mod_cast this
    have : -((fockDeg D j : ℝ)) / 2 ≤ 0 := by linarith
    linarith
  ·
    unfold FRamD
    have hs : 0 ≤ ∑ t : HH D, min (wPl D j (false, t)) (wPl D j (true, t)) :=
      Finset.sum_nonneg fun t _ => le_min (hW _).1 (hW _).1
    have : -(((D.R.k : ℝ) - 1) / 2) * ∑ t : HH D, min (wPl D j (false, t)) (wPl D j (true, t)) ≤ 0 := by
      have hk2 : 0 ≤ ((D.R.k : ℝ) - 1) / 2 := by linarith
      nlinarith
    linarith
  ·
    have hI := FInert_le j (4 * Pz ^ 5 * L.sc.b) hW0 hW hk (f_le L) _ hp
    unfold gC
    rw [if_pos h3.2]
    refine le_trans hI ?_
    rw [div_le_div_iff_of_pos_right hp0]
    have hk0 : 0 ≤ (D.R.k : ℝ) - 1 := by linarith
    have e1 : ((D.R.k : ℝ) - 1) ≤ Pz := by linarith
    have e2 : 4 * Pz * ((D.R.k : ℝ) - 1) ≤ 4 * Pz * Pz := by nlinarith
    have e3 : 4 * Pz * ((D.R.k : ℝ) - 1) * (4 * Pz ^ 5 * L.sc.b) ≤ 4 * Pz * Pz * (4 * Pz ^ 5 * L.sc.b) :=
      mul_le_mul_of_nonneg_right e2 hW0
    have e4 : 4 * Pz * Pz * (4 * Pz ^ 5 * L.sc.b) = 16 * Pz ^ 7 * L.sc.b := by ring
    linarith
  · exact hg0
end Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
