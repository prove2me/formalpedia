-- Prove2me | solution 1 for Formalism.MainNotions.J.orderBound_of_fifth_sixth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:37:27.730274+00:00
-- url     : https://prove2.me/submissions/69570948-0822-40bc-905b-01fcd1d39766

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Theorems.hex_d2.hex_a0.Thm_Formalism_MainNotions_J_sum_tops
import Theorems.hex_a8.hex_11.Thm_Formalism_MainNotions_J_lamCol_top
import Theorems.hex_a8.hex_86.Thm_Formalism_MainNotions_J_scale_pos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Cn C5 C6 cL : ℝ)
    (h5 : flipTwoThree.Conclusion5 D Cn C5 L.sc.x) (h6 : flipTwoThree.Conclusion6 D Cn C6 L.sc.x)
    (hcL : 1 ≤ cL) (hrd : 1 ≤ D.host.rdE)
    (hN : NumsL D L Cn cL) (hW : WtsL D L Cn) (CV : ∀ u, flipTwoThree.ColVal D u) :
    LocalQuadraticParts.FrobeniusExpansionCongruence L (max (max C5 C6) 0 * cL) := by
  intro u
  have hM5 : C5 ≤ max (max C5 C6) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM6 : C6 ≤ max (max C5 C6) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM0 : 0 ≤ max (max C5 C6) 0 := le_max_right _ _
  have hcL0 : 0 ≤ cL := by linarith
  have hMc := mul_le_mul_of_nonneg_left hcL hM0
  have hC5 : C5 ≤ max (max C5 C6) 0 * cL := by linarith
  have hC6 : C6 ≤ max (max C5 C6) 0 * cL := by linarith
  have h5' := h5 u _ _ _ _ _ (hN u) (hW u) (CV u)
  have h6' := h6 u _ _ _ _ _ (hN u) (hW u) (CV u)
  have hNu := hN u
  unfold flipTwoThree.Nums at hNu
  obtain ⟨-, -, -, -, -, -, hSc, heta, hmt, -, -, -, -, -, hv1, -⟩ := hNu
  have eT : flipTwoThree.Tu D u = (D.mem u).A.T := rfl
  rw [eT] at h5' h6'
  have hS : ∑ t ∈ flipTwoThree.tops D, flipTwoThree.aT D u t / (D.R.k : ℝ) * Real.log ((D.mem u).A.T : ℝ) =
      ∑ t : D.host.TT, ((L.aT t : ℝ) / D.R.k) * Real.log ((D.mem u).A.T : ℝ) :=
    sum_tops D _ _ (fun τ t h => by rw [lamCol_top D L u τ t h])
  rw [hS] at h5'
  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hk1 : (1 : ℝ) ≤ D.R.k := by exact_mod_cast hk
  have hlk : 0 ≤ Real.log (D.R.k : ℝ) := Real.log_nonneg hk1
  have hlT : 0 ≤ Real.log ((D.mem u).A.T : ℝ) := Real.log_natCast_nonneg _
  have hlkv : 0 ≤ Real.log ((D.R.k : ℝ) * D.host.v) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk1 hv1)
  have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (D.host.TT.card : ℝ) := Nat.cast_nonneg _
  have hsc := scale_pos L.sc
  have hx0 : 0 < L.sc.x := hsc.1
  have hxb : 0 ≤ L.sc.x * L.sc.b := (mul_pos hsc.1 hsc.2.2.1).le
  have hmt0 : (0 : ℝ) ≤ (D.R.m : ℝ) * D.R.t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hb'x : 0 < L.sc.b' / L.sc.x := by linarith
  have hb' : 0 ≤ L.sc.b' := by
    by_contra hneg
    push_neg at hneg
    have := div_neg_of_neg_of_pos hneg hx0
    linarith
  have hbS : 0 ≤ L.sc.b' + L.Sc := by linarith
  have hk0 : (0 : ℝ) ≤ D.R.k := by linarith
  have hfk2L : 0 ≤ (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * L.sc.L :=
    mul_nonneg (mul_nonneg hf (sq_nonneg _)) hsc.2.1.le
  rw [show LocalQuadraticParts.nTT D = (D.host.TT.card : ℝ) from rfl, show L.sc.a = L.sc.x * L.sc.b from rfl]
  constructor
  · have p1 := mul_nonneg (sub_nonneg.mpr hC5) (mul_nonneg (mul_nonneg hn hxb) hlk)
    have p2 := mul_nonneg (sub_nonneg.mpr hC5) (mul_nonneg (mul_nonneg (mul_nonneg hf hk0) hbS) hlk)
    have p3 := mul_nonneg (sub_nonneg.mpr hC5) (mul_nonneg (mul_nonneg hf (by linarith : (0 : ℝ) ≤ L.Sc)) hlT)
    have p4 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hM5) hcL0) hfk2L
    linarith
  · have q1 := mul_nonneg (sub_nonneg.mpr hC6) (mul_nonneg (mul_nonneg hn hxb) hlkv)
    have q2 := mul_nonneg (sub_nonneg.mpr hC6)
      (mul_nonneg (mul_nonneg hf hbS) (add_nonneg (mul_nonneg hk0 hlkv) hlT))
    have q3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hM6) hcL0) hfk2L
    linarith
end Formalism.MainNotions.J
