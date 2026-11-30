-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.stSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:39:28.692106+00:00
-- url     : https://prove2.me/submissions/d685a9cd-ea3d-4ce5-b5fb-f7c3adbc9219

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Definitions.hex_3c.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmooth
import Theorems.hex_10.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_dLR_cf
import Theorems.hex_31.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_cf_decay
import Theorems.hex_11.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_cf_CkOn
import Theorems.hex_62.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_ckOn_mono
import Theorems.hex_ed.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_Dw_bound
import Theorems.hex_ba.hex_5f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_Dw_contDiff
import Theorems.hex_d8.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_Dw_tsupport
import Theorems.hex_e4.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_ae_mem_gv
import Theorems.hex_37.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_ext_test


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 SmoothA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (h : UnitaryGroupStructuralFacts) : StSmooth := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGL, -⟩, -⟩ := h
  intro k r Wp _ _ _ D X _ _ haM φ φ' hφ hφ' m
  have ha : 0 ≤ X.a := le_trans (by unfold aM nR; positivity) haM
  obtain ⟨Φ, hΦs, hΦc, hΦe⟩ := ext_test hφ
  obtain ⟨Φ', hΦs', hΦc', hΦe'⟩ := ext_test hφ'
  have hT : TG Φ := ⟨hΦs, hΦc⟩
  have hT' : TG Φ' := ⟨hΦs', hΦc'⟩
  have hvec : sigInt D X φ X.w = V D X Φ := by
    unfold V sigInt
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_gv D.haarG.conc] with x hx
    rw [hΦe _ hx]
  have hvec' : sigInt D X φ' X.w = V D X Φ' := by
    unfold V sigInt
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_gv D.haarG.conc] with x hx
    rw [hΦe' _ hx]
  rw [hvec, hvec']
  show InCC (X.a - AG k r - 1) m (cf D X Φ Φ')
  obtain ⟨κ, hκ, hdec⟩ := cf_decay (D := D) (X := X) hGL ha (T := tsupport Φ) (T' := tsupport Φ') hΦc hΦc'
  choose MΦ hMΦ0 hMΦ using fun j => Dw_bound hΦs hΦc j
  choose MΦ' hMΦ0' hMΦ' using fun j => Dw_bound hΦs' hΦc' j
  set S := ∑ j ∈ Finset.range (m + 1), MΦ j with hS
  set S' := ∑ j ∈ Finset.range (m + 1), MΦ' j with hS'
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hMΦ0 j
  have hS0' : 0 ≤ S' := Finset.sum_nonneg fun j _ => hMΦ0' j
  refine ⟨κ * S * S', ckOn_mono (cf_CkOn hT') m, ?_⟩
  intro u v hu hv hlen g hg
  have hvL : ∀ Y ∈ v, inLie k r Y := fun Y hY => (hv Y hY).1
  have huL : ∀ Y ∈ u, inLie k r Y := fun Y hY => (hu Y hY).1
  rw [dLR_cf hT hT' v hvL u huL g hg]
  have hbv : ∀ x, ‖Dw v Φ x‖ ≤ S := fun x => by
    have h1 := hMΦ v.length v.get (fun i a b => (hv _ (List.mem_iff_get.2 ⟨i, rfl⟩)).2 a b) x
    rw [List.ofFn_get] at h1
    exact h1.trans (Finset.single_le_sum (fun j _ => hMΦ0 j) (Finset.mem_range.2 (by omega)))
  have hbu : ∀ x, ‖Dw u Φ' x‖ ≤ S' := fun x => by
    have h1 := hMΦ' u.length u.get (fun i a b => (hu _ (List.mem_iff_get.2 ⟨i, rfl⟩)).2 a b) x
    rw [List.ofFn_get] at h1
    exact h1.trans (Finset.single_le_sum (fun j _ => hMΦ0' j) (Finset.mem_range.2 (by omega)))
  have hd := hdec (Dw v Φ) (Dw u Φ') (Dw_contDiff hΦs v).continuous (Dw_contDiff hΦs' u).continuous
    (Dw_tsupport Φ v) (Dw_tsupport Φ' u) S S' hbv hbu g hg
  have hg1 : 1 ≤ gN g := hGL k r g hg
  have hgp : 0 < gN g := by linarith
  have hC : 0 ≤ κ * S * S' := by positivity
  have hAG : 0 ≤ AG k r := by unfold AG; positivity
  calc gN g ^ (X.a - AG k r - 1) * ‖cf D X (Dw v Φ) (Dw u Φ') g‖
      ≤ gN g ^ (X.a - AG k r - 1) * (κ * S * S' * gN g ^ (-X.a)) :=
        mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hgp.le _)
    _ = κ * S * S' * gN g ^ (X.a - AG k r - 1 + -X.a) := by rw [Real.rpow_add hgp]; ring
    _ ≤ κ * S * S' * 1 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hg1 (by linarith)) hC
    _ = κ * S * S' := mul_one _
end ReciprocityTheory.ChartRestriction.DS.Mult1
