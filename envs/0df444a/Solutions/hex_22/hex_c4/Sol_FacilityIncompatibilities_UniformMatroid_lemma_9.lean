-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:13:26.134033+00:00
-- url     : https://prove2.me/submissions/4d88958b-23af-471e-b308-b27f41140526

import Mathlib
import Definitions.hex_f9.hex_37.Def_FacilityIncompatibilities_UniformMatroid_Compression

open scoped ENNReal
open FacilityIncompatibilities.UniformMatroid

theorem solution {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F] (I : Instance C F)
    (hI : I.Valid) (S O : Finset F) (σO π : C → F)
    (hσO : I.IsOptAssignment O σO) (hπ : I.IsWMin S σO π) :
    I.A (assignImage π) ≤ I.A S + 2 * I.A O := by
  classical
  have hO : ENNReal.ofReal (I.connCost σO) ≤ I.A O :=
    le_iInf₂ (fun σ' h' => ENNReal.ofReal_le_ofReal (hσO.2 σ' h'))
  have hπP : I.IsFeasibleAssignment (assignImage π) π := by
    refine ⟨fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, fun i hi => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    exact hπ.1.2 _ (hπ.1.1 j)
  have hAP : I.A (assignImage π) ≤ ENNReal.ofReal (I.connCost π) :=
    iInf₂_le π hπP
  have key : ∀ σS, I.IsFeasibleAssignment S σS →
      I.connCost π ≤ I.connCost σS + (I.connCost σO + I.connCost σO) := by
    intro σS hS
    have hW := hπ.2 σS hS
    have h1 : I.connCost π ≤ I.connCost σO + I.W σO π := by
      unfold Instance.connCost Instance.W
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      exact hI.d_triangle _ (Sum.inr (σO j)) _
    have h2 : I.W σO σS ≤ I.connCost σO + I.connCost σS := by
      unfold Instance.connCost Instance.W
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := hI.d_triangle (Sum.inr (σO j)) (Sum.inl j) (Sum.inr (σS j))
      unfold Instance.fdist Instance.dist
      rw [hI.d_comm (Sum.inr (σO j)) (Sum.inl j)] at this
      exact this
    linarith
  calc I.A (assignImage π) ≤ ENNReal.ofReal (I.connCost π) := hAP
    _ ≤ I.A S + 2 * I.A O := by
      unfold Instance.A
      rw [ENNReal.iInf_add]
      refine le_iInf fun σS => ?_
      rw [ENNReal.iInf_add]
      refine le_iInf fun hS => ?_
      calc ENNReal.ofReal (I.connCost π)
          ≤ ENNReal.ofReal (I.connCost σS + (I.connCost σO + I.connCost σO)) :=
            ENNReal.ofReal_le_ofReal (key σS hS)
        _ ≤ ENNReal.ofReal (I.connCost σS) +
              (ENNReal.ofReal (I.connCost σO) + ENNReal.ofReal (I.connCost σO)) :=
            ENNReal.ofReal_add_le.trans (add_le_add le_rfl ENNReal.ofReal_add_le)
        _ ≤ ENNReal.ofReal (I.connCost σS) + 2 * I.A O := by
            rw [two_mul]
            exact add_le_add le_rfl (add_le_add hO hO)
