-- Prove2me | solution 1 for Formalism.L2.Col.pathCount_conj_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:38:27.961214+00:00
-- url     : https://prove2.me/submissions/5dbcb628-1dfd-4634-8b12-0c16b166ef4d

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_89.hex_dd.Thm_Formalism_L2_Col_conj_split_hypotheses
import Theorems.hex_7c.hex_78.Thm_Formalism_L2_Col_heckeSet_conj_eq_topNeighbour
import Theorems.hex_45.hex_b8.Thm_Formalism_L2_Col_mem_heckeSet_iff_topNeighbour
import Theorems.hex_3a.hex_e5.Thm_Formalism_L2_Col_topNeighbour_conj_involutive
import Theorems.hex_67.hex_d3.Thm_Formalism_L2_Col_topNeighbour_involutive_conj
import Theorems.hex_6d.hex_8e.Thm_Formalism_L2_Col_heckeNeighbour_empty_of_gt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6e.hex_dd.Thm_Formalism_L2_Col_DecoSet_mem_heckeNb
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) (hST : ∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P)
  (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P)
include hne hST hSG
namespace Formalism.L2.Col
theorem _root_.solution
    (hsame : ∀ (i j : ℕ) (d f : DecoSet E n ST SG),
      decorationPathCount P.asIdeal P.asIdeal i j d f = decorationPathCount P.asIdeal P.asIdeal j i d f)
    (i j : ℕ) (d f : DecoSet E n ST SG) :
    decorationPathCount P.asIdeal (conjPrime₂ P).asIdeal i j d f = decorationPathCount (conjPrime₂ P).asIdeal P.asIdeal j i d f := by
  obtain ⟨h1, h2, h3⟩ := conj_split_hypotheses P hne hST hSG
  have hPb : ∀ (Q : HeightOneSpectrum (𝓞 E)) (k : ℕ) (a b : DecoSet E n ST SG),
      b ∈ a.heckeNb Q.asIdeal k ↔ b ∈ a.heckeSet Q.asIdeal k := fun Q k a b =>
    DecoSet.mem_heckeNb Q.ne_bot (by rw [conjIdeal_asIdeal]; exact (conjPrime₂ Q).ne_bot) k a b
  by_cases hi : i ≤ n
  swap
  · simp [decorationPathCount, heckeNeighbour_empty_of_gt P hne hST hSG (not_le.mp hi)]
  by_cases hj : j ≤ n
  swap
  · simp [decorationPathCount, heckeNeighbour_empty_of_gt (conjPrime₂ P) h1 h2 h3 (not_le.mp hj)]
  have hL : decorationPathCount P.asIdeal (conjPrime₂ P).asIdeal i j d f =
      decorationPathCount P.asIdeal P.asIdeal i (n - j) (decoratedNeighbourAtPrime (conjPrime₂ P) d) f := by
    unfold decorationPathCount
    apply Finset.card_nbij' (fun e => decoratedNeighbourAtPrime (conjPrime₂ P) e) (fun e => decoratedNeighbourAtPrime P e)
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, hPb] at he ⊢
      refine ⟨(mem_heckeSet_iff_topNeighbour P hne hST hSG hi d e).mp he.1, ?_⟩
      rw [← heckeSet_conj_eq_topNeighbour P hne hST hSG hj e]
      exact he.2
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, hPb] at he ⊢
      refine ⟨(mem_heckeSet_iff_topNeighbour P hne hST hSG hi d (decoratedNeighbourAtPrime P e)).mpr ?_, ?_⟩
      · rw [topNeighbour_conj_involutive P hne hST hSG]
        exact he.1
      · rw [heckeSet_conj_eq_topNeighbour P hne hST hSG hj (decoratedNeighbourAtPrime P e), topNeighbour_conj_involutive P hne hST hSG]
        exact he.2
    · intro e _
      exact topNeighbour_involutive_conj P hne hST hSG e
    · intro e _
      exact topNeighbour_conj_involutive P hne hST hSG e
  have hR : decorationPathCount (conjPrime₂ P).asIdeal P.asIdeal j i d f =
      decorationPathCount P.asIdeal P.asIdeal (n - j) i (decoratedNeighbourAtPrime (conjPrime₂ P) d) f := by
    unfold decorationPathCount
    congr 1
    ext e
    simp only [Finset.mem_filter, hPb]
    rw [heckeSet_conj_eq_topNeighbour P hne hST hSG hj d]
  rw [hL, hR]
  exact hsame i (n - j) (decoratedNeighbourAtPrime (conjPrime₂ P) d) f
end Formalism.L2.Col
