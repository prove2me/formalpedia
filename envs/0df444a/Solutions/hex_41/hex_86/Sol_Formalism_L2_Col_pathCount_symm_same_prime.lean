-- Prove2me | solution 1 for Formalism.L2.Col.pathCount_symm_same_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:48:52.225678+00:00
-- url     : https://prove2.me/submissions/b202adc5-7c82-4ab5-b2e3-bef5de9a9f6a

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
import Theorems.hex_c6.hex_53.Thm_Formalism_L2_Col_one_lt_card_residue
import Theorems.hex_c0.hex_4d.Thm_Formalism_L2_Col_card_submodulePairs_symm
import Theorems.hex_84.hex_eb.Thm_Formalism_L2_Col_pathCount_eq_card_middle
import Theorems.hex_89.hex_97.Thm_Formalism_L2_Col_card_paths_eq_submodulePairs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
namespace Formalism.L2.Col
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P)
    (hST : ∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P) (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P) (i j : ℕ)
    (d f : DecoSet E n ST SG) :
    decorationPathCount P.asIdeal P.asIdeal i j d f = decorationPathCount P.asIdeal P.asIdeal j i d f := by
  rw [pathCount_eq_card_middle P P i j d f, pathCount_eq_card_middle P P j i d f]
  by_cases hc : f.1.f = d.1.f ∧ f.1.be = d.1.be ∧
      (∀ p ∈ P.asIdeal, ∀ p' ∈ P.asIdeal, ∀ x ∈ f.1.N, p • p' • x ∈ d.1.N)
  · obtain ⟨hf, hb, hPM⟩ := hc
    rw [card_paths_eq_submodulePairs P hne hST hSG d f hf hb hPM i j,
      card_paths_eq_submodulePairs P hne hST hSG d f hf hb hPM j i]
    by_cases hfin : Finite (d.1.N ⧸ (f.1.N ⊓ d.1.N).comap d.1.N.subtype)
    · rw [card_submodulePairs_symm]
    · have hq := one_lt_card_residue (conjPrime₂ P)
      have hT : ∀ k l, Nat.card (submoduleChainSet (conjPrime₂ P) (d.1.N ⧸ (f.1.N ⊓ d.1.N).comap d.1.N.subtype) k l) = 0 := by
        intro k l
        rw [Nat.card_eq_zero]
        left
        refine ⟨fun Y => hfin ?_⟩
        obtain ⟨Y, hY⟩ := Y
        obtain ⟨_, _, hXY, hY'⟩ := hY
        apply Nat.finite_of_card_ne_zero
        rw [Submodule.card_eq_card_quotient_mul_card Y, hXY, hY']
        exact Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega))
      rw [hT, hT]
  · have h0 : ∀ k l, Nat.card {e : DecoSet E n ST SG //
        e ∈ d.heckeSet P.asIdeal k ∧ f ∈ e.heckeSet P.asIdeal l} = 0 := by
      intro k l
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun x => ?_⟩
      obtain ⟨e, he1, he2⟩ := x
      simp only [DecoSet.heckeSet, Set.mem_setOf_eq] at he1 he2
      apply hc
      refine ⟨he2.2.1.trans he1.2.1, he2.2.2.trans he1.2.2, ?_⟩
      intro p hp p' hp' x hx
      exact he1.1.1 (Submodule.smul_mem_smul hp (he2.1.1 (Submodule.smul_mem_smul hp' hx)))
    rw [h0, h0]
end Formalism.L2.Col
