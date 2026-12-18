-- Prove2me | solution 1 for StatDiscrimInfo.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:57:04.194115+00:00
-- url     : https://prove2.me/submissions/beabd70b-5fd9-4d62-b5f4-ab81fd919870

import Mathlib
import Definitions.hex_56.hex_4f.Def_StatDiscrimInfo_SlightlyMoreInformative
import Definitions.hex_99.hex_65.Def_StatDiscrimInfo_NarrowsGap
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder
import Definitions.hex_af.hex_2d.Def_StatDiscrimInfo_Decomposition
import Theorems.hex_06.hex_c7.Thm_StatDiscrimInfo_theorem_1

namespace StatDiscrimInfo

theorem aux_instr_zero {Θ : Type*} [Fintype Θ] {S S' : Type*} [Fintype S] [Fintype S']
    (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (hg : IsGarbling σ' σ g) (â : S → Θ → ℝ) (â' : S' → Θ → ℝ)
    (h : SlightlyMoreInformative g â â') : instr p q σ' g â â' = 0 := by
  unfold instr
  apply Finset.sum_eq_zero; intro s' _
  have : ∀ θ, ∑ s, g s s' * â s θ = â' s' θ := by
    intro θ
    have e : ∀ s, g s s' * â s θ = g s s' * â' s' θ := by
      intro s
      rcases (hg.1 s s').1.lt_or_eq with hpos | hzero
      · rw [h s s' hpos]
      · rw [← hzero, zero_mul, zero_mul]
    simp_rw [e]; rw [← Finset.sum_mul, hg.2.1 s', one_mul]
  simp_rw [this, sub_self, mul_zero, Finset.sum_const_zero, mul_zero]

end StatDiscrimInfo

open StatDiscrimInfo in
theorem solution {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S S' : Type*} [Fintype S] [Fintype S'] [LinearOrder S']
    (A : Firm Θ) (p qI qJ : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (σ' : SignalStructure Θ S') (hIJ : LRge qI qJ)
    (gI gJ : S → S' → ℝ) (hgI : IsGarbling σ' σ gI) (hgJ : IsGarbling σ' σ gJ)
    (âI âJ : S → Θ → ℝ) (âI' âJ' : S' → Θ → ℝ)
    (hâI : IsSelection A qI σ âI) (hâI' : IsSelection A qI σ' âI')
    (hâJ : IsSelection A qJ σ âJ) (hâJ' : IsSelection A qJ σ' âJ')
    (h1 : A.IsMonotone) (h2 : IsMLR σ') (h3 : LRge qI p) (h4 : LRge p qJ)
    (h5 : SlightlyMoreInformative gI âI âI' ∧ SlightlyMoreInformative gJ âJ âJ') :
    NarrowsGap A p qI qJ σ σ' := by
  obtain ⟨aI, -, cI⟩ := theorem_1 A p qI σ σ' gI hgI âI hâI âI' hâI'
  obtain ⟨aJ, -, cJ⟩ := theorem_1 A p qJ σ σ' gJ hgJ âJ hâJ âJ' hâJ'
  have iI := aux_instr_zero p qI σ σ' gI hgI âI âI' h5.1
  have iJ := aux_instr_zero p qJ σ σ' gJ hgJ âJ âJ' h5.2
  have dI := (cI h1 h2).2 h3
  have dJ := (cJ h1 h2).1 h4
  unfold NarrowsGap
  linarith


