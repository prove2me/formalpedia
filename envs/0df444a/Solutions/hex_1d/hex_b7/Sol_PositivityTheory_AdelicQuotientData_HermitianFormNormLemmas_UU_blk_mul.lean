-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.UU_blk_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:02:10.02346+00:00
-- url     : https://prove2.me/submissions/9cf1dd53-f0cf-4643-8991-8971e43fde4d

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c2.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentBlockMeasure
import Theorems.hex_49.hex_f0.Thm_PositivityTheory_AdelicQuotientData_HermitianFormNormLemmas_blk_mul_val
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
attribute [local instance] sc_GA
attribute [local instance] borel_GA
attribute [local instance] sf_adele
attribute [local instance] neg_adele
attribute [local instance] PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_sf PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_add PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_neg
namespace PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
theorem _root_.solution {j : ℕ} (hj : j < k) (x : UnipotentBlockColumnIndex k j j → Ad E) (n : GA E k) (hn : UU (j + 1) n) :
    UU j (blkU x * n) := by
  obtain ⟨h1, h2, h3⟩ := hn
  refine ⟨fun i c hci => ?_, fun i => ?_, fun i c hc => ?_⟩
  · have hci' : (c : ℕ) < i := hci
    rw [blk_mul_val j hj, h1 i c hci]
    by_cases h : (i : ℕ) < j
    · rw [h1 ⟨j, hj⟩ c (show (c : ℕ) < j by omega), mul_zero, add_zero]
    · rw [dif_neg h, zero_mul, add_zero]
  · rw [blk_mul_val j hj, h2 i]
    by_cases h : (i : ℕ) < j
    · rw [h1 ⟨j, hj⟩ i (show (i : ℕ) < j from h), mul_zero, add_zero]
    · rw [dif_neg h, zero_mul, add_zero]
  · have hc' : (c : ℕ) < j := hc
    rw [blk_mul_val j hj, h3 i c (by omega), h1 ⟨j, hj⟩ c (show (c : ℕ) < j from hc'), mul_zero,
      add_zero]
end PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
