-- Prove2me | solution 1 for CVQKD.Discrete.Code.cell_smoothing
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:24.932984+00:00
-- url     : https://prove2.me/submissions/09bb359f-6408-4f07-924a-9ff61fb7089d

import Definitions.hex_33.hex_f6.Def_CVQKD_Discrete_Matching_Charge
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_9e.hex_0e.Def_CVQKD_Discrete_Matching_Cost
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_8a.hex_d7.Def_CVQKD_Discrete_Matching_Leakage
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_7e.hex_da.Def_CVQKD_Discrete_Protocol_Smoothing
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_fd.hex_4c.Thm_CVQKD_Discrete_Code_cell_le
import Theorems.hex_ff.hex_c5.Thm_CVQKD_Discrete_correct_contraction
import Theorems.hex_d2.hex_3a.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_trace_le
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {V Tag : Type*} [Fintype V] [Fintype Tag] [DecidableEq Tag]
  (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

include hw in
omit [DecidableEq Tag] [SeparableSpace E] in
private theorem publicCell_trace {A : ℝ} (ha : 0 ≤ A) (S : Announcement n q → HermitianTC E)
    (ht : (∑ c, realTrace (S c)) ≤ 1) (t r : ℕ) (htag : Fintype.card Tag = 2^r) :
    (∑ j, realTrace (publicCell t Tag w A S j)) ≤ A * (2 : ℝ)^(t+r) / (2 : ℝ)^(2*n) := by
  have he (c : Announcement n q) :
      ∑ v, ((Fintype.card Tag : ℝ) * (rawFactor n w v * (A * realTrace (S c)))) =
      (2 : ℝ)^r / (2 : ℝ)^(2*n) * (A * realTrace (S c)) := by
    simp only [← Finset.mul_sum,← Finset.sum_mul,rawFactor, ← Finset.sum_div,hw.2,htag,
      Nat.cast_pow,Nat.cast_ofNat]
    ring
  simp only [Fintype.sum_prod_type,publicCell,map_smul,smul_eq_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,he,syndrome_card,Nat.cast_pow,Nat.cast_ofNat,← Finset.mul_sum]
  rw [pow_add]
  refine le_trans ?_ (show A * ((2 : ℝ)^t * 2^r) / 2^(2*n) * (∑ c, realTrace (S c)) ≤ _
    from mul_le_of_le_one_right (by positivity) ht)
  exact le_of_eq (by ring)
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {V Tag : Type*} [Fintype V] [Fintype Tag] [DecidableEq Tag]
  (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)
open CVQKD.Discrete.Code

theorem solution {A : ℝ} (ha : 0 ≤ A) (r : ℕ) (htag : Fintype.card Tag = 2^r)
    {g : Sample n m → HermitianTC E} (hg : Integrable g (sampleMeasure n m))
    (hq : ∀ᵐ x ∂sampleMeasure n m, Positive (g x)) :
    smoothingCost (correctRaw (D.checked T w hw tag) (sampleMeasure n m) g)
      (A * (2 : ℝ)^(t+r) / (2 : ℝ)^(2*n)) ≤ cellCost D.blocks q g A := by
  apply le_csInf (cellCost_nonempty _ _ _ _)
  rintro d ⟨f,hf,hp,hm,⟨S,hs,ht,hd⟩,rfl⟩
  let R := D.checked T w hw tag
  let W := correctRaw R (sampleMeasure n m) f
  let B := publicCell t Tag w A S
  refine le_trans (smoothing_witness _ W (diagonalAssembly B) ?_ ?_ ?_ ?_ ?_)
    (correct_contraction R hg hf hq hp)
  · intro z
    exact diagonalAssembly_positive _ (fun j => (correctR R).mapDensity_positive hf hp (z,j))
  · refine le_trans ?_ (((correctR R).mapDensity_trace_le hf hp).trans hm)
    simp only [W,correctRaw,diagonalAssembly_trace,Fintype.sum_prod_type]
    exact le_rfl
  · exact diagonalAssembly_positive _ (fun j =>
      ((hs j.1.1).smul ha).smul (div_nonneg (hw.1 _) (by positivity)))
  · rw [diagonalAssembly_trace]
    exact publicCell_trace w hw ha S ht t r htag
  · intro z
    unfold W correctRaw
    rw [← diagonalAssembly_sub]
    apply diagonalAssembly_positive
    intro j
    rw [← operator_le_iff_positive_sub]
    refine (D.cell_le T w hw tag hf hp z j).trans ?_
    simp only [B,publicCell,map_smul]
    exact smul_le_smul_of_nonneg_left (hd z j.1.1) (div_nonneg (hw.1 _) (by positivity))
