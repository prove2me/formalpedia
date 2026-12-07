-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.UU_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:16.134003+00:00
-- url     : https://prove2.me/submissions/f09d5fa8-f689-43a5-83b0-9ceccf1a067c

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c2.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentBlockMeasure
import Theorems.hex_9f.hex_66.Thm_PositivityTheory_AdelicQuotientData_HermitianFormNormLemmas_bU_mul_neg
import Theorems.hex_30.hex_3e.Thm_PositivityTheory_AdelicQuotientData_HermitianFormNormLemmas_UU_col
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
theorem _root_.solution {j : ℕ} (hj : j < k) (u : GA E k) (hu : UU j u) :
    ∃ (y : UnipotentBlockColumnIndex k j j → Ad E) (u' : GA E k), UU (j + 1) u' ∧ u = blkU y * u' :=
  ⟨colU u j, blkU (-colU u j) * u, UU_col hj u hu, by rw [← mul_assoc, bU_mul_neg, one_mul]⟩
end PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
