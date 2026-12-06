-- Prove2me | solution 1 for GlobalTheory.CuspSpectrum.Model.exists_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:39:50.024953+00:00
-- url     : https://prove2.me/submissions/f8b98821-e32b-489a-aadb-2f6a4c015f6e

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_07.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsTraceClassOfRankZero
import Theorems.hex_fa.hex_98.Thm_GlobalTheory_Cusp_Model_L2cusp_ne_bot
import Theorems.hex_5f.hex_7b.Thm_GlobalTheory_Cusp_Model_wittIndex_line
import Theorems.hex_53.hex_ef.Thm_GlobalTheory_CuspSpectrum_Model_exists_measure
import Theorems.hex_ff.hex_2c.Thm_GlobalTheory_CuspSpectrum_exists_RcuspOp_ne_zero
import Theorems.hex_6c.hex_53.Thm_GlobalTheory_Mem_nonempty_record_of_locStage
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory Set Filter NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.Orb GlobalTheory.AdelicU GlobalTheory.SplitWeil GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspSpectrum GlobalTheory.CuspSpectrum.Model
theorem solution : ∃ (D : D7) (V : HSp D) (μ : Measure (GA D V)) (_ : μ.IsHaarMeasure)
    (_ : μ.IsMulRightInvariant), V.rank = 1 ∧ ∃ f ∈ CcGA V, RcuspOp V μ f ≠ 0 := by
  obtain ⟨D⟩ := Mem.nonempty_record_of_locStage
  obtain ⟨μ, _, _⟩ := exists_measure D (line D)
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L2cusp_ne_bot μ (wittIndex_line D))
  obtain ⟨f, hf, h⟩ := exists_RcuspOp_ne_zero (v := ⟨v, hv⟩) fun e => h0 (congrArg Subtype.val e)
  exact ⟨D, line D, μ, ‹_›, ‹_›, rfl, f, hf, fun e => h (by rw [e]; rfl)⟩
