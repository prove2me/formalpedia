-- Prove2me | Definitions.hex_fe.hex_cf.Def_UnitaryProducts_Prose_UnitTransfer
-- name    : UnitaryProducts_Prose_UnitTransfer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:36:47.380154+00:00
-- url     : https://prove2.me/theorems/fecff776-9697-5a14-a62d-545a187fc5e1
-- title:
--   Unit Transfer
-- statement:
--   Definitions and structural lemmas for Unit Transfer, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitTransfer.lean

module
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Units
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Prose


