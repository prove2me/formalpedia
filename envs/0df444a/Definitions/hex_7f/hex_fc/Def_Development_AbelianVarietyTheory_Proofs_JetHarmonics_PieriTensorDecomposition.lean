-- Prove2me | Definitions.hex_7f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:36:25.990192+00:00
-- url     : https://prove2.me/theorems/7ffc95db-4487-52ab-b13f-9c6be6676e88
-- title:
--   Pieri Tensor Decomposition
-- statement:
--   Definitions and structural lemmas for Pieri Tensor Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PieriTensorDecomposition.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_cd.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGapsStatement
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_3e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosureStatement
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesParameterUnique
import Definitions.hex_47.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionParameters
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRepStatement
import Definitions.hex_6d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section TensOrthAux
namespace GlobalTheory.TensExists.Orth
variable {k r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
end GlobalTheory.TensExists.Orth
end TensOrthAux
namespace GlobalTheory.TensExists
end GlobalTheory.TensExists


