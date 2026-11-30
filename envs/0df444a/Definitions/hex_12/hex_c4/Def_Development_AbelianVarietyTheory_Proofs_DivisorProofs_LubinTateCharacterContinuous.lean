-- Prove2me | Definitions.hex_12.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateCharacterContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateCharacterContinuous
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:11:53.942425+00:00
-- url     : https://prove2.me/theorems/12c45d38-8b79-5eb3-adb5-69c560b29ea1
-- title:
--   Lubin Tate Character Continuous
-- statement:
--   Definitions and structural lemmas for Lubin Tate Character Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateCharacterContinuous.lean

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GlobalTheory.PZ.LTExist
namespace GlobalTheory.PMC.LTCont
section Abstract
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
end Abstract
section Padic
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] omRel om_isValuativeTopology om_valuativeExtension finExt_finiteDimensional
end Padic
end GlobalTheory.PMC.LTCont
end


