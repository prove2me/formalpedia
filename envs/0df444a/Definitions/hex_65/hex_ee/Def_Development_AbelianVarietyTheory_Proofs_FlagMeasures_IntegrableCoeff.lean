-- Prove2me | Definitions.hex_65.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableCoeff
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableCoeff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:53:47.46508+00:00
-- url     : https://prove2.me/theorems/65ee7af6-a43e-5499-a287-48c45c6a1ff7
-- title:
--   Integrable Coeff
-- statement:
--   Definitions and structural lemmas for Integrable Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrableCoeff.lean

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_a9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepresentationUnitaryMulContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab
open scoped InnerProductSpace Classical
noncomputable section
namespace GlobalTheory.LevelIdem
section Conv
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Conv
section Alg
variable {Q : Type} [Group Q] [Fintype Q]
end Alg
section Lev
variable {I : AutInst} {g : ℕ} {Q : Type} [Group Q] (ρ : Red I g Q)
end Lev
end GlobalTheory.LevelIdem


