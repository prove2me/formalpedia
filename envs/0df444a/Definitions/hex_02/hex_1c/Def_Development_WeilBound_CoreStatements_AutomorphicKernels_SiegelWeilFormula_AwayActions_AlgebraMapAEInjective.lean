-- Prove2me | Definitions.hex_02.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AlgebraMapAEInjective
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AlgebraMapAEInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:58:14.372548+00:00
-- url     : https://prove2.me/theorems/021c6f87-613e-5cea-a222-a99bcd7a8456
-- title:
--   Algebra Map AEInjective
-- statement:
--   Definitions and structural lemmas for Algebra Map AEInjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/AlgebraMapAEInjective.lean

import Definitions.hex_91.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SumIdemMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
namespace PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
instance isIntegral_AE : Algebra.IsIntegral (AF F) (AE F E) := by
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  infer_instance
end PositivityTheory.SiegelWeilFormula.KAway
end


