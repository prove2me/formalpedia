-- Prove2me | Definitions.hex_bc.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_IsOpAdm
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_IsOpAdm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T01:10:28.607692+00:00
-- url     : https://prove2.me/theorems/bcb4e395-9dd6-5a5c-a807-321fbb4fa7c8
-- title:
--   Is Op Adm
-- statement:
--   Definitions and structural lemmas for Is Op Adm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/IsOpAdm.lean

import Definitions.hex_89.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_AlgInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
open scoped Matrix
namespace PositivityTheory.SiegelWeilFormula.TBij
variable {F : Type} [Field F] [NumberField F]
end PositivityTheory.SiegelWeilFormula.TBij
end


