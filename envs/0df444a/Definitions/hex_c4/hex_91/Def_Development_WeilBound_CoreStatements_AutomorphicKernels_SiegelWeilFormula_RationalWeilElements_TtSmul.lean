-- Prove2me | Definitions.hex_c4.hex_91.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalWeilElements_TtSmul
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalWeilElements_TtSmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:41:06.859773+00:00
-- url     : https://prove2.me/theorems/c49140a4-03bc-573f-a170-13f3c8bdb827
-- title:
--   Tt Smul
-- statement:
--   Definitions and structural lemmas for Tt Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalWeilElements/TtSmul.lean

import Definitions.hex_4e.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeylTheta_TWeylOf
import Definitions.hex_34.hex_4e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_DarbouxAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.TW.UpToPf
open PositivityTheory.SiegelWeilFormula.Tpar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end PositivityTheory.SiegelWeilFormula.TW.UpToPf
end


