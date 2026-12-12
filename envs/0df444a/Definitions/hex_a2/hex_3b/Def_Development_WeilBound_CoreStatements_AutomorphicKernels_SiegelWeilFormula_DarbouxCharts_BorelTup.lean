-- Prove2me | Definitions.hex_a2.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_BorelTup
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_BorelTup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:32:48.468798+00:00
-- url     : https://prove2.me/theorems/a23bc8e2-5fac-51b5-ae6a-ab455684d43b
-- title:
--   Borel Tup
-- statement:
--   Definitions and structural lemmas for Borel Tup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DarbouxCharts/BorelTup.lean

import Definitions.hex_90.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_TChart
import Definitions.hex_98.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnitaryChartEquiv_CEquivApply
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
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
namespace PositivityTheory.SiegelWeilFormula.Tunit
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory.SiegelWeilFormula.TBij.Adp PositivityTheory.SiegelWeilFormula.KTunit
local instance (priority := high) measTup' {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] :
    MeasurableSpace (κ → AF F) := borel _
local instance borelTup' {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] : BorelSpace (κ → AF F) := ⟨rfl⟩
end PositivityTheory.SiegelWeilFormula.Tunit
end


