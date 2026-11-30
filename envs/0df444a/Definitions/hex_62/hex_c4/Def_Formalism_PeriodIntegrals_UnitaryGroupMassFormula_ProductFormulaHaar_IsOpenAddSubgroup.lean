-- Prove2me | Definitions.hex_62.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_IsOpenAddSubgroup
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_IsOpenAddSubgroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:39:31.28385+00:00
-- url     : https://prove2.me/theorems/62c46487-e270-5471-a20d-a75d4e4c1fd6
-- title:
--   Is Open Add Subgroup
-- statement:
--   Definitions and structural lemmas for Is Open Add Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/IsOpenAddSubgroup.lean

import Mathlib
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
namespace PI.ProdFormulaE.ROpen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
end PI.ProdFormulaE.ROpen
end


