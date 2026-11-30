-- Prove2me | Definitions.hex_75.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Unitarize
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Unitarize
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:27:23.488661+00:00
-- url     : https://prove2.me/theorems/758432fe-d05e-57a4-9c5e-f37c3ef0bc9d
-- title:
--   Unitarize
-- statement:
--   Definitions and structural lemmas for Unitarize, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/Unitarize.lean

import Definitions.hex_de.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_PtrScalar
import Definitions.hex_1b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsStatement
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open UnitA UnitB
section SlopeTestRemainingChoices
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
def hvec (f : Fin n → D) : Fin n → H := fun c => ((f c : D) : H)
end SlopeTestRemainingChoices
end ReciprocityTheory.ChartRestriction.DS


