-- Prove2me | Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:08:33.599964+00:00
-- url     : https://prove2.me/theorems/c2236f4d-1361-5dcc-94dc-26e214a6fcc0
-- title:
--   Sch Sharp A
-- statement:
--   Definitions and structural lemmas for Sch Sharp A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SchSharpA.lean

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
abbrev tco (s : Finset (Fin (n * n))) (y : TensorProduct ℂ M (Fock n)) : M :=
  tcoef ((fockBasis n).coord s) y
def tform (y y' : TensorProduct ℂ M (Fock n)) : ℂ :=
  ∑ s, inner ℂ (tco s y) (tco s y')
section Shift
end Shift
end ReciprocityTheory.ChartRestriction.DS


