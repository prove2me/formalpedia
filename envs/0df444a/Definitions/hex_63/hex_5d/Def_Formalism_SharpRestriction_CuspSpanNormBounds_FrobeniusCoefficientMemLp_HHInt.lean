-- Prove2me | Definitions.hex_63.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHInt
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:51.823068+00:00
-- url     : https://prove2.me/theorems/635d0b8e-aca7-5401-9d87-51c8eeeb0670
-- title:
--   HHInt
-- statement:
--   Definitions and structural lemmas for HHInt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/HHInt.lean

import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
namespace Formalism.MainNotions.S.Pv.HH
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
def intS : Subring D.host.E := (integralClosure ℤ D.host.E).toSubring
def IntM {N : ℕ} (Z : Matrix (Fin N) (Fin N) D.host.E) : Prop := ∀ a b, Z a b ∈ intS D
end Formalism.MainNotions.S.Pv.HH
end


