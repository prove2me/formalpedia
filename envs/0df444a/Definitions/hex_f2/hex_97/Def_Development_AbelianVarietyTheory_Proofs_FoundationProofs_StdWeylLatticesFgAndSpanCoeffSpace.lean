-- Prove2me | Definitions.hex_f2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StdWeylLatticesFgAndSpanCoeffSpace
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_StdWeylLatticesFgAndSpanCoeffSpace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:20:41.37022+00:00
-- url     : https://prove2.me/theorems/f297be1b-3623-4581-9668-e92330be9973
-- title:
--   Std Weyl Lattices Fg And Span Coeff Space
-- statement:
--   Definitions and structural lemmas for Std Weyl Lattices Fg And Span Coeff Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StdWeylLatticesFgAndSpanCoeffSpace.lean

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
namespace GlobalTheory.StdLatSpan
variable (K : Type) [Field K] [NumberField K]
end GlobalTheory.StdLatSpan


