-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.ec_injective
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:24:21.766163+00:00
-- url     : https://prove2.me/submissions/0b70719e-5894-4573-8246-bbee8b0ad0a0

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_22.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_TensForm
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct MatrixOrder ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}
theorem _root_.solution : Function.Injective (ec (V := V) d)  := by
  first | exact (TensorProduct.piScalarRight ℂ ℂ V (Fin d)).injective | (intro a b h; exact ((TensorProduct.piScalarRight ℂ ℂ V (Fin d)).injective (by simpa [PositivityTheory.Rg.Cz.J.ec] using h))) | (unfold PositivityTheory.Rg.Cz.J.ec; exact (TensorProduct.piScalarRight ℂ ℂ V (Fin d)).injective)

