-- Prove2me | solution 1 for MassDataIdxLatFree.span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:51:10.727493+00:00
-- url     : https://prove2.me/submissions/ae4b75c4-adbf-42e6-9850-cb827982d018

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOf
import Definitions.hex_c9.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGl
import Definitions.hex_e0.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanTopFamily
import Definitions.hex_a1.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatFreeHolds
import Theorems.hex_c3.hex_0d.Thm_UpperTheory_Reformulated_B_SpanTopFamily_span_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxLatFree
open NumberField
variable {E K : Type} [Field E] [NumberField E] [Field K] (O : ValuationSubring K) (ι : E →+* K)
  {n : Type} [Fintype n] [DecidableEq n]
namespace MassDataIdxLatFree
theorem _root_.solution (L : Submodule (𝓞 E) (n → E)) (hL : Submodule.span E (L : Set (n → E)) = ⊤) :
    Submodule.span K (Mι O ι L : Set (n → K)) = ⊤ :=
  by apply _root_.UpperTheory.Reformulated.B.SpanTopFamily.span_top <;> assumption
end MassDataIdxLatFree
