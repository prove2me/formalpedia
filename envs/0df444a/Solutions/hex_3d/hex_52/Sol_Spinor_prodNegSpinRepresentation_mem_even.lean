-- Prove2me | solution 1 for Spinor.prodNegSpinRepresentation_mem_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:38:52.263829+00:00
-- url     : https://prove2.me/submissions/fd6bab81-f263-4d9c-adfc-f5c8409bdc35

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    {g : spinGroup (Q.prod <| -Q)} {x : prodNegSpinorModule (K := K) (V := V)}
    (hx : x ∈ evenProdNegSpinorModule (K := K) (V := V)) :
    prodNegSpinRepresentation (K := K) (V := V) Q hQ g x ∈
      evenProdNegSpinorModule (K := K) (V := V) := by
  exact HyperbolicPresentation.spinRepresentation_mem_even
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (P := prodNegPresentation (K := K) (V := V) Q hQ) hx
end Spinor
