-- Prove2me | solution 1 for Nikodym.LowerBound.jetsLinearMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:15:31.828314+00:00
-- url     : https://prove2.me/submissions/4a339b96-794b-4e69-b234-c23fe508b66a

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} (I : Ideal (MvPolynomial (Fin d) K)) (x : ι → Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution (f : MvPolynomial (Fin d) K) (i : ι) :
    jetsLinearMap I x r f i = Ideal.Quotient.mk (jetIdeal I (x i) r) f :=
  rfl
end Nikodym.LowerBound
