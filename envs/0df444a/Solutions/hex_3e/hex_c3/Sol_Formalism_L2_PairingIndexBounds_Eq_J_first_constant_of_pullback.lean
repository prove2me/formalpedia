-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.first_constant_of_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:20:05.640876+00:00
-- url     : https://prove2.me/submissions/427eae1b-5770-492b-9002-7900c210e22e

import Definitions.hex_27.hex_aa.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MulIntegerMemBaseLattice
import Definitions.hex_8e.hex_b2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_OneEntryMem
import Definitions.hex_1d.hex_a3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_SecondConstantOfTrianglesData
import Definitions.hex_0e.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPOf
import Definitions.hex_13.hex_db.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_SecondConstantOfGaussSum
import Theorems.hex_19.hex_b5.Thm_Formalism_L2_PairingIndexBounds_Eq_J_first_constant_of_gauss_sum
import Theorems.hex_b2.hex_c9.Thm_Formalism_L2_PairingIndexBounds_Eq_J_gaussRow_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.PairingIndexBounds.Eq
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Ker.Base D cc δ}
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (hS : B.StdOK) (hL : B.LatAll) (hTL : Tr0L D B.tor) (hNeg : NegOneNorm D) : J1 B :=
  first_constant_of_gauss_sum hS hL hTL (gaussRow_of B hS hL hNeg)
end Formalism.L2.PairingIndexBounds.Eq.J
