-- Prove2me | solution 1 for GlobalTheory.QuadPrim.apply_nat_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:41:33.41794+00:00
-- url     : https://prove2.me/submissions/e1777659-2722-434d-9691-0d5e3c61ce43

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.QuadPrim
namespace GlobalTheory.QuadPrim
theorem _root_.solution {n : ℕ} (χ : DirichletCharacter ℂ n) {a : ℕ} (ha : ¬ a.Coprime n) :
    χ (a : ZMod n) = 0 :=
  χ.map_nonunit (fun h => ha ((ZMod.isUnit_iff_coprime a n).mp h))
end GlobalTheory.QuadPrim
