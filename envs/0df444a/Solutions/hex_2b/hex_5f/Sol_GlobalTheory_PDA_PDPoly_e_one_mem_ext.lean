-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.e_one_mem_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:06:06.336144+00:00
-- url     : https://prove2.me/submissions/bfbce80c-1508-4b52-af05-b20ac41a1233

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_92.hex_14.Thm_GlobalTheory_PDA_PDPoly_e_succ_mem_aug

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] _root_.GlobalTheory.PDA.PDPoly.ring
  _root_.GlobalTheory.PDA.PDPoly.alg
namespace GlobalTheory.PDA
namespace _root_.GlobalTheory.PDA.PDPoly
theorem _root_.solution (Q : _root_.GlobalTheory.PDA.PDPoly B)
    (J : Ideal B) : Q.e 1 ∈ Q.ext J :=
  Ideal.mem_sup_right (Q.e_succ_mem_aug 0)
end _root_.GlobalTheory.PDA.PDPoly
end GlobalTheory.PDA
