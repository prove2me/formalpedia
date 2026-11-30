-- Prove2me | solution 1 for GlobalTheory.SplitDP.isPreDividedPowers_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:02:48.714118+00:00
-- url     : https://prove2.me/submissions/e0140556-1bda-4d89-8db9-b4136394da69

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_d1.hex_b8.Thm_GlobalTheory_SplitDP_th_null
import Theorems.hex_dc.hex_5e.Thm_GlobalTheory_SplitDP_th_zero
import Theorems.hex_3f.hex_8e.Thm_GlobalTheory_SplitDP_th_one
import Theorems.hex_fe.hex_59.Thm_GlobalTheory_SplitDP_th_mem
import Theorems.hex_93.hex_03.Thm_GlobalTheory_SplitDP_th_add
import Theorems.hex_ee.hex_89.Thm_GlobalTheory_SplitDP_th_mul_dpow
import Theorems.hex_26.hex_70.Thm_GlobalTheory_SplitDP_th_mul
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}
namespace GlobalTheory.SplitDP
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) :
    IsPreDP (J.map (algebraMap B P) ⊔ 𝔞) (th δ ε η) where
  null n x hx := th_null h𝔞 n x hx
  zero x hx := th_zero h𝔞 x hx
  one x hx := th_one h𝔞 x hx
  mem n hn x hx := th_mem h𝔞 n hn x hx
  add n x hx y hy := th_add h𝔞 n x hx y hy
  mul n c x hx := th_mul h𝔞 n c x hx
  mul_dpow m n x hx := th_mul_dpow h𝔞 m n x hx
end GlobalTheory.SplitDP
