-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.sub_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:19:55.667855+00:00
-- url     : https://prove2.me/submissions/d0eb9d5f-cd55-498b-888d-8375f11e5144

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
variable {U : Scheme.{0}} {G : Type*} [AddCommGroup G]
namespace LateralTheory.KummerTheory.AW
theorem _root_.solution {A : Type*} {N : ℕ} (x : Sx E N U) (F : ∀ q : ℕ, Sx E q U → A) (p : ℕ) {q q' : ℕ} (e : q = q')
    (h : p + q ≤ N) : F q (x.sub p q h) = F q' (x.sub p q' (e ▸ h)) := by
  subst e; rfl
end LateralTheory.KummerTheory.AW
