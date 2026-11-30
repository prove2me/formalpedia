-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.bd_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:58.066421+00:00
-- url     : https://prove2.me/submissions/7fb11ca0-e567-4133-9304-2c5295fbbdc7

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
theorem _root_.solution {f g : ∀ p : ℕ, Sx E p U → G} {M : ℕ} (h : ∀ N y, N + 1 = M → f N y = g N y) (x : Sx E M U) :
    bd f M x = bd g M x := by
  cases M with
  | zero => rfl
  | succ N => exact Finset.sum_congr rfl fun i _ => by rw [h N _ rfl]
end LateralTheory.KummerTheory.AW
