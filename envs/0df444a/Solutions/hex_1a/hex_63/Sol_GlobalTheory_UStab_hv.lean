-- Prove2me | solution 1 for GlobalTheory.UStab.hv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:36:52.691501+00:00
-- url     : https://prove2.me/submissions/0c212781-3641-4f06-ad48-d074b1ffa135

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
import Theorems.hex_df.hex_a5.Thm_GlobalTheory_UStab_uK_val
import Theorems.hex_d1.hex_87.Thm_P2M_GlobalTheory_UStab__U_uK_b6b6ffb1ccf1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UStab
open GlobalTheory.HermCSA NumberField
open scoped TensorProduct
variable {C : Type} [Ring C] (s : C →+ C) (hm : ∀ x y, s (x * y) = s y * s x) (hi : ∀ x, s (s x) = x)
  (K : Type) [CommRing K]
include hm hi
namespace GlobalTheory.UStab
theorem _root_.solution (x : Cˣ) : ((σU (sK s K) (sK_mul s K hm) (sK_sK s K hi) (uK K x) * uK K x : (K ⊗[ℤ] C)ˣ) : K ⊗[ℤ] C)
    = (1 : K) ⊗ₜ (s x * (x : C)) := by
  rw [σU_uK s hm hi, Units.val_mul, uK_val, uK_val, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
end GlobalTheory.UStab
