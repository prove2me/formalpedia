-- Prove2me | solution 1 for ReciprocityTheory.PGsh.pairingProperties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:18:51.97144+00:00
-- url     : https://prove2.me/submissions/6e5a3b3e-7cbc-429c-a47e-8046b706864c

import Definitions.hex_54.hex_79.Def_ReciprocityTheory_DualLattices_SeriesState
import Definitions.hex_36.hex_a9.Def_ReciprocityTheory_DualLattices_InstAddCommMonoidFibreFst
import Definitions.hex_6d.hex_1d.Def_ReciprocityTheory_DualLattices_NsmulFstAddSnd
import Definitions.hex_30.hex_25.Def_ReciprocityTheory_DualLattices_IsPairingValueAddRight
import Theorems.hex_ce.hex_39.Thm_ReciprocityTheory_PGsh_BX_pairing_exists
import Theorems.hex_06.hex_b3.Thm_ReciprocityTheory_PGsh_BX_pairing_unique
import Theorems.hex_ab.hex_59.Thm_ReciprocityTheory_PGsh_BX_isPairingValue_add_left
import Theorems.hex_2a.hex_42.Thm_ReciprocityTheory_PGsh_BX_isPairingValue_add_right
import Theorems.hex_4c.hex_0e.Thm_ReciprocityTheory_PGsh_BX_pairing_sw
import Theorems.hex_10.hex_ec.Thm_ReciprocityTheory_PGsh_BX_pairing_pow
import Theorems.hex_fb.hex_2b.Thm_ReciprocityTheory_PGsh_BX_pairing_map
import Theorems.hex_f9.hex_d3.Thm_ReciprocityTheory_PGsh_BX_pairing_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
namespace ReciprocityTheory.PGsh
theorem _root_.solution (B : BX R₀) : PairingPropertiesStatement B := by
  refine ⟨fun R N x y hx hy => B.pairing_exists N x y hx hy,
    fun R N x y z z' h h' => B.pairing_unique N x y z z' h h',
    fun R N x x' y z z' w h h' hw => B.pairing_unique N _ _ _ _ hw (B.isPairingValue_add_left N x x' y z z' h h'),
    fun R N x y y' z z' w h h' hw => B.pairing_unique N _ _ _ _ hw (B.isPairingValue_add_right N x y y' z z' h h'),
    fun R N x y z z' h h' => ?_, fun R N x y z h => B.pairing_pow N x y z h,
    fun R S f N x y z h => B.pairing_map f N x y z h,
    fun R N p x y z hx hy h => B.pairing_mul N p x y z hx hy h⟩
  rw [← B.pairing_unique N y x _ _ (B.pairing_sw N x y z h) h', mul_inv_cancel]
end ReciprocityTheory.PGsh
