-- Prove2me | solution 1 for PositivityTheory.Sph.M2.ZC.A_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:55:15.371589+00:00
-- url     : https://prove2.me/submissions/3f083826-aaa2-4ebc-be06-92f7f28aac25

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover
import Theorems.hex_8f.hex_c0.Thm_PositivityTheory_Sph_M2_ZC_mem_A
import Theorems.hex_36.hex_e4.Thm_PositivityTheory_Sph_M2_ZC_pi_ne
import Theorems.hex_51.hex_6e.Thm_PositivityTheory_Sph_M2_ZC_pi_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.ZC
open Matrix Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {ϖ : L} {c : L →+* L} {q : ℕ}
namespace PositivityTheory.Sph.M2.ZC
theorem _root_.solution (h : IsUnramInv ϖ c q) (r : L) : A (ϖ⁻¹ * r) ≤ A r := by
  intro y hy
  rw [mem_A] at hy ⊢
  have := (intL L).mul_mem (pi_int h) hy
  rwa [mul_assoc, mul_inv_cancel_left₀ (pi_ne h)] at this
end PositivityTheory.Sph.M2.ZC
