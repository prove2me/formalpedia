-- Prove2me | solution 1 for LateralTheory.DivDb.ExpVanPf.deriv_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:53:58.918707+00:00
-- url     : https://prove2.me/submissions/3cd04c1b-dd85-4962-9f58-98f81e638d2f

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ea.hex_e2.Def_Development_EtaleCohomology_DivisorCycles_ExpVanPf
import Theorems.hex_14.hex_1d.Thm_LateralTheory_DivDb_ExpVanPf_deriv_E

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ExpVanPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C] {N : ℕ}
namespace LateralTheory.DivDb.ExpVanPf
theorem _root_.solution (Y : Mat C N) (f : MP C N) :
    PowerSeries.derivative C (F Y f) = F Y (DX Y f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [F]
  | add p q hp hq => simp only [F, map_add] at * <;> rw [hp, hq]
  | mul_X p i hp =>
    simp only [F, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, smul_eq_mul, map_add] at *
    rw [hp, ← deriv_E]
end LateralTheory.DivDb.ExpVanPf
