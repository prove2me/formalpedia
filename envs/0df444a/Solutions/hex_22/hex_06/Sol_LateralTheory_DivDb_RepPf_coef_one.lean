-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.coef_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:53:08.018542+00:00
-- url     : https://prove2.me/submissions/81bbfe69-a1bd-4ae4-adc9-8e6b1f6e561c

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Theorems.hex_a0.hex_6b.Thm_LateralTheory_DivDb_RepPf_coef_zero
import Theorems.hex_98.hex_cd.Thm_LateralTheory_DivDb_RepPf_coef_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable (p : Fin n → Mat C N) (E : Fin n → Fin n → Mat C N)
variable {p E}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) (i j : Fin n) :
    coef p E 1 i j = (1 : Matrix (Fin n) (Fin n) C) i j := by
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    have hE : E i i ≠ 0 := by rw [hM.2.1 i]; exact hp.2 i
    apply smul_left_injective C hE
    simp only
    rw [← coef_spec hM R.one_mem, one_smul, mul_one, (hp.1.idem i).eq, hM.2.1 i]
  · rw [Matrix.one_apply_ne hij]
    by_cases hE : E i j = 0
    · exact coef_zero p E hE
    apply smul_left_injective C hE
    simp only
    rw [← coef_spec hM R.one_mem, zero_smul, mul_one, hp.1.ortho hij]
end LateralTheory.DivDb.RepPf
