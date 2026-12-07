-- Prove2me | solution 2 for LateralTheory.DivDb.SemisPf.inv_mul_rho
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:13.260702+00:00
-- url     : https://prove2.me/submissions/02482399-bc66-4a81-b86e-7fd2b9b57779

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a3.hex_22.Def_Development_EtaleCohomology_DivisorCycles_SemisPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.SemisPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
theorem solution {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin N) C) (g : Γ) :
    (ρ g⁻¹ : Mat C N) * (ρ g : Mat C N) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
