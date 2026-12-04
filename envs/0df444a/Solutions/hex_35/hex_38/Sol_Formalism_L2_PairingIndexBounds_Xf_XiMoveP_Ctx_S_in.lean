-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.S_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:51:39.849383+00:00
-- url     : https://prove2.me/submissions/c738d023-c563-4eb2-9672-efe9d1ed61e8

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_99.hex_5f.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_c1a
import Theorems.hex_76.hex_d1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ex_sg_int
import Theorems.hex_49.hex_bc.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_PhiR_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Ctx
theorem _root_.solution (X : Ctx D cc δ p lam La₁ La b₁ b c d n ε Φ Np) (sg : ℤ) {y : Fin r → Fin (p ^ n)}
    (hy : cv D cc δ b₁ (lyc D p n ε y) ∈ La) :
    Ssum D cc δ b₁ ε Φ sg y = ∑ a : Fin r → Fin (p ^ n), PhiR Φ a := by
  unfold Ssum
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases X.PhiR_cases a with h | h
  · obtain ⟨k, hk⟩ := X.c1a hy h
    rw [hk, Ex_sg_int, mul_one]
  · rw [h, zero_mul]
end Ctx
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
