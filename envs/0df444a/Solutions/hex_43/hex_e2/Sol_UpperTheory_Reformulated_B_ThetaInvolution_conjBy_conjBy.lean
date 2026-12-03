-- Prove2me | solution 1 for UpperTheory.Reformulated.B.ThetaInvolution.conjBy_conjBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T20:28:36.940595+00:00
-- url     : https://prove2.me/submissions/068ac0b1-e624-4704-925e-38985cd6f89b

import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ThetaInvolution
theorem _root_.solution :
    ∀ {C D : Type} [inst : CommRing C] [inst_1 : Group D] (h h' : GL (Fin (3 : ℕ)) C)
      (r : D →* UpperTheory.Reformulated.B.ThetaInvolution.GG (3 : ℕ) C),
      UpperTheory.Reformulated.B.ThetaInvolution.conjBy (h * h')⁻¹ (UpperTheory.Reformulated.B.ThetaInvolution.conjBy h r) = UpperTheory.Reformulated.B.ThetaInvolution.conjBy h'⁻¹ r := by
  intro C D _ _ h h' r
  ext1 x
  have e1 : (UpperTheory.Reformulated.B.ThetaInvolution.ofGL (h * h')⁻¹ : UpperTheory.Reformulated.B.ThetaInvolution.GG 3 C) =
      (UpperTheory.Reformulated.B.ThetaInvolution.ofGL h * UpperTheory.Reformulated.B.ThetaInvolution.ofGL h')⁻¹ := by rw [map_inv, map_mul]
  have e2 : (UpperTheory.Reformulated.B.ThetaInvolution.ofGL h'⁻¹ : UpperTheory.Reformulated.B.ThetaInvolution.GG 3 C) =
      (UpperTheory.Reformulated.B.ThetaInvolution.ofGL h')⁻¹ := map_inv _ _
  change MulAut.conj (UpperTheory.Reformulated.B.ThetaInvolution.ofGL (h * h')⁻¹)
      (MulAut.conj (UpperTheory.Reformulated.B.ThetaInvolution.ofGL h) (r x)) =
    MulAut.conj (UpperTheory.Reformulated.B.ThetaInvolution.ofGL h'⁻¹) (r x)
  rw [e1, e2]
  generalize (UpperTheory.Reformulated.B.ThetaInvolution.ofGL h : UpperTheory.Reformulated.B.ThetaInvolution.GG 3 C) = a
  generalize (UpperTheory.Reformulated.B.ThetaInvolution.ofGL h' : UpperTheory.Reformulated.B.ThetaInvolution.GG 3 C) = b
  generalize r x = y
  simp only [MulAut.conj_apply]
  group
end UpperTheory.Reformulated.B.ThetaInvolution
