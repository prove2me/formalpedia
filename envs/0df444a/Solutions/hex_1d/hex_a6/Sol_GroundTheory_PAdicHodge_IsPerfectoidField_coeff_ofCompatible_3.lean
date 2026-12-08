-- Prove2me | solution 3 for GroundTheory.PAdicHodge.IsPerfectoidField.coeff_ofCompatible
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:10:31.530249+00:00
-- url     : https://prove2.me/submissions/68a7671b-fd68-4835-962d-77fc70d19724

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_37.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LeSpanSingletonOfForallMemEq
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open WittVector
open GroundTheory.PAdicHodge.IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
theorem solution (y : ℕ → 𝒪) (hy : ∀ n, y (n + 1) ^ p = y n) (n : ℕ) :
    PreTilt.coeff n (ofCompatible p y hy) = Ideal.Quotient.mk _ (y n) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold PreTilt.coeff; try unfold ofCompatible; try unfold Ideal.Quotient.mk; first | rfl | omega | ring | norm_num | simp_all | grind)
