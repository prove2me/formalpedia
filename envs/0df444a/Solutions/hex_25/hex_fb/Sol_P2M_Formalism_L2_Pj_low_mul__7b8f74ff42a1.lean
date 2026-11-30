-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_low_mul__7b8f74ff42a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:08:49.678915+00:00
-- url     : https://prove2.me/submissions/133ff3e0-3eef-4bfc-af6a-c97710bfd190

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {Λ : Type*} [CommRing Λ] {σ : Type*} [DecidableEq σ] (hd : (σ →₀ ℕ) → Λ →+ Λ)
variable {hd}
namespace Formalism.L2.Pj
theorem _root_.solution (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z) (I : Ideal Λ)
    {n m : ℕ} {z z' : Λ} (hz : ∀ β, hd β z ∈ I ^ (n - Finsupp.degree β))
    (hz' : ∀ β, hd β z' ∈ I ^ (m - Finsupp.degree β)) (β : σ →₀ ℕ) :
    hd β (z * z') ∈ I ^ (n + m - Finsupp.degree β) := by
  rw [hdm]
  refine Ideal.sum_mem _ fun q hq => ?_
  have h12 := mem_antidiagonal.1 hq
  have h := Ideal.mul_mem_mul (hz q.1) (hz' q.2)
  rw [← pow_add] at h
  refine Ideal.pow_le_pow_right ?_ h
  rw [← h12, map_add]
  omega
end Formalism.L2.Pj
