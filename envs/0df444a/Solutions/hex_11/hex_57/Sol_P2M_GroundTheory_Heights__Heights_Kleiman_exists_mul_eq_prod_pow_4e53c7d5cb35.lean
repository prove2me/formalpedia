-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_exists_mul_eq_prod_pow_4e53c7d5cb35
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T08:41:11.598635+00:00
-- url     : https://prove2.me/submissions/2e4c4a44-a197-4dd6-8502-3741cf9ba7c6

import Mathlib
import Definitions.hex_7f.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsJoin
import Definitions.hex_c5.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefPlusAmple
import Definitions.hex_cf.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleTwistGenerated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
open scoped Pointwise
noncomputable section
universe u w
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution {J : Finset (Fin (N + 1))} {s : Poly k N} (hs : s ∈ monos J) :
    ∃ (t : Poly k N) (m d : ℕ), t.IsHomogeneous d ∧ s * t = (∏ i ∈ J, X i) ^ m := by
  classical
  induction hs using Submonoid.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    refine ⟨∏ i' ∈ J.erase i, X i', 1, ∑ _i' ∈ J.erase i, 1,
      IsHomogeneous.prod _ _ _ fun i' _ => isHomogeneous_X k i', ?_⟩
    rw [pow_one, Finset.mul_prod_erase J (fun i' => (X i' : Poly k N)) (Finset.mem_coe.mp hi)]
  | one => exact ⟨1, 0, 0, isHomogeneous_one _ _, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨t₁, m₁, d₁, ht₁, h₁⟩ := ha
    obtain ⟨t₂, m₂, d₂, ht₂, h₂⟩ := hb
    exact ⟨t₁ * t₂, m₁ + m₂, d₁ + d₂, ht₁.mul ht₂, by rw [pow_add, ← h₁, ← h₂]; ring⟩
end GroundTheory.Heights₂.Heights.Kleiman
