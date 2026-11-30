-- Prove2me | solution 1 for Formalism.L2.G.Pend.sum_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:22:06.812682+00:00
-- url     : https://prove2.me/submissions/505825f3-8ebc-4db3-ae2e-cfdb304c0756

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
variable {Γ A K : Type} [Group Γ] [Field K] [CharZero K] (sm : Γ → A → A)
  (h1 : ∀ a, sm 1 a = a) (hm : ∀ γ γ' a, sm (γ * γ') a = sm γ (sm γ' a))
namespace Formalism.L2.G.Pend
theorem _root_.solution (S : A → Prop) (Rp : Finset A) (hex : ∀ a, S a → ∃! a0, a0 ∈ Rp ∧ ∃ γ, a = sm γ a0) (B : Finset A)
    (hB : ∀ b ∈ B, S b) (f : A → K) :
    ∑ b ∈ B, f b = ∑ b0 ∈ Rp, ∑ b ∈ B.filter (fun b => ∃ γ, b = sm γ b0), f b := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  obtain ⟨a0, ⟨h0, hγ⟩, huniq⟩ := hex b (hB b hb)
  rw [Finset.sum_eq_single a0]
  · rw [if_pos hγ]
  · intro c hc hne
    rw [if_neg]
    intro h
    exact hne (huniq c ⟨hc, h⟩)
  · intro h
    exact absurd h0 h
end Formalism.L2.G.Pend
