-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.psi_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:49:54.05348+00:00
-- url     : https://prove2.me/submissions/d63e59cd-82c3-4cc7-bd99-67a196358833

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Theorems.hex_ab.hex_b0.Thm_DiscreteGroups_sglob_Stick_psi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k] [Algebra (ZMod p) k]
    {A : Type*} [CommRing A] (ζ : A) (hζ : ζ ^ p = 1) (x : k) :
    psi p k ζ hζ (x ^ p) = psi p k ζ hζ x := by
  have : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
  have : ExpChar k p := .prime Fact.out
  rw [psi_apply, psi_apply]
  have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquiv (ZMod p) k p) x
  have h2 : FiniteField.frobeniusAlgEquiv (ZMod p) k p x = x ^ p := by
    simp [FiniteField.frobeniusAlgEquiv_apply, ZMod.card]
  rw [h2] at h
  rw [h]
end DiscreteGroups.sglob.Stick
