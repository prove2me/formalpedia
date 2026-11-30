-- Prove2me | solution 1 for LateralTheory.E.TwGenNZACPf.ring_nz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:48:16.463563+00:00
-- url     : https://prove2.me/submissions/e4e27d3a-4b32-4242-b8e3-adc0f87711f8

import Definitions.hex_88.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_LCBijPf
import Definitions.hex_f5.hex_a3.Def_Development_EtaleCohomology_EtaleSheaves_TwGenNZACPf
import Theorems.hex_d3.hex_07.Thm_LateralTheory_E_TwGenNZACPf_field_nz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.TwGenNZACPf
namespace LateralTheory.E.TwGenNZACPf
theorem _root_.solution {q : ℕ} [NeZero q] (i : ℤ) {A : Type} [CommRing A] [Nontrivial A] (ζ : Prim q A) (c : ZMod q)
    (h : c.val • (Submodule.Quotient.mk (Finsupp.single ζ 1) : (Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q i A) = 0) :
    c = 0 := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field M
  apply field_nz i (ζ.map (Ideal.Quotient.mk M)) c
  have h2 := congrArg (Submodule.mapQ _ _ (Finsupp.lmapDomain (ULift.{1} (ZMod q)) (ULift.{1} (ZMod q))
    (Prim.map (Ideal.Quotient.mk M))) (twRel_le q i (Ideal.Quotient.mk M))) h
  rw [map_nsmul, map_zero, Submodule.mapQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h2
  exact h2
end LateralTheory.E.TwGenNZACPf
