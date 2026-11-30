-- Prove2me | solution 1 for LateralTheory.E.GenPf.ring_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:46:35.620437+00:00
-- url     : https://prove2.me/submissions/1c8092ef-6d1b-4b7a-a71e-1ed7e3cc19c5

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_c7.hex_a0.Thm_LateralTheory_E_GenPf_field_ann

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
theorem _root_.solution {q : ℕ} (j : ℤ) {A : Type} [CommRing A] [Nontrivial A] (ζ : Prim q A) (c : ULift.{1} (ZMod q))
    (h : Finsupp.single ζ c ∈ twRel q j A) : c = 0 := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  letI := Ideal.Quotient.field M
  have := twRel_le q j (Ideal.Quotient.mk M) h
  rw [Submodule.mem_comap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at this
  exact field_ann j _ c this
end LateralTheory.E.GenPf
