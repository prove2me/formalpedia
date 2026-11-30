-- Prove2me | solution 1 for GlobalTheory.RingFacts.exists_lin_mul_of_ev_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:51:13.979268+00:00
-- url     : https://prove2.me/submissions/984f249d-6b53-4c20-9c9a-9e5254b21147

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_50.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsStructure
import Theorems.hex_6d.hex_b8.Thm_GlobalTheory_RingFacts_lin_eq
import Theorems.hex_29.hex_d4.Thm_GlobalTheory_RingFacts_ev_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.RingFacts
variable {O : Type} [CommRing O] {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.RingFacts
theorem _root_.solution (a : S → O) (τ : S) (r : RS a) (hr : ev a τ r = 0) :
    ∃ r', r = lin a τ * r' := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  rw [ev_mk] at hr
  obtain ⟨h, hh⟩ := (Polynomial.dvd_iff_isRoot).2 hr
  exact ⟨AdjoinRoot.mk _ h, by rw [hh, map_mul, lin_eq]⟩
end GlobalTheory.RingFacts
