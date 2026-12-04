-- Prove2me | solution 1 for GlobalTheory.BChain.mem_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:27:29.542062+00:00
-- url     : https://prove2.me/submissions/36a49b65-738c-4985-82aa-227895e8fca3

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChain
import Theorems.hex_3e.hex_fa.Thm_GlobalTheory_BChain_theta_xi
import Theorems.hex_fa.hex_fd.Thm_GlobalTheory_MemLoc_Model_theta_xi
import Theorems.hex_6e.hex_79.Thm_ReciprocityTheory_PGsh_Ainf_theta_xi
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open WittVector Ideal
open GlobalTheory GlobalTheory.BChain
open GlobalTheory.Sandwich GlobalTheory.QLog
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable {ε : PreTilt O p}
  (hker : RingHom.ker (fontaineTheta O p) = span {xi ε})
  (hsurj : Function.Surjective (fontaineTheta O p))
  (hnzd : ∀ y : Ainf p O, y * xi ε = 0 → y = 0)
  (hsat : ∀ a : O, (p : O) * a = 0 → a = 0)
include hker hsurj
namespace GlobalTheory.BChain
theorem _root_.solution (x : Ainf p O) :
    x ∈ span {(p : Ainf p O), xi ε} ↔ (p : O) ∣ fontaineTheta O p x := by
  constructor
  · intro hx
    obtain ⟨c, d, rfl⟩ := mem_span_pair.1 hx
    refine ⟨fontaineTheta O p c, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, theta_xi hker]
    ring
  · rintro ⟨o, ho⟩
    obtain ⟨z, rfl⟩ := hsurj o
    have h : x - p * z ∈ RingHom.ker (fontaineTheta O p) := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, ho, sub_self]
    rw [hker, mem_span_singleton'] at h
    obtain ⟨w, hw⟩ := h
    exact mem_span_pair.2 ⟨z, w, by linear_combination hw⟩
end GlobalTheory.BChain
