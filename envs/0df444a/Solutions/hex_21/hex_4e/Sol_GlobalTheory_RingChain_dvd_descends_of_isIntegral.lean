-- Prove2me | solution 1 for GlobalTheory.RingChain.dvd_descends_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:45.145126+00:00
-- url     : https://prove2.me/submissions/60452127-0e23-46e1-8b18-eb19e4108ec1

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExt
import Theorems.hex_83.hex_1e.Thm_GlobalTheory_RingChain_dvd_of_map_dvd_of_isIntegral
import Theorems.hex_16.hex_72.Thm_GlobalTheory_RingChain_mem_baseOf_iff_forall_dvd
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain
namespace GlobalTheory.RingChain
theorem _root_.solution :
    ∀ (A' B : Type) [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] [CommRing B] [IsDomain B] (g : A' →+* B), Function.Injective g → g.IsIntegral → (∀ a x : A', a ≠ 0 → g a ∣ g x → a ∣ x) ∧ ∀ (h : ℕ) (a : A'), a ≠ 0 → ∀ x : Fin h → A', piMap g (Fin h) x ∈ baseOf (g a) h ↔ x ∈ baseOf a h := by
  intro A' B _ _ _ _ _ g hg hi
  refine ⟨dvd_of_map_dvd_of_isIntegral g hg hi, fun h a ha x => ?_⟩
  rw [mem_baseOf_iff_forall_dvd, mem_baseOf_iff_forall_dvd]
  exact forall_congr' fun i => ⟨dvd_of_map_dvd_of_isIntegral g hg hi a (x i) ha, fun k => map_dvd g k⟩
end GlobalTheory.RingChain
