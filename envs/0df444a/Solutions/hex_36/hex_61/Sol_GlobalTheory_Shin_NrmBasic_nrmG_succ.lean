-- Prove2me | solution 1 for GlobalTheory.Shin.NrmBasic.nrmG_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:08:28.9017+00:00
-- url     : https://prove2.me/submissions/333aad2d-457d-4b79-8ebe-e8931b4b2d79

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.NrmBasic
variable {G Γ : Type} [Group G] [Group Γ] (φ : Γ →* MulAut G) (s : Γ)
namespace GlobalTheory.Shin.NrmBasic
theorem _root_.solution (l : ℕ) (δ : G) : nrmG φ s (l + 1) δ = nrmG φ s l δ * φ (s ^ l) δ := by
  simp [nrmG, List.range_succ, List.map_append, List.prod_append]
end GlobalTheory.Shin.NrmBasic
