-- Prove2me | solution 1 for GlobalTheory.PDForm.rel_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:18:58.433408+00:00
-- url     : https://prove2.me/submissions/183c8af4-213f-43c9-8464-b8d544da9717

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_59.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas
import Theorems.hex_e5.hex_c3.Thm_GlobalTheory_PDForm_span_mul_mem
import Theorems.hex_76.hex_0d.Thm_GlobalTheory_PDForm_rel_eq_span
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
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
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable (R : Type) [CommRing R] {B : Type} [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)
namespace GlobalTheory.PDForm
theorem _root_.solution {x : DR R B} (hx : x ∈ rel R δ) (y : DR R B) : x * y ∈ rel R δ := by
  rw [rel_eq_span] at hx ⊢
  refine span_mul_mem (fun s hs y ↦ ?_) hx y
  obtain ⟨n, a, ha, rfl⟩ := hs
  rw [ι_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨n, a, ha, rfl⟩)
end GlobalTheory.PDForm
