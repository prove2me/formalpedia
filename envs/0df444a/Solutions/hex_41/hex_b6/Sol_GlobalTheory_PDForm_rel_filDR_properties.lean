-- Prove2me | solution 1 for GlobalTheory.PDForm.rel_filDR_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:18:38.450402+00:00
-- url     : https://prove2.me/submissions/e1cabc21-d9d6-4d57-8f3c-c67362ee11e6

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_59.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas
import Theorems.hex_e4.hex_f9.Thm_GlobalTheory_PDForm_sup_mul_mem
import Theorems.hex_7d.hex_2d.Thm_GlobalTheory_PDForm_sup_map_mem
import Theorems.hex_08.hex_17.Thm_P2M_GlobalTheory_PDForm_fil_anti__2273b51a8507
import Theorems.hex_35.hex_8b.Thm_GlobalTheory_PDForm_rel_mul_mem
import Theorems.hex_88.hex_50.Thm_GlobalTheory_PDForm_sgn_mem_rel
import Theorems.hex_eb.hex_05.Thm_GlobalTheory_PDForm_filSpan_mul_mem
import Theorems.hex_7e.hex_37.Thm_GlobalTheory_PDForm_filSpan_sgn_mem
import Theorems.hex_9c.hex_f0.Thm_GlobalTheory_PDForm_filSpan_smul_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_06.hex_70.Thm_GlobalTheory_PDA_fil_zero_eq_top
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
theorem _root_.solution :
    (∀ x ∈ rel R δ, ∀ y, x * y ∈ rel R δ) ∧ (∀ x ∈ rel R δ, sgn x ∈ rel R δ) ∧
    (∀ n, ∀ x ∈ filDR R δ n, ∀ y, x * y ∈ filDR R δ n) ∧ (∀ n, ∀ x ∈ filDR R δ n, sgn x ∈ filDR R δ n) ∧
    filDR R δ 0 = ⊤ ∧ (∀ m n, m ≤ n → filDR R δ n ≤ filDR R δ m) ∧
    ∀ m n, ∀ b ∈ fil δ m, ∀ x ∈ filDR R δ n, b • x ∈ filDR R δ (m + n) := by
  refine ⟨fun x hx y ↦ rel_mul_mem R δ hx y, fun x hx ↦ sgn_mem_rel R δ hx, fun n x hx y ↦ ?_, fun n x hx ↦ ?_,
    ?_, fun m n h ↦ ?_, fun m n b hb x hx ↦ ?_⟩
  · exact sup_mul_mem (fun x hx y ↦ filSpan_mul_mem R δ n hx y) (fun x hx y ↦ rel_mul_mem R δ hx y) hx y
  · exact sup_map_mem (sgn : DR R B →ₐ[B] DR R B).toRingHom (fun x hx ↦ filSpan_sgn_mem R δ n hx)
      (fun x hx ↦ sgn_mem_rel R δ hx) hx
  · refine (Ideal.eq_top_iff_one _).2 (Ideal.mem_sup_left (Ideal.subset_span ⟨1, ?_, map_one _⟩))
    rw [fil_zero_eq_top]; trivial
  · exact sup_le_sup_right (Ideal.span_mono (Set.image_mono (fil_anti' δ h))) _
  · obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
    rw [smul_add]
    refine add_mem (Ideal.mem_sup_left (filSpan_smul_mem R δ m n hb ha)) (Ideal.mem_sup_right ?_)
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hc
end GlobalTheory.PDForm
