-- Prove2me | solution 1 for GlobalTheory.Chamber.ResM.term_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:08:02.011829+00:00
-- url     : https://prove2.me/submissions/6d8799a8-cab0-4aca-b28c-d896d683263a

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolicStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormulaStatement
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantEraseStatement
import Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
import Theorems.hex_6b.hex_89.Thm_GlobalTheory_Chamber_ResM_erase_sdiff_eq
import Theorems.hex_98.hex_66.Thm_GlobalTheory_Chamber_mem_parP
import Theorems.hex_9e.hex_9c.Thm_GlobalTheory_T_gram_root_determinant_erase
import Theorems.hex_10.hex_52.Thm_GlobalTheory_T_projection_erase_root_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ResM
variable {k : ℕ}
namespace GlobalTheory.Chamber.ResM
theorem _root_.solution {𝔞 : Submodule ℝ (A0 k)} {Q : Finset (SV k)} {c : Finset (SV k) → A0 k → ℂ} (hc : IsGMFam 𝔞 c)
    {b x : A0 k} {P : Finset (SV k)} (hP : P ∈ parP 𝔞 Q) {u : SV k} (hu : u ∈ P \ Q) (hx : ⟪x, rt P u⟫_ℝ = 0) :
    term Q c b x P u = ((wallFac Q (P.erase u) x : ℝ) : ℂ) * ((‖rt P u‖ : ℝ) : ℂ) *
      (Complex.I ^ ((P.erase u \ Q).card + 1))⁻¹ * c (P.erase u) x * ((⟪rt P u, b⟫_ℝ : ℝ) : ℂ)⁻¹ := by
  obtain ⟨hPp, hPa, -⟩ := mem_parP.1 hP
  have huP := (mem_sdiff.1 hu).1
  have hF : P ∈ parF 𝔞 ∅ := mem_parF.2 ⟨hPp, hPa.le, empty_subset _⟩
  have hs : (P \ Q).erase u ⊆ P.erase u := erase_subset_erase _ sdiff_subset
  have hR := GlobalTheory.T.gram_root_determinant_erase ((P \ Q).erase u) hPp huP hs x hx
  rw [insert_erase hu, erase_sdiff_eq] at hR
  have hpr : pr P x = pr (P.erase u) x := by
    rw [GlobalTheory.T.projection_erase_root_formula hPp huP x, real_inner_comm, hx, zero_div, zero_smul, add_zero]
  have hcP : c P x = c (P.erase u) x := by
    rw [(hc P hF).2 P subset_rfl x, hpr, ← (hc P hF).2 _ (erase_subset _ _) x]
  have hcard : (P \ Q).card = (P.erase u \ Q).card + 1 := by
    rw [← card_erase_add_one hu, erase_sdiff_eq]
  have hR' := congrArg (fun t : ℝ => (t : ℂ)) hR
  simp only [wallFac] at hR' ⊢
  push_cast at hR' ⊢
  rw [term, hcP, prod_const, hcard, erase_sdiff_eq]
  linear_combination (Complex.I ^ ((P.erase u \ Q).card + 1))⁻¹ * c (P.erase u) x * ((⟪rt P u, b⟫_ℝ : ℂ))⁻¹ * hR'
end GlobalTheory.Chamber.ResM
