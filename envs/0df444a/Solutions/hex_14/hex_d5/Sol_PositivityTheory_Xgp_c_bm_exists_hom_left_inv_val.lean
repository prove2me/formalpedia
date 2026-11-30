-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.left_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:35:50.002149+00:00
-- url     : https://prove2.me/submissions/6327db07-92e2-4dac-bd8a-4542c838adfc

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
import Theorems.hex_8c.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minor_stepCols_eq_zero
import Theorems.hex_6c.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_exists_isValueAt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
namespace PositivityTheory.Xgp.c_bm_exists_hom
theorem _root_.solution {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) {w : (Σ k, baseIdx ι M.blk k) → ℂ}
    (hw : w ∈ mcPts (mCoordIdeal M.x)) (hG : M.GoodAt F (mCoordIdeal w)) {p : Ψ × Fin N} {k : K}
    (hp : M.blk p = some k) {f : Matrix (Fin N) (Fin N) ℂ} (bf : IsBlockDiag j f) {I : Finset (Fin N)}
    (hI : IsStepRows N j p.2 I) :
    ∑ m : ι k, valAt M.x (F.u' I ⟨k, m⟩) w * ∑ I', valAt M.x (F.u ⟨k, m⟩ I') w * minorIJ f I' (stepCols N j p.2) =
      minorIJ f I (stepCols N j p.2) := by
  let uA : (Σ k, ι k) → Finset (Fin N) → regRing M.x w := fun q I => ⟨F.u q I, exists_isValueAt hw (hG.2.1 q I).1⟩
  let vA : Finset (Fin N) → (Σ k, ι k) → regRing M.x w := fun I q => ⟨F.u' I q, exists_isValueAt hw (hG.2.1 q I).2⟩
  have rel : ∀ I', IsStepRows N j p.2 I' →
      ∑ m : ι k, valAt M.x (F.u' I ⟨k, m⟩) w * valAt M.x (F.u ⟨k, m⟩ I') w = if I = I' then 1 else 0 := fun I' hI' => by
    have e : ∑ m : ι k, vA I ⟨k, m⟩ * uA ⟨k, m⟩ I' = if I = I' then 1 else 0 := by
      apply Subtype.ext
      have := hF.2.2.1 p k hp I I' hI hI'
      split_ifs at this ⊢ <;> simpa [uA, vA] using this
    have e' := congrArg (regVal hw) e
    rw [map_sum] at e'
    simp only [map_mul] at e'
    refine e'.trans ?_
    split_ifs <;> simp
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [Finset.sum_eq_single I]
  · rw [rel I hI, if_pos rfl, one_mul]
  · intro I' _ hne
    by_cases h : IsStepRows N j p.2 I'
    · rw [rel I' h, if_neg hne.symm, zero_mul]
    · rw [minor_stepCols_eq_zero M.j_le f I' bf h, mul_zero]
  · simp
end PositivityTheory.Xgp.c_bm_exists_hom
