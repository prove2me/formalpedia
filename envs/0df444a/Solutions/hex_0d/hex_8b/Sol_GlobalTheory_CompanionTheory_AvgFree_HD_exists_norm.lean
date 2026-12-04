-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AvgFree.HD.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:06:48.018579+00:00
-- url     : https://prove2.me/submissions/d1a2f3d6-0216-44de-a6fc-78ce3fa58ae9

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_da.hex_33.Thm_GlobalTheory_CompanionTheory_AvgFree_sigR_sigR
import Theorems.hex_5e.hex_4e.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_fixed_eq_tmul
import Theorems.hex_3d.hex_7e.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_half_trace_tmul
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_sigR_sigR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
namespace GlobalTheory.CompanionTheory.AvgFree.HD
theorem _root_.solution [CharZero F] {σ : E →ₐ[F] E} (hinv : ∀ x, σ (σ x) = x)
    (h2 : Module.finrank F E = 2) {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ) (s : (R ⊗[F] E)ˣ) :
    ∃ r : Rˣ, (s : R ⊗[F] E) * sigR R σ (s : R ⊗[F] E) = (r : R) ⊗ₜ[F] (1 : E) := by
  have hI := HaarCoord.sigR_sigR (F := F) (E := E) R hinv
  obtain ⟨r, hr⟩ := HaarCoord.fixed_eq_tmul R hinv h2 hδ hσδ ((s : R ⊗[F] E) * sigR R σ (s : R ⊗[F] E))
    (by rw [map_mul, hI, mul_comm])
  obtain ⟨r', hr'⟩ := HaarCoord.fixed_eq_tmul R hinv h2 hδ hσδ
    (((s⁻¹ : (R ⊗[F] E)ˣ) : R ⊗[F] E) * sigR R σ ((s⁻¹ : (R ⊗[F] E)ˣ) : R ⊗[F] E))
    (by rw [map_mul, hI, mul_comm])
  have e : (r * r') ⊗ₜ[F] (1 : E) = (1 : R) ⊗ₜ[F] (1 : E) := by
    have h3 : (r ⊗ₜ[F] (1 : E)) * (r' ⊗ₜ[F] (1 : E)) = (r * r') ⊗ₜ[F] (1 : E) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [← h3, ← hr, ← hr']
    have h4 : sigR R σ (s : R ⊗[F] E) * sigR R σ ((s⁻¹ : (R ⊗[F] E)ˣ) : R ⊗[F] E) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc _ = ((s : R ⊗[F] E) * ((s⁻¹ : (R ⊗[F] E)ˣ) : R ⊗[F] E)) *
          (sigR R σ (s : R ⊗[F] E) * sigR R σ ((s⁻¹ : (R ⊗[F] E)ˣ) : R ⊗[F] E)) := by ring
      _ = _ := by rw [h4, Units.mul_inv, one_mul]; rfl
  have e2 : r * r' = 1 := by
    rw [← HaarCoord.half_trace_tmul R h2 (r * r'), e, HaarCoord.half_trace_tmul R h2]
  refine ⟨⟨r, r', e2, by rw [mul_comm]; exact e2⟩, hr⟩
end GlobalTheory.CompanionTheory.AvgFree.HD
