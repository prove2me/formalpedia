-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.PfHerm.Amat_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:29.435709+00:00
-- url     : https://prove2.me/submissions/23e722f9-570e-460f-b446-865d13665623

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_e1.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatrixEulerProduct
import Theorems.hex_18.hex_b0.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_Lmap_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PfHerm
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R]
variable {d n : ℕ}
namespace GlobalTheory.CompanionTheory.SW.PfHerm
theorem _root_.solution [CharZero F] {σ : E →ₐ[F] E} (hinv : ∀ x, σ (σ x) = x)
    (h2 : Module.finrank F E = 2) {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ)
    (b : Module.Basis (Fin d) F E) {g : Matrix (Fin n) (Fin n) E} (hg : g.det ≠ 0) :
    (Amat σ b g).det ≠ 0 := by
  have hgg : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg)
  have : Amat σ b g * Amat σ b g⁻¹ = 1 := by
    rw [Amat, Amat, ← LinearMap.toMatrix'_comp]
    have : Lmap F σ b g ∘ₗ Lmap F σ b g⁻¹ = LinearMap.id :=
       LinearMap.ext fun x => Lmap_inv F hinv h2 hδ hσδ b hgg x
    rw [this, LinearMap.toMatrix'_id]
  exact (Matrix.isUnit_det_of_right_inverse this).ne_zero
end GlobalTheory.CompanionTheory.SW.PfHerm
