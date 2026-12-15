-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P53.direct_reconciliation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:37:42.818235+00:00
-- url     : https://prove2.me/submissions/889b1c58-5743-4f71-b32a-973db3510522
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53
import Theorems.hex_8e.hex_dc.Thm_QAlgorithms_Papers_Independent_Intake100_P53_productDR_density
import Theorems.hex_3c.hex_db.Thm_QAlgorithms_Papers_Independent_Intake100_P53_direct_reconciliation_core

noncomputable section

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39
open QAlgorithms.Papers.Independent.Intake100.P53

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem solution (M : BinaryProductModel) :
    (∀ i, QAlgorithms.IsDensityMatrix (productDR M i)) ∧
    (∃ U : Matrix.unitaryGroup (Bool × Bool) ℂ,
      productDR M false = (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        productDR M true * (U : Matrix (Bool × Bool) (Bool × Bool) ℂ).conjTranspose) ∧
    (∀ i, (productDR M i).charpoly = Polynomial.X ^ 2 *
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (conditionalSpectrum M.q M.e k : ℂ))) ∧
    QAlgorithms.vnEntropy (productDR M false) = QAlgorithms.vnEntropy (productDR M true) ∧
    QAlgorithms.vnEntropy (productDR M false) =
      -(∑ k : Fin 2, conditionalSpectrum M.q M.e k * Real.logb 2 (conditionalSpectrum M.q M.e k)) ∧
    productHolevoDR M = QAlgorithms.vnEntropy (productMixture M) -
      QAlgorithms.vnEntropy (productDR M false) := by
  have hdensity : ∀ i, QAlgorithms.IsDensityMatrix (productDR M i) := productDR_density M
  obtain ⟨hunit, hchar, heq, hent, hholevo⟩ := direct_reconciliation_core M
  exact ⟨hdensity, hunit, hchar, heq, hent, hholevo⟩

end
