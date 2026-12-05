-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Afc.cong_nCond
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:55:46.582363+00:00
-- url     : https://prove2.me/submissions/2f0493a0-66ae-41e6-a517-e921ea242057

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_22.hex_79.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_MemRatVIff
import Definitions.hex_1b.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_UnipotentLeDiagonalStabiliser
import Definitions.hex_59.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ExistsGlCol
import Theorems.hex_83.hex_ca.Thm_GlobalTheory_EisBL_DoubledUnipotentRadical_cA_cA
import Theorems.hex_b4.hex_12.Thm_PositivityTheory_SiegelWeilFormula_Afc_mapc_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (hσ : ∀ a, σ (σ a) = a) {n : ℕ} {ε : ℤˣ} (P β : Matrix (Fin n) (Fin n) (AE F E))
    (hβ : β ∈ nCond σ n ε) : (P.map (cA σ))ᵀ * β * P ∈ nCond σ n ε := by
  have hβ' : βᵀ = -((((ε : ℤ) : AE F E)) • β.map (cA σ)) := hβ
  have hcc : ∀ z, cA σ (cA σ z) = z := GlobalTheory.EisBL.DoubledUnipotentRadical.cA_cA σ hσ
  have hPP : (P.map (cA σ)).map (cA σ) = P := by ext i j; simp [hcc]
  show ((P.map (cA σ))ᵀ * β * P)ᵀ = -((((ε : ℤ) : AE F E)) • ((P.map (cA σ))ᵀ * β * P).map (cA σ))
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hβ', mapc_mul, mapc_mul,
    Matrix.transpose_map, hPP]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
