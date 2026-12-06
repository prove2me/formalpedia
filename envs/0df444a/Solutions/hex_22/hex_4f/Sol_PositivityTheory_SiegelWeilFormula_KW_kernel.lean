-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KW.kernel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:11:48.895569+00:00
-- url     : https://prove2.me/submissions/a8008058-15d8-48ee-a025-26195c37cee3

import Definitions.hex_c9.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_IsLocOpOfOk
import Definitions.hex_5e.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ContinuousLoc
import Definitions.hex_07.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFourierTransformMatrixStatement
import Definitions.hex_f7.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_PsiZeroGram
import Theorems.hex_0b.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_KW_cw_gram
import Theorems.hex_07.hex_6b.Thm_PositivityTheory_SiegelWeilFormula_KW_cw_insL
import Theorems.hex_13.hex_6f.Thm_PositivityTheory_SiegelWeilFormula_KW_cw_loc
import Theorems.hex_4f.hex_b6.Thm_PositivityTheory_SiegelWeilFormula_KW_frJ
import Theorems.hex_30.hex_03.Thm_PositivityTheory_SiegelWeilFormula_KW_insL_supp
import Theorems.hex_5a.hex_94.Thm_PositivityTheory_SiegelWeilFormula_KW_psi_at_w

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {d : SD σ} (R : RD d) (w : InfinitePlace F) (ε : ℤˣ) (X : Mx F E d.m d.n) (u : Fin d.m → Fin d.n → ℂ) :
    d.B.ψ (((ε : ℤ) : AF F) * d.tt (d.gram X (insL R w u))) =
      Complex.exp (2 * Real.pi * Complex.I * (((-2 * ((ε : ℤ) : ℂ) * ((R.sg w : ℤ) : ℂ) / R.ζ) *
        Matrix.trace ((Matrix.of (R.loc w X))ᴴ * Matrix.of u)).re : ℂ)) := by
  have hM1 : ∀ w', w' ≠ w → d.cw w' (d.gram X (insL R w u)) = 0 := by
    intro w' hw
    rw [cw_gram, (insL_supp R w u).1 w' hw, Matrix.map_zero _ (star_zero _), Matrix.mul_zero]
  have hM2 : finOne F • d.gram X (insL R w u) = 0 := by
    unfold SD.gram
    rw [← Matrix.mul_smul]
    have : finOne F • (insL R w u).map (cA σ) = (finOne F • insL R w u).map (cA σ) := by
      ext i j
      simp [map_smul]
    rw [this, (insL_supp R w u).2]
    simp
  have e1 : d.cw w (d.gram X (insL R w u)) =
      (R.ζ⁻¹ * ((R.sg w : ℤ) : ℂ)) • ((Matrix.of (R.loc w X))ᴴ * Matrix.of u) := by
    rw [cw_gram, cw_loc R w X, cw_insL, Matrix.transpose_mul]
    have h3 : ((R.fr w).1 * (Matrix.of u).map star).map star = (R.fr w).1.map star * Matrix.of u := by
      ext i j
      simp [Matrix.mul_apply]
    have h4 : ((Matrix.of (R.loc w X)).map star)ᵀ = (Matrix.of (R.loc w X))ᴴ := rfl
    rw [h3, h4]
    calc (Matrix.of (R.loc w X))ᴴ * (R.fr w).1ᵀ * d.A.J.map (d.B.emb w).1 * ((R.fr w).1.map star * Matrix.of u)
        = (Matrix.of (R.loc w X))ᴴ * ((R.fr w).1ᵀ * d.A.J.map (d.B.emb w).1 * (R.fr w).1.map star) * Matrix.of u := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [frJ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [psi_at_w d w ε _ hM1 hM2, e1, Matrix.trace_smul, smul_eq_mul]
  congr 1
  have e2 : -2 * ((ε : ℤ) : ℂ) * ((R.sg w : ℤ) : ℂ) / R.ζ * Matrix.trace ((Matrix.of (R.loc w X))ᴴ * Matrix.of u) =
      ((-2 : ℝ) : ℂ) * (((ε : ℤ) : ℂ) * (R.ζ⁻¹ * ((R.sg w : ℤ) : ℂ) *
        Matrix.trace ((Matrix.of (R.loc w X))ᴴ * Matrix.of u))) := by
    push_cast
    ring
  rw [e2, Complex.re_ofReal_mul]
  push_cast
  ring
