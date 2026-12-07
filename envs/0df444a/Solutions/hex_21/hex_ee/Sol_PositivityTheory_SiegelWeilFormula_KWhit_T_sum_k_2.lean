-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.KWhit.T_sum_k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:44:26.325466+00:00
-- url     : https://prove2.me/submissions/fd0faf72-2967-4f66-883b-4d3a51068938

import Definitions.hex_1d.hex_d7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_PureGenSubFock
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_07.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKwhitCut
import Definitions.hex_1a.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKwhitPure
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ) {k : ℕ} (c : Fin k → ℂ) (Φs : Fin k → d.Fn) :
    d.T (∑ i, c i • Φs i) = ∑ i, c i • d.T (Φs i) := by 
  funext X
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  classical
  have hmain : ∀ s : Finset (Fin k),
      d.T (∑ i ∈ s, c i • Φs i) X = ∑ i ∈ s, c i * d.T (Φs i) X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : d.dd.rho d.B.ψ (X * (incM F d.b.1.toCols₂)ᵀ) 0 = 0 := by
        funext q; simp [Darboux.rho, schr]
      simp [SD_k.T, h0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      have hadd : d.dd.rho d.B.ψ (X * (incM F d.b.1.toCols₂)ᵀ) (c a • Φs a + ∑ i ∈ s, c i • Φs i) =
          c a • d.dd.rho d.B.ψ (X * (incM F d.b.1.toCols₂)ᵀ) (Φs a) +
          d.dd.rho d.B.ψ (X * (incM F d.b.1.toCols₂)ᵀ) (∑ i ∈ s, c i • Φs i) := by
        funext q; simp [Darboux.rho, schr, mul_add]; ring
      simp [SD_k.T, hadd]
  exact hmain Finset.univ
