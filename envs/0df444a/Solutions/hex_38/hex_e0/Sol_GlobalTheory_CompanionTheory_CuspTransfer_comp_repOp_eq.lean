-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspTransfer.comp_repOp_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:25:38.443476+00:00
-- url     : https://prove2.me/submissions/04ba2899-2203-4329-a270-a9c5fdbb8c52

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_47.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainSplitCentreProductStatement
import Definitions.hex_78.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSplitCentreInvariantStatement
import Definitions.hex_e8.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalRestrictMemCuspidalL2Statement
import Definitions.hex_13.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportSplitCentreFactorStatement
import Definitions.hex_a3.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalL2NormOneIsometry
import Theorems.hex_0f.hex_00.Thm_GlobalTheory_CompanionTheory_CuspTransfer_comp_repOp_eq_integrated
import Theorems.hex_6d.hex_74.Thm_GlobalTheory_CuspRep_CuspidalL2GL_Rcusp_splitCentre
import Theorems.hex_cb.hex_fa.Thm_GlobalTheory_CuspRep_CuspidalL2GL_isUnitaryRep_Rcusp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {ν : Measure (normOneGL E a)} [ν.IsHaarMeasure]
theorem solution (Φ : L2cusp μ →L[ℂ] cuspidalL2 ν)
    (hact : ∀ (x : normOneGL E a) (F : L2cusp μ), Φ (Rcusp μ (x : GA E a) F) = cuspRep ν x (Φ F))
    {f : GA E a → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (f₁ : CompactlySupportedContinuousMap (normOneGL E a) ℂ)
    (h₁ : ∀ (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] (W : GA E a → K), Continuous W →
      (∀ t g, W (splitCentre E a t * g) = W g) → ∫ g, f g • W g ∂μ = ∫ x, f₁ x • W (x : GA E a) ∂ν) :
    Φ ∘L repOp (Rcusp μ) μ f = (cuspRep ν).integrated ν (UnitaryRep.ccToL1 ν f₁) ∘L Φ := by
  exact comp_repOp_eq_integrated (isUnitaryRep_Rcusp μ) (cuspRep ν) (fun x : normOneGL E a => (x : GA E a)) Φ hact hf hfc f₁
    fun v => h₁ (cuspidalL2 ν) (fun g => Φ (Rcusp μ g v)) (Φ.continuous.comp ((isUnitaryRep_Rcusp μ).continuous_apply v))
      (fun t g => by simp only [map_mul, Rcusp_splitCentre, one_mul])
