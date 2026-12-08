-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalModule.det_mulVecA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:34.055327+00:00
-- url     : https://prove2.me/submissions/38f07b33-ce21-4501-911c-573425a11252

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_10.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarImageGLScaling
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_6f.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTwistColumns_TwistFactorAt_norm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalModule
open IsDedekindDomain NumberField
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
local notation "Rv" => HeckeCharacterZeroLocus.SiegelWeilU.Fv F v
local notation "Av" => (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)
namespace GlobalTheory.CompanionTheory.LocalModule
theorem _root_.solution (g : GL (Fin n) Av) :
    LinearMap.det (((mulVecA v g).restrictScalars Rv : (Fin n → Av) ≃ₗ[Rv] (Fin n → Av)) :
      (Fin n → Av) →ₗ[Rv] (Fin n → Av)) = Algebra.norm Rv (g.1.det) := by
  have h := LinearMap.det_restrictScalars (R := Rv) (S := Av)
    (f := ((mulVecA v g : (Fin n → Av) ≃ₗ[Av] (Fin n → Av)) : (Fin n → Av) →ₗ[Av] (Fin n → Av)))
  have e : ((mulVecA v g : (Fin n → Av) ≃ₗ[Av] (Fin n → Av)) : (Fin n → Av) →ₗ[Av] (Fin n → Av)) =
      Matrix.toLin' g.1 := rfl
  rw [e, LinearMap.det_toLin'] at h
  exact h
end GlobalTheory.CompanionTheory.LocalModule
