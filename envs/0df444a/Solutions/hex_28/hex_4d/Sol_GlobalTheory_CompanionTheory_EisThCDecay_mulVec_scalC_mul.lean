-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisThCDecay.mulVec_scalC_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:06:55.667475+00:00
-- url     : https://prove2.me/submissions/1855bc22-d240-478f-96e2-ef91195cc25e

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_3d.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailFurther
import Definitions.hex_d0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap nonZeroDivisors Pointwise
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
  GlobalTheory.CompanionTheory.EisRk1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisThCDecay
noncomputable section
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EisThCDecay
theorem _root_.solution (a : IdeleGroup k) (h : GL ι 𝔸[k]) (v : ι → 𝔸[k]) :
    ((scalC a * h : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ v =
      (a : 𝔸[k]) • ((h : Matrix ι ι 𝔸[k]) *ᵥ v) := by
  have h1 : ∀ x : ι → 𝔸[k], ((scalC a : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ x = (a : 𝔸[k]) • x := by
    intro x
    funext i
    have : ((scalC a : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) = Matrix.scalar ι (a : 𝔸[k]) := rfl
    rw [this, Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rfl
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, h1]
end GlobalTheory.CompanionTheory.EisThCDecay
