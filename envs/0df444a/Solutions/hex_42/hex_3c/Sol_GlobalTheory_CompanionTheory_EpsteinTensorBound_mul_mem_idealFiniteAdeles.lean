-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinTensorBound.mul_mem_idealFiniteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:38:18.327409+00:00
-- url     : https://prove2.me/submissions/90d7c374-f792-45c3-9896-e0b336d44cca

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
import Theorems.hex_1e.hex_fc.Thm_GroundTheory_Global_mem_idealFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinTensorBound
open Ad3.R GroundTheory.Automorphic.Adele2 IdeleGroup
namespace GlobalTheory.CompanionTheory.EpsteinTensorBound
theorem _root_.solution {L : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ} {x u : Af}
    (hx : x ∈ idealFiniteAdeles L) (hu : u ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) :
    x * u ∈ idealFiniteAdeles L := by
  rw [mem_idealFiniteAdeles] at hx ⊢
  intro v
  have h1 : Valued.v (u v) ≤ 1 := hu v
  calc Valued.v ((x * u) v) = Valued.v (x v) * Valued.v (u v) := map_mul _ _ _
    _ ≤ _ * 1 := mul_le_mul' (hx v) h1
    _ = _ := mul_one _
end GlobalTheory.CompanionTheory.EpsteinTensorBound
