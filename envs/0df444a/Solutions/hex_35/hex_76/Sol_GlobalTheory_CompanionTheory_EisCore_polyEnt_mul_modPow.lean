-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCore.polyEnt_mul_modPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:13:51.498137+00:00
-- url     : https://prove2.me/submissions/71f95a03-ce0b-4a18-98f3-8a6b4d133b2c

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
import Theorems.hex_a2.hex_a3.Thm_GlobalTheory_CompanionTheory_EisCore_modPow_differentiable
import Theorems.hex_15.hex_1d.Thm_GlobalTheory_CompanionTheory_EisCore_modPow_strip
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.EisCore
theorem _root_.solution (u : ℂ) (x : IdeleGroup k) {a : ℂ → ℂ} (ha : PolyEnt a) :
    PolyEnt fun z => u * modPow x z * a z := by
  refine ⟨((differentiable_const u).mul (modPow_differentiable x)).mul ha.1, fun b c => ?_⟩
  obtain ⟨M₁, h₁, hM₁⟩ := modPow_strip x b c
  obtain ⟨M₂, hM₂⟩ := ha.2 b c
  refine ⟨‖u‖ * M₁ * M₂, fun z hb hc => ?_⟩
  rw [norm_mul, norm_mul, mul_assoc (‖u‖ * M₁)]
  have := hM₂ z hb hc
  have := hM₁ z hb hc
  gcongr
end GlobalTheory.CompanionTheory.EisCore
