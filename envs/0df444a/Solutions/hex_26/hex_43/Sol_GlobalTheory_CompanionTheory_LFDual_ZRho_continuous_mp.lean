-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFDual.ZRho.continuous_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:45.156894+00:00
-- url     : https://prove2.me/submissions/433b8d7b-79c2-4563-974f-064be99e7990

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_8a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFinitePlaneMeasure
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Theorems.hex_7f.hex_aa.Thm_GroundTheory_LocalField_continuous_modulus
import Theorems.hex_9e.hex_d3.Thm_GroundTheory_LocalField_modulus_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel
open Ad3 Ad3.LFS GlobalTheory.CompanionTheory.LFDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFDual GlobalTheory.CompanionTheory.LFDual.ZRho
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LFDual.ZRho
theorem _root_.solution (z : ℂ) : Continuous fun τ : Fˣ => mp τ z := by
  have hm : Continuous fun τ : Fˣ => (((modulus (τ : F) : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp
      (NNReal.continuous_coe.comp (continuous_modulus.comp Units.continuous_val))
  exact hm.cpow continuous_const fun τ =>
    Complex.ofReal_mem_slitPlane.2 (by exact_mod_cast modulus_pos τ.ne_zero)
end GlobalTheory.CompanionTheory.LFDual.ZRho
