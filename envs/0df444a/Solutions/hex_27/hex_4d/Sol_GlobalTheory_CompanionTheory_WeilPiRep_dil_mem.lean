-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilPiRep.dil_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:15.661257+00:00
-- url     : https://prove2.me/submissions/a534965d-8153-4796-8d5f-73755fea0a44

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_5b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NsgDivNorm
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_47.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesisStatement
import Definitions.hex_2d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesis
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPiRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.WeilPiRep
theorem _root_.solution {c : Eˣ →* ℂˣ} {Φ : E → ℂ} (hΦ : Φ ∈ SBc F E c) (t : Eˣ) :
    (fun y => Φ (y * (t : E))) ∈ SBc F E c := by
  refine ⟨hΦ.1.comp_continuous (continuous_mul_const _),
    hΦ.2.1.comp_homeomorph (Homeomorph.mulRight₀ (t : E) t.ne_zero), fun u hu x => ?_⟩
  show Φ (x * (u : E) * (t : E)) = _ * Φ (x * (t : E))
  rw [mul_right_comm, hΦ.2.2 u hu]
end GlobalTheory.CompanionTheory.WeilPiRep
