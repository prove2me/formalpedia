-- Prove2me | solution 2 for GroundTheory.Automorphic.GJStandardL.integrable_finHaar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:33.527231+00:00
-- url     : https://prove2.me/submissions/e657439c-5199-4615-b13c-e5fc677f51da

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution {B : AdelicGLn.FiniteAdelicGL K n → ℂ}
    (Φ : (Πʳ v : HeightOneSpectrum (𝓞 K),
      [GL (Fin n) (v.adicCompletion K), (integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K)))]) → ℂ)
    (hB : ∀ y, B y = Φ (AdelicGLn.finiteRestrictedEquiv K n y)) :
    Integrable B Measure.haar ↔ Integrable Φ (finHaar K n) := by
  set me := (AdelicGLn.finiteRestrictedEquiv K n).toHomeomorph.toMeasurableEquiv
  rw [finHaar, show (Measure.haar : Measure (AdelicGLn.FiniteAdelicGL K n)).map
    (AdelicGLn.finiteRestrictedEquiv K n) = (Measure.haar : Measure (AdelicGLn.FiniteAdelicGL K n)).map me from rfl,
    integrable_map_equiv me Φ]
  have : B = Φ ∘ me := funext hB
  rw [this]
end GroundTheory.Automorphic.GJStandardL
