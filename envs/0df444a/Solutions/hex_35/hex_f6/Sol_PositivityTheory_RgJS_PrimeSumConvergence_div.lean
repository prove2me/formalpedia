-- Prove2me | solution 1 for PositivityTheory.RgJS.PrimeSumConvergence.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:08.390643+00:00
-- url     : https://prove2.me/submissions/849d7ce5-d25b-4969-8adc-9e53900d4a0c

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_96.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_PrimeNonSummability_PrimeSumConvergesAndDiverges
import Theorems.hex_e0.hex_1d.Thm_PositivityTheory_RgJS_PrimeSumConvergence_not_summable_all
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.PrimeSumConvergence
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.RgJS.PrimeSumConvergence
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 E))) : ¬ Summable fun w : Off E S => (nq w : ℝ)⁻¹ := by
  intro h
  apply not_summable_all (E := E)
  have h' : Summable fun w : {w : HeightOneSpectrum (𝓞 E) // w ∉ (S : Set (HeightOneSpectrum (𝓞 E)))} =>
      (Ideal.absNorm w.1.asIdeal : ℝ)⁻¹ := h
  have hf : Summable fun w : (S : Set (HeightOneSpectrum (𝓞 E))) => (Ideal.absNorm w.1.asIdeal : ℝ)⁻¹ :=
    S.finite_toSet.summable (fun w : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm w.asIdeal : ℝ)⁻¹)
  exact (summable_subtype_and_compl (f := fun w : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm w.asIdeal : ℝ)⁻¹)
    (s := (S : Set (HeightOneSpectrum (𝓞 E))))).1 ⟨hf, h'⟩
end PositivityTheory.RgJS.PrimeSumConvergence
