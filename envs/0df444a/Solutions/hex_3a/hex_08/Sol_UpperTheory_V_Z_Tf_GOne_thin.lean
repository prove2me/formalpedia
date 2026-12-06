-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.GOne.thin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:48:04.922719+00:00
-- url     : https://prove2.me/submissions/822f34b2-6d6f-460b-bfb5-a74bb482e6d7

import Definitions.hex_ff.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_SecondFromFirstStatement
import Definitions.hex_eb.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin
import Definitions.hex_96.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_PrimeNonSummability_PrimeSumConvergesAndDiverges
import Definitions.hex_2f.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_Thin
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_e0.hex_1d.Thm_PositivityTheory_RgJS_PrimeSumConvergence_not_summable_all
import Theorems.hex_b7.hex_1c.Thm_PositivityTheory_Rg_BcB_Desc_inertThin_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F UpperTheory.V.Z.Tf.GOne
namespace UpperTheory.V.Z.Tf.GOne
theorem _root_.solution :
    Thin := by
  intro E _ _ _
  have hs : Summable fun w : {w : HeightOneSpectrum (𝓞 E) // ¬ IsSplitAt w} =>
      ((Ideal.absNorm w.1.asIdeal : ℕ) : ℝ)⁻¹ := PositivityTheory.Rg.BcB.Desc.inertThin_holds E
  refine ⟨hs, fun hfin => ?_⟩
  apply PositivityTheory.RgJS.PrimeSumConvergence.not_summable_all (E := E)
  have hf : Summable fun w : {w : HeightOneSpectrum (𝓞 E) | IsSplitAt w} =>
      ((Ideal.absNorm w.1.asIdeal : ℕ) : ℝ)⁻¹ :=
    hfin.summable (fun w : HeightOneSpectrum (𝓞 E) => ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹)
  exact (summable_subtype_and_compl (f := fun w : HeightOneSpectrum (𝓞 E) => ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹)
    (s := {w : HeightOneSpectrum (𝓞 E) | IsSplitAt w})).1 ⟨hf, hs⟩
end UpperTheory.V.Z.Tf.GOne
