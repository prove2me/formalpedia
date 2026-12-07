-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BasePsi.exists_strictHenselian_absolutely_closed_local_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:39.440213+00:00
-- url     : https://prove2.me/submissions/e16d47ba-eadb-4868-af94-e1232e75b077

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_fd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurablePureAdelicFunctionStatement
import Definitions.hex_c9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleRayEqPowDegreeStatement
import Definitions.hex_23.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesVanishesLargeModuleStatement
import Definitions.hex_01.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesUniformBoundCompactStatement
import Definitions.hex_19.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCutoffContinuousCompactSupportStatement
import Definitions.hex_e0.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceCutoffContinuousCompactSupportStatement
import Definitions.hex_66.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionEnlargeFiniteSetStatement
import Definitions.hex_97.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionTranslateRayUnitsStatement
import Definitions.hex_45.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionThetaSeriesInvarianceStatement
import Definitions.hex_ff.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterSideEquidistribution
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasePsi
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.BasePsi
theorem _root_.solution (a : (AF F)ˣ) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), S ⊆ T ∧ ∀ v, v ∉ T → (a : AF F).2 v ∈ v.adicCompletionIntegers F ∧
      ((a⁻¹ : (AF F)ˣ) : AF F).2 v ∈ v.adicCompletionIntegers F := by
  have h1 : ∀ᶠ v in cofinite, (a : AF F).2 v ∈ v.adicCompletionIntegers F := (a : AF F).2.2
  have h2 : ∀ᶠ v in cofinite, ((a⁻¹ : (AF F)ˣ) : AF F).2 v ∈ v.adicCompletionIntegers F :=
    ((a⁻¹ : (AF F)ˣ) : AF F).2.2
  have h3 := h1.and h2
  rw [eventually_cofinite] at h3
  refine ⟨S ∪ h3.toFinset, Finset.subset_union_left, fun v hv => ?_⟩
  by_contra hc
  exact hv (Finset.mem_union_right _ (h3.mem_toFinset.2 hc))
end GlobalTheory.CompanionTheory.BasePsi
