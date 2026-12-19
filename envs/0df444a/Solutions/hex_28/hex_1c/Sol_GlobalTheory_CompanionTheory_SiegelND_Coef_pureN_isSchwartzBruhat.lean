-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Coef.pureN_isSchwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T06:37:45.876955+00:00
-- url     : https://prove2.me/submissions/60a76e3e-b649-439e-9a5e-e3ba7e14a795

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_57.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizableSiegelWeilFiniteSet
import Definitions.hex_c4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizableSchwartzOrbitalIntegral
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_3c.hex_98.Thm_GlobalTheory_CompanionTheory_WhitFree_PureTuple_isClosed_boxF
import Theorems.hex_2b.hex_86.Thm_GlobalTheory_CompanionTheory_WhitFree_PureTuple_isCompact_boxF
import Theorems.hex_ee.hex_35.Thm_GlobalTheory_CompanionTheory_WhitFree_PureTuple_isOpen_boxF
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_Published_SiegelOneVector_isSchwartzBruhat_of_prod
import Theorems.hex_ef.hex_a9.Thm_GlobalTheory_SplitWeil_HasConductor_isLocallyConstant
import Theorems.hex_cd.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isClosed_boxF_3a248f42fd4c
import Theorems.hex_ce.hex_47.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isCompact_boxF_2d813b79d92b
import Theorems.hex_bc.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isOpen_boxF_3ee1cf0b4b58
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
namespace GlobalTheory.CompanionTheory.SiegelND.Coef
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (n : ℕ), 2 * n < M → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (S : Finset (HeightOneSpectrum (𝓞 F))) (φ : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ) (A : (∀ v : HeightOneSpectrum (𝓞 F), Set (Fin n → Fin M → Fv F v ⊗[F] E))), IsSchwartzArch φ → (∀ v, IsCompact (A v) ∧ IsOpen (A v)) → (∀ v, v ∉ S → A v = latV b v) → IsSchwartzBruhat (pureN φ A) := by
  intro F E _ _ _ _ _ σ _ M J _ n _ d b S φ A hφ hA hS
  have hc : IsCompact (boxFN A) := GlobalTheory.CompanionTheory.WhitFree.PureTuple.isCompact_boxF b S A (fun v => (hA v).1) hS
  have hcl : IsClosed (boxFN A) := GlobalTheory.CompanionTheory.WhitFree.PureTuple.isClosed_boxF b A fun v => (hA v).1
  have ho : IsOpen (boxFN A) := GlobalTheory.CompanionTheory.WhitFree.PureTuple.isOpen_boxF b S A (fun v => (hA v).2) hS
  refine isSchwartzBruhat_of_prod hφ (Φf := (boxFN A).indicator fun _ => (1 : ℂ)) ⟨?_, ?_⟩ fun _ => rfl
  · exact (LocallyConstant.indicator (LocallyConstant.const _ (1 : ℂ)) ⟨hcl, ho⟩).isLocallyConstant
  · exact HasCompactSupport.intro' hc hcl fun Y hY => Set.indicator_of_notMem hY _
end GlobalTheory.CompanionTheory.SiegelND.Coef
