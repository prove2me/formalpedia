-- Prove2me | solution 1 for GlobalTheory.WeylFourier.psiUnr_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:57:02.560719+00:00
-- url     : https://prove2.me/submissions/72411783-c95b-4221-9128-a629138c4a7d

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocalStatement
import Definitions.hex_cd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierBijOnSchwartzBruhatFinitePlaceStatement
import Definitions.hex_f0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointsIndicatorFourierSelfUnramifiedStatement
import Definitions.hex_80.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanSchwartzTraceFourierBijectiveStatement
import Definitions.hex_fc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicPureTensorEqProductLocalStatement
import Definitions.hex_8d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPoissonSummationAnyHaarStatement
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnramifiedAwayDifferent
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_e4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementHasRationalWeilOperatorAdelicFourier
import Theorems.hex_90.hex_30.Thm_GlobalTheory_BaseGoodPlace_psiUnr_of_not_le
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_StdCharUnrF_psiUnr_of_not_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.WeylFourier
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.WeylFourier
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) : ∀ᶠ v in cofinite, PsiUnr ψ v := by
  have hne : differentIdeal ℤ (𝓞 F) ≠ 0 := by rw [Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
  refine Filter.eventually_cofinite.2 ((Ideal.finite_factors hne).subset fun v hv => ?_)
  by_contra h
  exact hv (GlobalTheory.StdCharUnrF.psiUnr_of_not_le F ψ hψ v fun hle => h (Ideal.dvd_iff_le.2 hle))
end GlobalTheory.WeylFourier
