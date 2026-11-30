-- Prove2me | solution 1 for JHolomorphic.contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T15:11:26.741728+00:00
-- url     : https://prove2.me/submissions/2be82620-ecbf-42f6-8eeb-23e8a180f9ac

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_1e.hex_13.Thm_JHolomorphic_contDiffOn_of_isWeakJHolomorphicOn
import Theorems.hex_a0.hex_f9.Thm_JHolomorphic_HasWeakPartialsOn_of_contDiffOn
import Theorems.hex_e1.hex_c5.Thm_JHolomorphic_memLp_of_continuousOn_compact



namespace JHolomorphic

open MeasureTheory
open scoped ContDiff

theorem contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u U) (hhol : IsJHolomorphicOn J U u) (hmaps : Set.MapsTo u U O) :
    ContDiffOn ℝ ∞ u U := by
  have hfc : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU le_rfl
  have hweak : IsWeakJHolomorphicOn 3 J O U u := by
    refine ⟨hu.continuousOn, hmaps, _, _, HasWeakPartialsOn.of_contDiffOn hU hu,
      fun K hKU hK => ⟨?_, ?_, ?_⟩, ?_⟩
    · exact memLp_of_continuousOn_compact hK (hu.continuousOn.mono hKU)
    · exact memLp_of_continuousOn_compact hK ((hfc.clm_apply continuousOn_const).mono hKU)
    · exact memLp_of_continuousOn_compact hK ((hfc.clm_apply continuousOn_const).mono hKU)
    · exact ae_restrict_of_forall_mem hU.measurableSet fun z hz => (hhol z hz).2
  exact contDiffOn_of_isWeakJHolomorphicOn 3 (by norm_num) J O hJ U hU u hweak

end JHolomorphic

open JHolomorphic

open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u U) (hhol : IsJHolomorphicOn J U u) (hmaps : Set.MapsTo u U O) :
    ContDiffOn ℝ ∞ u U :=
  contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one_aux J O hJ U hU u hu hhol hmaps
