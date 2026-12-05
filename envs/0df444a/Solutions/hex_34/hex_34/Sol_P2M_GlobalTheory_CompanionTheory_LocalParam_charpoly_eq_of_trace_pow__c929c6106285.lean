-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow__c929c6106285
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:15:34.915307+00:00
-- url     : https://prove2.me/submissions/2d2ebd16-eaef-455e-82a0-5b24162cac88

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Theorems.hex_89.hex_f2.Thm_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam
theorem solution {n : ℕ} (f f' : Module.End ℂ (Fin n → ℂ))
    (h : ∀ j : ℕ, 0 < j → LinearMap.trace ℂ _ (f ^ j) = LinearMap.trace ℂ _ (f' ^ j)) :
    f.charpoly = f'.charpoly := by
  obtain ⟨M, rfl⟩ : ∃ M, Matrix.toLin' M = f := ⟨_, Matrix.toLin'_toMatrix' f⟩
  obtain ⟨M', rfl⟩ : ∃ M, Matrix.toLin' M = f' := ⟨_, Matrix.toLin'_toMatrix' f'⟩
  rw [Matrix.charpoly_toLin', Matrix.charpoly_toLin']
  refine charpoly_eq_of_trace_pow M M' fun j hj => ?_
  have := h j hj
  rwa [← Matrix.toLin'_pow, ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq] at this
