-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow__c929c6106285
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:53.728479+00:00
-- url     : https://prove2.me/submissions/08db7eba-ff7f-45e8-a7ab-3b6f932e65dc

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Theorems.hex_89.hex_f2.Thm_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace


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
namespace GlobalTheory.CompanionTheory.LocalParam
theorem _root_.solution {n : ℕ} (f f' : Module.End ℂ (Fin n → ℂ))
    (h : ∀ j : ℕ, 0 < j → LinearMap.trace ℂ _ (f ^ j) = LinearMap.trace ℂ _ (f' ^ j)) :
    f.charpoly = f'.charpoly := by
  obtain ⟨M, rfl⟩ : ∃ M, Matrix.toLin' M = f := ⟨_, Matrix.toLin'_toMatrix' f⟩
  obtain ⟨M', rfl⟩ : ∃ M, Matrix.toLin' M = f' := ⟨_, Matrix.toLin'_toMatrix' f'⟩
  rw [Matrix.charpoly_toLin', Matrix.charpoly_toLin']
  refine charpoly_eq_of_trace_pow M M' fun j hj => ?_
  have := h j hj
  rwa [← Matrix.toLin'_pow, ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq] at this
end GlobalTheory.CompanionTheory.LocalParam
