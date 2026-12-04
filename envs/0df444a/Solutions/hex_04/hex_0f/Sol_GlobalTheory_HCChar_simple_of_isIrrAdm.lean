-- Prove2me | solution 1 for GlobalTheory.HCChar.simple_of_isIrrAdm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:28:37.212778+00:00
-- url     : https://prove2.me/submissions/cfc13344-6922-45a7-ae9a-0bda208f9227

import Mathlib
import Definitions.hex_c0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClosureGKSubmoduleStatement
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteCoefficientsAnalytic
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleAdmissibleFiniteLength
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d2.hex_96.Thm_GlobalTheory_T_closure_gK_submodule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.HCChar
namespace GlobalTheory.HCChar
theorem _root_.solution : GlobalTheory.Published.KFiniteCoefficientsAnalytic → ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsIrrAdm ε π →
    (∀ Y : Submodule ℂ H, IsGKSub ε π Y → Y = ⊥ ∨ Y = kFinVec ε π) ∧ HasFiniteLength ε π := by
  intro hA n ε H _ _ _ π hπ
  have key : ∀ Y : Submodule ℂ H, IsGKSub ε π Y → Y = ⊥ ∨ Y = kFinVec ε π := fun Y hY => by
    obtain ⟨h1, h2⟩ := GlobalTheory.T.closure_gK_submodule hA n ε H π hπ.2.1 Y hY
    rcases hπ.2.2 Y.topologicalClosure Y.isClosed_topologicalClosure h1 with e | e
    · left; rw [← h2, e, bot_inf_eq]
    · right; rw [← h2, e, top_inf_eq]
  refine ⟨key, 1, fun r Y hY hm => ?_⟩
  by_contra hr
  have hr : 1 < r := not_le.1 hr
  have a : Y ⟨0, by omega⟩ < Y ⟨1, by omega⟩ := hm (Fin.mk_lt_mk.2 (by omega))
  have b : Y ⟨1, by omega⟩ < Y ⟨2, by omega⟩ := hm (Fin.mk_lt_mk.2 (by omega))
  rcases key _ (hY ⟨1, by omega⟩) with e | e
  · exact not_lt_bot (e ▸ a)
  · rcases key _ (hY ⟨2, by omega⟩) with e' | e'
    · exact not_lt_bot (e' ▸ b)
    · exact b.ne (e.trans e'.symm)
end GlobalTheory.HCChar
