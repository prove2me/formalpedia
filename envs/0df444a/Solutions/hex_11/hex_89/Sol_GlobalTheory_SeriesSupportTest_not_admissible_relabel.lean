-- Prove2me | solution 1 for GlobalTheory.SeriesSupportTest.not_admissible_relabel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:00.109631+00:00
-- url     : https://prove2.me/submissions/8784c59f-e2b2-4926-bca4-757fd4a1a6d1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
import Theorems.hex_d5.hex_13.Thm_GlobalTheory_SeriesSupportTest_exists_onMt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesSupportTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial
namespace GlobalTheory.SeriesSupportTest
theorem _root_.solution (D : D7) (P : Relabel D) (h : adm3 D) (μ j) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (σ : D.ntypes.Par) (F) (hF : F ∈ D.ntypes.MtPar μ j σ) (h0 : F ≠ 0) (k : Fin 2) (v : D.nd.PlG k)
    (hm : P.π k (D.ntypes.labPar k σ v) ≠ D.ntypes.labPar k σ v) :
    (rel D P).what₂ = D.what₂ ∧ (rel D P).ntypes.e0 = D.ntypes.e0 ∧ ¬ adm3 (rel D P) := by
  refine ⟨rfl, relabel_types_e0 D P, fun hr => hm ?_⟩
  obtain ⟨f0, hf0⟩ := exists_onMt D μ j k v F h0
  have hL : f0 = D.ntypes.labPar k σ v := h.2.1 μ j h1 h2 σ k v f0 F hF hf0
  subst hL
  have hne : D.ntypes.onMt μ j (atPlace D k v (D.ntypes.eSer k
      (P.π k ((P.π k).symm (D.ntypes.labPar k σ v))))) F ≠ 0 := by
    rwa [Equiv.apply_symm_apply]
  have e := hr.2.1 μ j h1 h2 σ k v _ F hF hne
  have e2 := congrArg (P.π k) e
  rw [Equiv.apply_symm_apply] at e2
  exact e2.symm
end GlobalTheory.SeriesSupportTest
