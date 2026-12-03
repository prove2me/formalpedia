-- Prove2me | solution 1 for GlobalTheory.TopSteps.CharBound.resBound_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:43:50.059149+00:00
-- url     : https://prove2.me/submissions/12f3033f-b30a-43fd-9ed0-0d9c2681c454

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleCocycleNegCharPowerMemCoboundariesStatement
import Definitions.hex_71.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLineAdmissibleCocyclesNotIndependentStatement
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentOfIndepMod
import Theorems.hex_e1.hex_a6.Thm_GlobalTheory_TopSteps_CharBound_bound_gen
import Theorems.hex_6b.hex_13.Thm_GlobalTheory_TopSteps_CharBound_exists_res
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers
import Theorems.hex_10.hex_13.Thm_GlobalTheory_PhiGam_Close_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CharBound
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1)
namespace GlobalTheory.TopSteps.CharBound
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P), S.Real →
    (∀ c : ℕ, 2 ≤ c → c ≤ S.D.t → S.Lem0 (S.Γ.Wchi c) → S.ResBound (S.Γ.Wchi c) 0) ∧
    (S.Lem0 (S.Γ.Wchi 1) → S.ResBound (S.Γ.Wchi 1) 1) := by
  intro l _ P S hR
  obtain ⟨hSt, -, h1, h2, h3⟩ := S.hyp
  obtain ⟨hd, -, hl⟩ := GlobalTheory.FinExtIntegers.dvr_complete S.LL
  obtain ⟨hfin, k, _, _, _, hs, hk⟩ := exists_res hl ((GlobalTheory.LocalIntegers.good_integers l S.LL).2 1)
    hSt.2.2.2.2.2
  obtain ⟨R, ι, -, F, M, hω, -, hM⟩ := hR k ⟨hs, hk⟩
  have key := bound_gen (P.PD S.K) S.emb S.D S.Γ hs hk M h1 h2 h3 hω hM hfin
  refine ⟨fun c hc hct h0 s x hx hi => ?_, fun h0 s x hx hi => ?_⟩
  · have key' := key c (fun X _ _ _ => (h0 X).2.1)
    exact (key' s x hx hi).1 hc hct
  · have key' := key 1 (fun X _ _ _ => (h0 X).2.1)
    exact (key' s x hx hi).2 rfl
end GlobalTheory.TopSteps.CharBound
