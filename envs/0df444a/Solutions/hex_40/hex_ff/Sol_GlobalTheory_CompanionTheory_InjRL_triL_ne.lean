-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InjRL.triL_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:38:41.418221+00:00
-- url     : https://prove2.me/submissions/1a27c0fb-8cc1-49db-8d2d-18594d04a0df

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
import Theorems.hex_a0.hex_f9.Thm_GlobalTheory_CompanionTheory_InjRL_annL_ne
import Theorems.hex_6e.hex_55.Thm_GlobalTheory_CompanionTheory_InjRL_creL_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.InjRL
theorem _root_.solution {l m k : Lt n} {x : Cq n V} {A : Finset (Lt n)} (h : creL k (annL m (annL l x)) A ≠ 0) :
    k ∈ A ∧ m ∉ A.erase k ∧ l ∉ insert m (A.erase k) ∧ x (insert l (insert m (A.erase k))) ≠ 0 :=
  let h1 := creL_ne h
  let h2 := annL_ne h1.2
  let h3 := annL_ne h2.2
  ⟨h1.1, h2.1, h3.1, h3.2⟩
end GlobalTheory.CompanionTheory.InjRL
