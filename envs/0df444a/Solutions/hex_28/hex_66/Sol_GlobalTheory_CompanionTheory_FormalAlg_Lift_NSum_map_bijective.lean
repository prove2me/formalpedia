-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.NSum.map_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:47:41.808811+00:00
-- url     : https://prove2.me/submissions/5a46740a-6d73-437b-8b20-518642cb9245

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Theorems.hex_cb.hex_14.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_NSum_component_map
import Theorems.hex_65.hex_bd.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_NSum_ext_component
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GrSum.map_of



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
open DirectSum
variable {κ : Type*} {R : Type*} [CommRing R]
  {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
  {V' : ℕ → Type*} [∀ n, AddCommGroup (V' n)] [∀ n, Module R (V' n)]
open GlobalTheory.CompanionTheory.FormalAlg.Lift.NSum
variable {y : κ → ∀ n, V n →ₗ[R] V (n + 1)} (hy : NOpsCommute y)
  {y' : κ → ∀ n, V' n →ₗ[R] V' (n + 1)} (hy' : NOpsCommute y')
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift.NSum
theorem _root_.solution (φ : ∀ n, V n →ₗ[R] V' n) (hφ) (h : ∀ n, Function.Bijective (φ n)) :
    Function.Bijective (map hy hy' φ hφ) := by
  refine ⟨fun m m' e => ext_component hy fun n => (h n).1 ?_, fun m => ?_⟩
  · rw [← component_map hy hy' φ hφ, ← component_map hy hy' φ hφ, e]
  · induction m using NSum.induction with
    | h0 => exact ⟨0, map_zero _⟩
    | hof n b =>
      obtain ⟨a, rfl⟩ := (h n).2 b
      exact ⟨of hy n a, map_of hy hy' φ hφ n a⟩
    | hadd a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
end GlobalTheory.CompanionTheory.FormalAlg.Lift.NSum
