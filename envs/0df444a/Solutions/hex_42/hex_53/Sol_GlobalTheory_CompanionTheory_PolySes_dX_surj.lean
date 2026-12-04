-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.dX_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:50.405813+00:00
-- url     : https://prove2.me/submissions/c4e99534-f8a9-43a7-ae13-e741f05cdc9e

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Theorems.hex_58.hex_0e.Thm_GlobalTheory_CompanionTheory_PolySes_dX_eq
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable (Q : Poly Φ) {a b : ℤ → IdF Φ.A} {r : ℤ}
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution (h₁ : Q.Crit a r) (h₂ : Q.Crit a (r - 1)) (h₃ : Q.Crit b r) (h₄ : Q.Crit b (r - 1)) (T : C) :
    Function.Surjective (dX Q h₁ h₂ h₃ h₄ T) := by
  intro z
  obtain ⟨c', hm, hz⟩ := exists_rep Q _ _ z
  have inj : Function.Injective (· + 1 : ℕ → ℕ) := add_left_injective 1
  let c : ℕ →₀ Φ.A.obj T := Finsupp.mapDomain (· + 1) c'
  have hs : sh c = c' := by
    ext k
    exact Finsupp.mapDomain_apply inj c' k
  have hc : ev Q T c ∈ (a r).S (Q.P T) := by
    refine (h₁ T c).2 fun k => ?_
    cases k with
    | zero =>
      have : c 0 = 0 := Finsupp.mapDomain_notin_range _ _ (by simp)
      rw [this]
      exact Ideal.zero_mem _
    | succ k =>
      have e : r - ((k + 1 : ℕ) : ℤ) = r - 1 - (k : ℤ) := by push_cast; ring
      rw [e]
      have : c (k + 1) = c' k := Finsupp.mapDomain_apply inj c' k
      rw [this]
      exact (h₂ T c').1 hm k
  exact ⟨⟨_, Ideal.mem_map_of_mem _ hc⟩, dX_eq Q h₁ h₂ h₃ h₄ _ z c rfl (by rw [hs, hz])⟩
end GlobalTheory.CompanionTheory.PolySes
