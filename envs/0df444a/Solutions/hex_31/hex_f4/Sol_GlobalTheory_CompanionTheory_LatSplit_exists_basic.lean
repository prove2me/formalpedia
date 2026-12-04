-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatSplit.exists_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:37:55.362789+00:00
-- url     : https://prove2.me/submissions/fb633001-9101-4d26-aace-adad43aa1e8a

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
import Theorems.hex_6e.hex_aa.Thm_GlobalTheory_CompanionTheory_LatSplit_mem_of_pow_smul_mem
import Theorems.hex_63.hex_5e.Thm_GlobalTheory_CompanionTheory_LatSplit_exists_basic_irreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatSplit
variable {O N : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup N] [Module O N]
namespace GlobalTheory.CompanionTheory.LatSplit
theorem _root_.solution (ht : ∀ (a : O) (n : N), a ≠ 0 → a • n = 0 → n = 0) (c : O) (hc : c ≠ 0) :
    ∃ P : Submodule O N, Module.Free O P ∧ (∀ n, ∃ p ∈ P, ∃ z, n = p + c • z) ∧
      ∀ n, c • n ∈ P → n ∈ P := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨P, hF, h1, h2⟩ := exists_basic_irreducible ϖ hϖ ht
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc hϖ
  have hA : ∀ (k : ℕ) (n : N), ∃ p ∈ P, ∃ z, n = p + ϖ ^ k • z := by
    intro k
    induction k with
    | zero => exact fun n => ⟨0, P.zero_mem, n, by simp⟩
    | succ k ih =>
      intro n
      obtain ⟨p, hp, z, e⟩ := ih n
      obtain ⟨p', hp', z', e'⟩ := h1 z
      refine ⟨p + ϖ ^ k • p', P.add_mem hp (P.smul_mem _ hp'), z', ?_⟩
      rw [e]
      nth_rw 1 [e']
      module
  refine ⟨P, hF, fun n => ?_, fun n hn => ?_⟩
  · obtain ⟨p, hp, z, e⟩ := hA k n
    refine ⟨p, hp, (u : O) • z, ?_⟩
    rw [e, ← hu, smul_smul]
  · refine mem_of_pow_smul_mem ϖ P h2 k n ?_
    rw [← hu, mul_comm, mul_smul]
    exact P.smul_mem _ hn
end GlobalTheory.CompanionTheory.LatSplit
