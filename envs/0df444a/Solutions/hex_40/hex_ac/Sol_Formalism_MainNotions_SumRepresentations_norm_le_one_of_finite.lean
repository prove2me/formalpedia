-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.norm_le_one_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:54:08.253303+00:00
-- url     : https://prove2.me/submissions/68db4348-956d-4d70-929a-faa17a34fff3

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] {L : Type} [NormedField L] (ι : O →+* L)
    (hz : ∀ z : ℤ_[l], ‖ι (algebraMap ℤ_[l] O z)‖ ≤ 1) (y : O) : ‖ι y‖ ≤ 1 := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := ℤ_[l]) (M := O)
  have hbd : ∀ x : O, ‖ι x‖ ≤ ∑ j, ‖ι (b j)‖ := by
    intro x
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).1 (hb ▸ Submodule.mem_top : x ∈ _)
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Algebra.smul_def, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hz _)
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ j, ‖ι (b j)‖) hcon
  have := hbd (y ^ k)
  rw [map_pow, norm_pow] at this
  exact absurd hk (not_lt.2 this)
end Formalism.MainNotions.SumRepresentations
