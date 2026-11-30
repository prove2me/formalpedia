-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.exists_isUnit_map_residue_eq_X_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:38.625498+00:00
-- url     : https://prove2.me/submissions/d58b87d7-6e8d-458c-a367-295169193acf

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_9c.hex_3a.Thm_DualFramesAlt_eigenRingInvariants_X_mul_geom
import Theorems.hex_cc.hex_a9.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_concrete_dictionary_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {s e : ℕ} (hes : e * s = l - 1) {b : O} (hb : b ∈ IsLocalRing.maximalIdeal O) :
    ∃ v : PowerSeries O, IsUnit v ∧ (toO (piP l s) - C b).map (IsLocalRing.residue O) =
      (X ^ s * v).map (IsLocalRing.residue O) := by
  obtain ⟨ε, hε⟩ := (concrete_dictionary_holds l e s hes 0 _ X_mul_geom).2.1
  refine ⟨toO ε, ε.isUnit.map _, ?_⟩
  rw [hε, map_sub, map_C, (IsLocalRing.residue_eq_zero_iff b).mpr hb, map_zero, sub_zero, map_mul,
    map_pow, map_X, mul_comm]
end DualFramesAlt.eigenRingInvariants
