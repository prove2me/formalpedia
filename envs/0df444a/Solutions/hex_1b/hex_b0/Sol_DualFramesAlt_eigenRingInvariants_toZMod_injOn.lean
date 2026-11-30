-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.toZMod_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:12.677837+00:00
-- url     : https://prove2.me/submissions/58d1f116-c86a-422e-889b-26f45d27599d

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_47.hex_5a.Thm_DualFramesAlt_eigenRingInvariants_isUnit_of_toZMod_ne_zero
import Theorems.hex_99.hex_45.Thm_DualFramesAlt_eigenRingInvariants_natCast_ne_zero_zmod
import Theorems.hex_95.hex_93.Thm_DualFramesAlt_eigenRingInvariants_toZMod_ne_zero_of_pow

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
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {s : ℕ} (hs : 0 < s) (hsl : s < l) {δ ε : ℤ_[l]} (hδ : δ ^ s = 1)
    (hε : ε ^ s = 1) (h : PadicInt.toZMod δ = PadicInt.toZMod ε) : δ = ε := by
  have e := geom_sum₂_mul δ ε s
  rw [hδ, hε, sub_self] at e
  have hS : IsUnit (∑ i ∈ Finset.range s, δ ^ i * ε ^ (s - 1 - i)) := by
    apply isUnit_of_toZMod_ne_zero
    rw [map_sum]
    have : ∀ i ∈ Finset.range s, PadicInt.toZMod (δ ^ i * ε ^ (s - 1 - i)) =
        PadicInt.toZMod δ ^ (s - 1) := by
      intro i hi
      rw [map_mul, map_pow, map_pow, ← h, ← pow_add]
      congr 1
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero (natCast_ne_zero_zmod hs hsl) (pow_ne_zero _ (toZMod_ne_zero_of_pow hs hδ))
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hS.ne_zero)
end DualFramesAlt.eigenRingInvariants
