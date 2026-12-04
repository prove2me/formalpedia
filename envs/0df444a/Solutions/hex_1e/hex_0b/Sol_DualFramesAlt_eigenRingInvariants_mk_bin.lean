-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.mk_bin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:53:51.537072+00:00
-- url     : https://prove2.me/submissions/5f68fae8-e177-4ed9-b684-c0505ed58394

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_e9.hex_e4.Thm_DualFramesAlt_eigenRingInvariants_bin_mod
import Theorems.hex_5c.hex_7f.Thm_DualFramesAlt_eigenRingInvariants_mk_powX
import Theorems.hex_1e.hex_be.Thm_DualFramesAlt_eigenRingInvariants_mk_N

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O] {a ζ : O}
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution (haζ : 1 + a = ζ) (hζ : IsPrimitiveRoot ζ l) (ω : ℤ_[l]) :
    Ideal.Quotient.mk (Ia a) (toO (binomialSeries ℤ_[l] ω)) =
      Ideal.Quotient.mk (Ia a) (C (ζ ^ (PadicInt.toZMod ω).val)) := by
  obtain ⟨k, hk⟩ := bin_mod (l := l) ω
  have h1 : toO ((1 + X : PowerSeries ℤ_[l]) ^ (PadicInt.toZMod ω).val) = (1 + X) ^ (PadicInt.toZMod ω).val := by
    simp
  rw [hk, map_add, map_mul, h1, map_add, map_mul, mk_N haζ hζ, zero_mul, add_zero]
  exact mk_powX haζ _
end DualFramesAlt.eigenRingInvariants
