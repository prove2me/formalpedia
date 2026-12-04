-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.mk_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:49:05.653428+00:00
-- url     : https://prove2.me/submissions/a9e25cd3-a0e4-4845-bdfd-f4e40bc98401

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_5c.hex_7f.Thm_DualFramesAlt_eigenRingInvariants_mk_powX
import Theorems.hex_74.hex_6f.Thm_DualFramesAlt_eigenRingInvariants_toO_N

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
theorem _root_.solution (haζ : 1 + a = ζ) (hζ : IsPrimitiveRoot ζ l) :
    Ideal.Quotient.mk (Ia a) (toO (brk l (l : ℤ_[l]))) = 0 := by
  rw [toO_N, map_sub, mk_powX haζ, hζ.pow_eq_one]
  simp
end DualFramesAlt.eigenRingInvariants
