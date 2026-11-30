-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.vp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:26:36.563255+00:00
-- url     : https://prove2.me/submissions/85b5e0b4-bcfd-4e1e-96c8-651ba870b7a8

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_25.hex_4a.Thm_DualFramesAlt_eigenRingInvariants_sub_one_mem
import Theorems.hex_47.hex_ce.Thm_DualFramesAlt_eigenRingInvariants_s_bounds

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
theorem _root_.solution {s e : ℕ} (hes : e * s = l - 1) {ζ : O} (hζ : IsPrimitiveRoot ζ l)
    (hmax : (algebraMap ℤ_[l] O) l ∈ IsLocalRing.maximalIdeal O) :
    vp l s ζ ∈ IsLocalRing.maximalIdeal O := by
  haveI : Fact (1 < l) := ⟨hl.out.one_lt⟩
  have hs0 := (s_bounds hes).1
  have h1 : (1 : ℤ_[l]) ∈ Polynomial.nthRootsFinset s (1 : ℤ_[l]) :=
    (Polynomial.mem_nthRootsFinset hs0 (1 : ℤ_[l])).mpr (one_pow _)
  unfold vp
  rw [← Finset.mul_prod_erase _ _ h1]
  apply Ideal.mul_mem_right
  rw [map_one, ZMod.val_one, pow_one]
  exact sub_one_mem hζ hmax
end DualFramesAlt.eigenRingInvariants
