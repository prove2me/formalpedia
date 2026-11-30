-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.card_Tp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:44:03.685377+00:00
-- url     : https://prove2.me/submissions/9722fb56-7e86-458d-950f-4358e33a938d

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_f2.hex_03.Thm_DualFramesAlt_eigenRingInvariants_val_lt
import Theorems.hex_1b.hex_b0.Thm_DualFramesAlt_eigenRingInvariants_toZMod_injOn
import Theorems.hex_47.hex_ce.Thm_DualFramesAlt_eigenRingInvariants_s_bounds
import Theorems.hex_21.hex_fb.Thm_DualFramesAlt_eigenRingInvariants_card_roots_finset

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
theorem _root_.solution {s e : ℕ} (hes : e * s = l - 1) {ζ : O} (hζ : IsPrimitiveRoot ζ l) :
    (Tp l s ζ).card = s := by
  have : NeZero l := ⟨hl.out.ne_zero⟩
  obtain ⟨hs, hsl⟩ := s_bounds hes
  unfold Tp
  rw [Finset.card_image_of_injOn, card_roots_finset hes]
  intro δ hδ ε hε h
  simp only [Finset.mem_coe, Polynomial.mem_nthRootsFinset hs] at hδ hε
  have h1 : ζ ^ (PadicInt.toZMod δ).val = ζ ^ (PadicInt.toZMod ε).val := sub_left_injective h
  exact toZMod_injOn hs hsl hδ hε (ZMod.val_injective _ (hζ.pow_inj (val_lt δ) (val_lt ε) h1))
end DualFramesAlt.eigenRingInvariants
