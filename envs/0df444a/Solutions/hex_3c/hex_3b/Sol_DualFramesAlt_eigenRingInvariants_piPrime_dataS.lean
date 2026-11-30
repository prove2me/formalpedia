-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.piPrime_dataS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:04:33.912274+00:00
-- url     : https://prove2.me/submissions/cd8945bb-2278-4789-84d1-88286127e038

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_50.hex_b7.Thm_DualFramesAlt_eigenRingInvariants_prod_roots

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
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
variable [IsDomain O]
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution (s : ℕ) [NeZero s] (hs : 0 < s) (hinj : Function.Injective (algebraMap ℤ_[l] O)) :
    EigenUniformiser.piPrime (dataS s hinj) = toO (piP l s) := by
  unfold EigenUniformiser.piPrime
  have h1 : ∀ δ, (dataS s hinj).ρ δ X = toO (brk l ((δ : ℤ_[l]ˣ) : ℤ_[l])) := fun δ => by
    show rhoHom s δ X = _
    rw [rhoHom_apply, subst_X (hasSubst_brk _)]
  simp_rw [h1]
  rw [piP, map_prod]
  exact prod_roots s hs (fun ω => toO (brk l ω))
end DualFramesAlt.eigenRingInvariants
