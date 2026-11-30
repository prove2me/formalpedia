-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.dvd_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:24:01.808261+00:00
-- url     : https://prove2.me/submissions/777e1ac0-4f3e-4a3b-9b12-d33aa36c9683

import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation PowerSeries
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] (p : ℕ) (hp : p.Prime) (z : O) (hz : z ^ p = 1)
    (hz1 : z ≠ 1) : (p : O) ∣ (z - 1) ^ (p - 1) := by
  obtain ⟨t, ht⟩ := exists_add_pow_prime_eq hp (z - 1) (1 : O)
  rw [sub_add_cancel, hz, one_pow] at ht
  have hx : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  refine ⟨-t, mul_left_cancel₀ hx ?_⟩
  have : (z - 1) ^ p = (z - 1) * (z - 1) ^ (p - 1) := by
    rw [← pow_succ']; congr 1; have := hp.pos; omega
  rw [← this]
  linear_combination -ht
end Formalism.MainNotions.N.Ln34.LevelExpansions
