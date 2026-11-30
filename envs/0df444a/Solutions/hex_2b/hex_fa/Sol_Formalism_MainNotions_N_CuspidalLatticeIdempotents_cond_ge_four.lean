-- Prove2me | solution 1 for Formalism.MainNotions.N.CuspidalLatticeIdempotents.cond_ge_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:35:18.264519+00:00
-- url     : https://prove2.me/submissions/3a084d15-e62e-4c2e-ac6e-651e0ec7950c

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_19.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesOverLiterature_RayPrimeCountAllToSquarefree
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.CuspidalLatticeIdempotents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
private theorem four_dvd_QS (D : D7) : 4 ∣ D.host.QS :=
  dvd_trans ⟨2 ^ D.R.e, by show 2 ^ (D.R.e + 2) = 4 * 2 ^ D.R.e; ring⟩ D.host.tower_dvd
end Formalism.MainNotions.N.CuspidalLatticeIdempotents
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CuspidalLatticeIdempotents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace Formalism.MainNotions.N.CuspidalLatticeIdempotents
theorem _root_.solution (D : D7) : (4 : ℝ) ≤ (D.ntypes.cond : ℝ) := by
  have hc : D.ntypes.cond = D.host.QS * D.host.q * D.host.d := rfl
  have hn : 4 ≤ D.host.QS := Nat.le_of_dvd D.host.QS_pos (four_dvd_QS D)
  have hq : 1 ≤ D.host.q := by have := D.host.qd_big.1; omega
  have hd : 1 ≤ D.host.d := by have := D.host.qd_big.2; omega
  have : 4 ≤ D.ntypes.cond := by
    rw [hc]
    calc 4 = 4 * 1 * 1 := by norm_num
      _ ≤ D.host.QS * D.host.q * D.host.d := by gcongr
  exact_mod_cast this
end Formalism.MainNotions.N.CuspidalLatticeIdempotents
