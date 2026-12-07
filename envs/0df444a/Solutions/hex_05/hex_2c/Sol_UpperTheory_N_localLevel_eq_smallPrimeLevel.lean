-- Prove2me | solution 1 for UpperTheory.N.localLevel_eq_smallPrimeLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:23:23.187948+00:00
-- url     : https://prove2.me/submissions/c160a69c-ac7d-401d-8177-9cae2ef4ff6e

import Definitions.hex_5a.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowDef
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Definitions.hex_66.hex_03.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumSplit
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Definitions.hex_7f.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumRow
import Theorems.hex_f0.hex_ad.Thm_Formalism_L2_s0_eq
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_ac.hex_b4.Thm_UpperTheory_N_Num_factorization_condN
import Theorems.hex_5b.hex_4c.Thm_UpperTheory_N_Num_s0_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
variable {D : D7}
namespace UpperTheory.N
theorem _root_.solution (i : D.nd.Loc) (hs : D.nd.l i ∈ D.host.small) : D.nd.s0 i = RowSmall.sl D (D.nd.l i) := by
  by_cases h2 : D.nd.l i = 2
  · have h1 : 1 ≤ D.host.QS.factorization (D.nd.l i) := by
      have h := Nat.mem_primeFactors.1 hs
      exact h.1.factorization_pos_of_dvd h.2.2 h.2.1
    unfold RowSmall.sl
    rw [Num.factorization_condN D hs, max_eq_right h1, D.nd.restNLevelExponent_of_two i h2, h2]
  · exact Num.s0_eq i hs h2
end UpperTheory.N
