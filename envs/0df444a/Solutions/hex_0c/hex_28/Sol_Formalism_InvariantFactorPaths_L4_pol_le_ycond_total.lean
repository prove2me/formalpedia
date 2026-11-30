-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.pol_le_ycond_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:40:47.85563+00:00
-- url     : https://prove2.me/submissions/830fd43b-6d62-4432-ac4c-6c6ead838834

import Definitions.hex_24.hex_09.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementH
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_71.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundPosOfProjSat
import Theorems.hex_6a.hex_62.Thm_Formalism_CountingSumsFrames_glAct_pol
import Theorems.hex_a8.hex_e0.Thm_Formalism_GM_DimensionMonotonicity_glAct_pol
import Theorems.hex_c1.hex_db.Thm_Formalism_InvariantFactorPaths_L4_abs_wt_le
import Theorems.hex_99.hex_8b.Thm_Formalism_InvariantFactorPaths_L4_le_ycond


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution {r N : ℕ} [NeZero r] (LL : Letters N) (j : ℕ) (c : ℤ) (hc : (LL.total : ℤ) ≤ c) :
    Pol p r LL ≤ YCond p LL j ((c : ℤ) : WithTop ℤ) := by
  refine le_ycond LL j _ _ ?_ (fun a b x hx => Formalism.CountingSumsFrames.glAct_pol LL j a b x hx)
  intro x hx
  rw [Pol, mem_restrictSupport_iff] at hx
  rw [mem_restrictSupport_iff]
  intro m hm
  have h1 : MultiDeg LL m := hx hm
  have h2 := abs_wt_le LL j (0 : Fin r) m
  have h3 : (∑ v, m v) = LL.total := by
    rw [Fintype.sum_prod_type]
    unfold Letters.total
    exact Finset.sum_congr rfl fun i _ => h1 i
  show ((wt LL j 0 m : ℤ) : WithTop ℤ) ≤ ((c : ℤ) : WithTop ℤ)
  rw [WithTop.coe_le_coe]
  have h4 := le_abs_self (wt LL j (0 : Fin r) m)
  rw [h3] at h2
  omega
end Formalism.InvariantFactorPaths.L4
