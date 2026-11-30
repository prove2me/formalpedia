-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.smul_strict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:21:46.335505+00:00
-- url     : https://prove2.me/submissions/d064c16e-19d0-4007-8f1c-b5ec61bcfc75

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev
import Theorems.hex_cf.hex_64.Thm_Formalism_MainNotions_V_Pf_V2_Calc_devComp_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open DirectSum
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R) [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution {F : GMod B R k} (hF : F.IsGr 𝒜) {d : Deg k} {x : F.M} (hx : x ∈ F.gr d)
    (a : R) (m : Deg k) (h : a • x ∈ F.gr m) : ∃ a' ∈ 𝒜 (m - d), a' • x = a • x := by
  let := hF.internal.chooseDecomposition
  refine ⟨_, SetLike.coe_mem (decompose 𝒜 a (m - d)), ?_⟩
  rw [← devComp_smul 𝒜 hF hx a m, decompose_of_mem_same F.gr h]
end Formalism.MainNotions.V.Pf.V2.Calc
