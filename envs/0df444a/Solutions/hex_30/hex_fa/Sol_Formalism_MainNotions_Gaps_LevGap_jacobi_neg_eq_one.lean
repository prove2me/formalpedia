-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.jacobi_neg_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:53:57.982643+00:00
-- url     : https://prove2.me/submissions/364fcaff-0ea8-4e49-b10b-ebb8a33d608a

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (q T : ℕ) (hq : Odd q) (hT : (4 * q : ℤ) ∣ (T : ℤ) - 1) :
    jacobiSym (-(q : ℤ)) T = 1 := by
  obtain ⟨m, hm⟩ := hT
  have h4' : (T : ℤ) = 1 + 4 * (q * m) := by linarith
  have h4 : T % 4 = 1 := by
    generalize (q : ℤ) * m = k at h4'
    omega
  have hTq : (T : ℤ) % q = 1 % q := by
    have : (T : ℤ) = 1 + q * (4 * m) := by linarith
    rw [this, Int.add_mul_emod_self_left]
  have hodd : Odd T := Nat.odd_iff.2 (by omega)
  rw [show (-(q : ℤ)) = (-1) * q by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hodd,
    ZMod.χ₄_nat_one_mod_four h4, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' hq h4,
    jacobiSym.mod_left, hTq, ← jacobiSym.mod_left, jacobiSym.one_left]
end Formalism.MainNotions.Gaps.LevGap
