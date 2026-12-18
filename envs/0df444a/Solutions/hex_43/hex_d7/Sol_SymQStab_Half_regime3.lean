-- Prove2me | solution 1 for SymQStab.Half.regime3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-18T00:28:54.542095+00:00
-- url     : https://prove2.me/submissions/acf14a73-671d-40bc-8305-7ebf7cff6109

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_18.hex_b3.Def_SymQStabBridge
import Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

set_option autoImplicit false

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 13 / 25 ≤ abs ρ → abs ρ ≤ R_old →
        0 ≤ deficit ρ f := by
  intro N f ρ hbal hbd hlo hhi
  have hold := QStab.halfOrderOld_both.1 N f ρ
        ((SymQStab.Bridge.isBalanced_iff f).mp hbal)
        ((SymQStab.Bridge.isBounded_iff f).mp hbd)
        (by simpa only [← SymQStab.Bridge.r_old_eq] using hhi)
  rw [SymQStab.Bridge.deficit_eq]
  exact hold
