-- Prove2me | solution 1 for Hlawka320.advB0Span44p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:32:55.647669+00:00
-- url     : https://prove2.me/submissions/76369b93-ca73-49de-987b-fd9e5a3d1c04

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections
import Theorems.hex_b8.hex_ab.Thm_Hlawka320_advB0Span44p0Region0
import Theorems.hex_bf.hex_25.Thm_Hlawka320_advB0Span44p0Region1
import Theorems.hex_35.hex_5b.Thm_Hlawka320_advB0Span44p0Region2

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false

namespace HlawkaSchatten.MiddlePrimal

private theorem sourceRangeCovers (R : RatioRanges) {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : R.Contains X o s) (i : Fin 3) (small : Bool) :
    (R.bisect i small false).Contains X o s ∨ (R.bisect i small true).Contains X o s := by
  rcases h i with ⟨h₀,h₁,h₂,h₃⟩
  cases small
  · by_cases H : signedPair X s i (o i 1)≤↑(((R i).loM+(R i).hiM)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro H (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro (lt_of_not_ge H).le (And.intro h₁ (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
  · by_cases H : signedPair X s i (o i 2)≤↑(((R i).loS+(R i).hiS)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro h₁ (And.intro h₂ H))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro h₀ (And.intro h₁ (And.intro (lt_of_not_ge H).le h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k

end HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (1037/320 : ℝ)≤p) (hb : p≤(519/160 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (61033837/51850000 : ℝ) (147618843/64812500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S hFrame
  fin_cases i
  have initialRegion : (tailRatioRanges (1:ℚ)).Contains X (O ⟨0,by decide⟩) (S ⟨0,by decide⟩) := by
    intro j
    have h := hFrame.ordered j
    simpa only [tailRatioRanges,Rat.cast_one,Rat.cast_zero,zero_mul,one_mul] using
      And.intro (h.1.trans h.2.1) (And.intro h.2.2 (And.intro h.1 (h.2.1.trans h.2.2)))
  rcases HlawkaSchatten.MiddlePrimal.sourceRangeCovers (tailRatioRanges (1:ℚ)) initialRegion 0 false with left0 | right0
  · exact Hlawka320.advB0Span44p0Region0 p ha hb X hFrame left0
  · rcases HlawkaSchatten.MiddlePrimal.sourceRangeCovers ((tailRatioRanges (1:ℚ)).bisect 0 false true) right0 2 false with left1 | right1
    · exact Hlawka320.advB0Span44p0Region2 p ha hb X hFrame (Or.inr left1)
    · rcases HlawkaSchatten.MiddlePrimal.sourceRangeCovers (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true) right1 0 true with left2 | right2
      · exact Hlawka320.advB0Span44p0Region2 p ha hb X hFrame (Or.inl left2)
      · exact Hlawka320.advB0Span44p0Region1 p ha hb X hFrame right2

#print axioms solution
