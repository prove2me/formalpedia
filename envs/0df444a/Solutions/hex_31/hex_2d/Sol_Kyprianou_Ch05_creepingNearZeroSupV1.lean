-- Prove2me | solution 1 for Kyprianou.Ch05.creepingNearZeroSupV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:27:07.782027+00:00
-- url     : https://prove2.me/submissions/fa8bc8fa-de8d-4882-b573-05eddfce9b45

import Theorems.hex_c6.hex_a0.Thm_Kyprianou_Ch05_creepingSupFromWindowBoundsV1
import Theorems.hex_3f.hex_75.Thm_Kyprianou_Ch05_killedBackwardWindowApproxV1
import Theorems.hex_1a.hex_7d.Thm_Kyprianou_Ch05_creepingWindowRegenerationBoundV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Choose an arbitrarily small backward window whose mass is within delta of p(x), then use the regeneration bound and the abstract supremum lemma. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤) :
    let p := creepingProbability P Y death
    (∃ x : ℝ, 0 < x ∧ 0 < p x) →
      Tendsto (fun ε : ℝ => sSup (p '' Ioo (0 : ℝ) ε))
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by
  dsimp only
  rintro ⟨x,hx,hpx⟩
  let p := creepingProbability P Y death
  apply creepingSupFromWindowBoundsV1 p x hx hpx (creepingProbabilityRangeV1 P Y death)
  intro ε δ hε hδ
  obtain ⟨r0,hr0,hr0x,hw0⟩ := killedBackwardWindowApproxV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite x (p x+δ) hx (by linarith)
  let r := max r0 (x-ε/2)
  have hr : 0 < r := hr0.trans_le (le_max_left _ _)
  have hrx : r < x := max_lt_iff.mpr ⟨hr0x,by linarith⟩
  have hgap : x-r < ε := by
    dsimp [r]
    linarith [le_max_right r0 (x-ε/2)]
  let W : ℝ → Set Omega := fun z => {w | ∃ s : NNReal,
    (s : WithTop NNReal) < death w ∧ z ≤ Y s w ∧ Y s w < x}
  have hW : W r ⊆ W r0 := by
    rintro w ⟨s,hs,hz,hzx⟩
    exact ⟨s,hs,(le_max_left r0 (x-ε/2)).trans hz,hzx⟩
  have hmass : (P (W r)).toReal ≤ p x+δ :=
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hW)).trans hw0.le
  have h := creepingWindowRegenerationBoundV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite r x ε hr hrx hε hgap
  have hbdd : BddAbove (p '' Ioo (0 : ℝ) ε) := ⟨1,by
    rintro y ⟨z,hz,rfl⟩
    exact (creepingProbabilityRangeV1 P Y death z).2⟩
  have hS : 0 ≤ sSup (p '' Ioo (0 : ℝ) ε) := by
    have hmem : ε/2 ∈ Ioo (0 : ℝ) ε := ⟨by linarith,by linarith⟩
    exact (creepingProbabilityRangeV1 P Y death (ε/2)).1.trans
      (le_csSup hbdd ⟨ε/2,hmem,rfl⟩)
  exact le_trans h (mul_le_mul_of_nonneg_right hmass hS)
