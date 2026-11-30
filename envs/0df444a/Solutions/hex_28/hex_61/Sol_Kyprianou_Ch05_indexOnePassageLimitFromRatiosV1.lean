-- Prove2me | solution 1 for Kyprianou.Ch05.indexOnePassageLimitFromRatiosV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:49:51.270843+00:00
-- url     : https://prove2.me/submissions/b331313a-6ff9-4679-bf01-84a89c23b8ca

import Theorems.hex_45.hex_74.Thm_Kyprianou_Ch05_indexOneBadEventUpperV1
import Theorems.hex_4e.hex_37.Thm_Kyprianou_Ch05_indexOneNormalisedTailLimitV1
import Theorems.hex_d3.hex_78.Thm_Kyprianou_Ch05_positiveTailFiniteFromLevyIntegrabilityV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_dc.hex_0c.Thm_Kyprianou_Ch05_finiteLaplaceCompactMass
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Index-one passage concentration from the normalised tail and potential limits. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (l : Filter Real) (hp : ∀ᶠ x in l, 0 < x)
    (hPhi : ∀ t : Real, 0 < t → 0 < Phi t)
    (hRatio : Tendsto (fun x : Real => Phi (2*(1/x))/Phi (1/x)) l (nhds 2))
    (hCum : ∀ a : Real, 0 < a → Tendsto
      (fun x => ((U 0) (Icc 0 (a*x))).toReal*Phi (1/x)) l
      (nhds (a^(1 : Real)/Real.Gamma (1+(1 : Real))))) :
    ∀ e : Real, 0 < e →
      Tendsto (fun x => (P {w : Omega | PassageFinite Y death x w ∧
      (|Yleft (passageFiniteTime Y death x w) w / x - 1| > e ∨
        passageOvershoot Y death x w / x > e)}).toReal) l (nhds 0) := by
  have hU : ∀ b : Real, 0 < b → (U 0) (Icc 0 b) < ⊤ := by
    have hf : positiveLaplace (U 0) 1 < ⊤ := by
      unfold positiveLaplace
      rw [killedPotential_laplaceTransform P Y death 0 d Pi Phi hKilled hTriplet
        (by simpa only [sub_zero] using hLaplaceLaw) U hPotential 0 le_rfl 1 zero_le_one,
        zero_add]
      exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (hPhi 1 zero_lt_one))
    exact fun b _ => finiteLaplaceCompactMass (U 0) 1 zero_lt_one hf b
  have hPi (r : Real) (hr : 0 < r) : Pi (Ioi r) < ⊤ :=
    positiveTailFiniteFromLevyIntegrabilityV1 Pi hTriplet.2.2.2.1 r hr
  have hTail := indexOneNormalisedTailLimitV1 d Pi Phi hTriplet l hp hPhi hRatio
  have hProd (a b : Real) (ha : 0 < a) (hb : 0 < b) : Tendsto
      (fun x => ((U 0) (Icc 0 (a*x))).toReal*(Pi (Ioi (b*x))).toReal) l (nhds 0) := by
    have hh := (hCum a ha).mul (hTail b hb)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hp] with x hx
    have hn := (hPhi _ (one_div_pos.mpr hx)).ne'
    field_simp [hn]
  intro e he
  let δ := min (e/2) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have hd1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hde : δ < e := (min_le_left _ _).trans_lt (by linarith)
  have hlim := (hProd 1 e zero_lt_one he).add
    (hProd (1-δ) (δ/2) (sub_pos.mpr hd1) (by positivity))
  simp only [one_mul,zero_add] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hlim
  filter_upwards [hp] with x hx
  exact indexOneBadEventUpperV1 P Y Yleft death d Pi Phi U hKilled hTriplet
    hLaplaceLaw hLeft hPotential x e δ hx he hd hd1 hde hU hPi
