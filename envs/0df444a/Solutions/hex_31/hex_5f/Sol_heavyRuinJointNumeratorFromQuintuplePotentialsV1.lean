-- Prove2me | solution 1 for heavyRuinJointNumeratorFromQuintuplePotentialsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:54:20.462633+00:00
-- url     : https://prove2.me/submissions/742c4a1d-d12b-4419-a2b8-7a2c5aa3c06f

import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Tactic.Linarith
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem quintupleTailIntegralWithLebesgueDescendingPotentialV1
    (U Pi : Measure Real) (x a b : Real) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ h : Real in Icc 0 x, ∫⁻ w : Real in Ici 0,
      if x-h+w ∈ Ioi (x+b) then
        Pi {z : Real | 0 < z-(x-h+w) ∧ z-(x-h+w) ∈ Ioi a}
      else 0 ∂volume ∂U) =
    U (Icc 0 x) * ∫⁻ z : Real in Ioi (x+a+b), Pi (Ioi z) ∂volume := by
  classical
  let T := ∫⁻ z : Real in Ioi (x+a+b), Pi (Ioi z) ∂volume
  have hT : Measurable (fun z : Real => Pi (Ioi z)) :=
    (show Antitone (fun z : Real => Pi (Ioi z)) from fun r s hrs =>
      measure_mono (Ioi_subset_Ioi hrs)).measurable
  have hconst (h : Real) (hh : h ∈ Icc (0:Real) x) :
      (∫⁻ w : Real in Ici 0, if x-h+w ∈ Ioi (x+b) then
        Pi {z : Real | 0 < z-(x-h+w) ∧ z-(x-h+w) ∈ Ioi a}
      else 0 ∂volume) = T := by
    have hJump (w : Real) : {z : Real | 0 < z-(x-h+w) ∧ z-(x-h+w) ∈ Ioi a} =
        Ioi (x-h+w+a) := by
      ext z
      change 0 < z-(x-h+w) ∧ a < z-(x-h+w) ↔ x-h+w+a < z
      constructor
      · intro hz
        linarith [hz.2]
      · intro hz
        constructor <;> linarith
    let c := x-h+a
    let f (z : Real) := Pi (Ioi z)
    let G (w : Real) := if b+h < w then f (c+w) else 0
    have he : (fun w : Real => if x-h+w ∈ Ioi (x+b) then
        Pi {z : Real | 0 < z-(x-h+w) ∧ z-(x-h+w) ∈ Ioi a}
      else 0) = G := by
      funext w
      rw [hJump]
      have he1 : x-h+w ∈ Ioi (x+b) ↔ b+h < w := by
        change x+b < x-h+w ↔ _
        constructor <;> intro hz <;> linarith
      have he2 : x-h+w+a = c+w := by dsimp [c]; ring
      simp only [he1,he2,G,f]
    rw [he]
    have hG : G = (Ioi (b+h)).indicator (fun w => f (c+w)) := by
      funext w
      simp [G,Set.indicator_apply]
    have hv : Ioi (b+h) ⊆ Ici (0:Real) := by
      intro w hw
      change b+h < w at hw
      change 0 ≤ w
      linarith [hh.1]
    rw [hG,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr hv]
    have hm : Measure.map (fun w : Real => c+w) volume = (volume : Measure Real) :=
      (measurePreserving_add_left (volume : Measure Real) c).map_eq
    let F := (Ioi (x+a+b)).indicator f
    have hFm : Measurable F := hT.indicator measurableSet_Ioi
    have hp : (fun w : Real => F (c+w)) = (Ioi (b+h)).indicator (fun w => f (c+w)) := by
      funext w
      have hw : c+w ∈ Ioi (x+a+b) ↔ w ∈ Ioi (b+h) := by
        change x+a+b < c+w ↔ b+h < w
        dsimp [c]
        constructor <;> intro ht <;> linarith
      simp only [F,Set.indicator_apply,hw]
    have hcM : Measurable (fun w : Real => c+w) := by fun_prop
    have hChange := lintegral_map (μ := (volume : Measure Real)) hFm hcM
    rw [hm] at hChange
    rw [← lintegral_indicator measurableSet_Ioi,← hp,← hChange]
    exact lintegral_indicator measurableSet_Ioi f
  calc
    _ = ∫⁻ _ : Real in Icc 0 x, T ∂U := setLIntegral_congr_fun measurableSet_Icc hconst
    _ = _ := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]


theorem quintupleTailWithLebesgueHeightMarginalV1
    (U Uhat : Measure (NNReal × Real)) (Pi : Measure Real) (c : ENNReal)
    (hMap : Uhat.map Prod.snd = c • ((volume : Measure Real).restrict (Ici 0)))
    (x a b : Real) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ sh : NNReal × Real in {sh | 0 ≤ sh.2 ∧ sh.2 ≤ x},
      ∫⁻ tz : NNReal × Real in {tz | 0 ≤ tz.2},
        (if x-sh.2+tz.2 ∈ Ioi (x+b) then
          Pi {z : Real | 0 < z-(x-sh.2+tz.2) ∧ z-(x-sh.2+tz.2) ∈ Ioi a}
          else 0) ∂Uhat ∂U) =
    c * (U.map Prod.snd) (Icc 0 x) * (∫⁻ z : Real in Ioi (x+a+b), Pi (Ioi z) ∂volume) := by
  classical
  let T := ∫⁻ z : Real in Ioi (x+a+b), Pi (Ioi z) ∂volume
  have hT : Measurable (fun z : Real => Pi (Ioi z)) :=
    (show Antitone (fun z : Real => Pi (Ioi z)) from fun r s hrs =>
      measure_mono (Ioi_subset_Ioi hrs)).measurable
  have hInner (h : Real) (hh : h ∈ Icc (0:Real) x) :
      (∫⁻ tz : NNReal × Real in {tz | 0 ≤ tz.2},
        (if x-h+tz.2 ∈ Ioi (x+b) then
          Pi {z : Real | 0 < z-(x-h+tz.2) ∧ z-(x-h+tz.2) ∈ Ioi a}
          else 0) ∂Uhat) = c*T := by
    let f (w : Real) := if x-h+w ∈ Ioi (x+b) then
        Pi (Ioi (x-h+w+a)) else 0
    have hfm : Measurable f := by
      apply Measurable.ite
      · exact (measurable_const.add measurable_id) measurableSet_Ioi
      · exact hT.comp ((measurable_const.add measurable_id).add measurable_const)
      · exact measurable_const
    have hJump (w : Real) :
        {z : Real | 0 < z-(x-h+w) ∧ z-(x-h+w) ∈ Ioi a} = Ioi (x-h+w+a) := by
      ext z
      change 0 < z-(x-h+w) ∧ a < z-(x-h+w) ↔ x-h+w+a < z
      constructor
      · intro hz
        linarith [hz.2]
      · intro hz
        constructor <;> linarith
    simp_rw [hJump]
    change (∫⁻ tz : NNReal × Real in Prod.snd ⁻¹' Ici (0:Real), f tz.2 ∂Uhat) = _
    have hp : ((Ici (0:Real)).indicator f ∘ (Prod.snd : NNReal × Real → Real)) =
        (Prod.snd ⁻¹' Ici (0:Real)).indicator (fun tz : NNReal × Real => f tz.2) := by
      funext z
      simp [Function.comp_def,Set.indicator_apply]
    have hProj := lintegral_map (μ := Uhat) (hfm.indicator (measurableSet_Ici : MeasurableSet (Ici (0:Real))))
      (measurable_snd : Measurable (Prod.snd : NNReal × Real → Real))
    rw [hMap] at hProj
    change (∫⁻ w : Real, (Ici (0:Real)).indicator f w ∂(c • volume.restrict (Ici 0))) =
      ∫⁻ tz : NNReal × Real, ((Ici (0:Real)).indicator f ∘ Prod.snd) tz ∂Uhat at hProj
    rw [← lintegral_indicator (measurable_snd measurableSet_Ici),← hp,← hProj,lintegral_smul_measure]
    change c * (∫⁻ w : Real, (Ici (0:Real)).indicator f w ∂(volume.restrict (Ici 0))) = c*T
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,inter_self]
    congr 1
    change (∫⁻ w : Real in Ici 0, f w ∂volume) = T
    have hinner : (∫⁻ w : Real in Ici 0, if x-h+w ∈ Ioi (x+b) then
        Pi {z : Real | 0 < z-(x-h+w) ∧ z-(x-h+w) ∈ Ioi a} else 0 ∂volume) = T := by
      let c := x-h+a
      let tail (z : Real) := Pi (Ioi z)
      let G (w : Real) := if b+h < w then tail (c+w) else 0
      have he : (fun w : Real => if x-h+w ∈ Ioi (x+b) then
          Pi {z : Real | 0 < z-(x-h+w) ∧ z-(x-h+w) ∈ Ioi a}
        else 0) = G := by
        funext w
        rw [hJump]
        have he1 : x-h+w ∈ Ioi (x+b) ↔ b+h < w := by
          change x+b < x-h+w ↔ _
          constructor <;> intro hz <;> linarith
        have he2 : x-h+w+a = c+w := by dsimp [c]; ring
        simp only [he1,he2,G,tail]
      rw [he]
      have hG : G = (Ioi (b+h)).indicator (fun w => tail (c+w)) := by
        funext w
        simp [G,Set.indicator_apply]
      have hv : Ioi (b+h) ⊆ Ici (0:Real) := by
        intro w hw
        change b+h < w at hw
        change 0 ≤ w
        linarith [hh.1]
      rw [hG,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr hv]
      have hm : Measure.map (fun w : Real => c+w) volume = (volume : Measure Real) :=
        (measurePreserving_add_left (volume : Measure Real) c).map_eq
      let F := (Ioi (x+a+b)).indicator tail
      have hFm : Measurable F := hT.indicator measurableSet_Ioi
      have hp : (fun w : Real => F (c+w)) = (Ioi (b+h)).indicator (fun w => tail (c+w)) := by
        funext w
        have hw : c+w ∈ Ioi (x+a+b) ↔ w ∈ Ioi (b+h) := by
          change x+a+b < c+w ↔ b+h < w
          dsimp [c]
          constructor <;> intro ht <;> linarith
        simp only [F,Set.indicator_apply,hw]
      have hcM : Measurable (fun w : Real => c+w) := by fun_prop
      have hChange := lintegral_map (μ := (volume : Measure Real)) hFm hcM
      rw [hm] at hChange
      rw [← lintegral_indicator measurableSet_Ioi,← hp,← hChange]
      exact lintegral_indicator measurableSet_Ioi tail
    simpa only [f,hJump] using hinner
  change (∫⁻ sh : NNReal × Real in Prod.snd ⁻¹' Icc (0:Real) x, _ ∂U) = _
  calc
    _ = ∫⁻ _ : NNReal × Real in Prod.snd ⁻¹' Icc (0:Real) x, c*T ∂U :=
      setLIntegral_congr_fun (measurable_snd measurableSet_Icc) (fun sh hsh => hInner sh.2 hsh)
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
        Measure.map_apply measurable_snd measurableSet_Icc]
      change c*T*U (Prod.snd ⁻¹' Icc 0 x) = c*U (Prod.snd ⁻¹' Icc 0 x)*T
      rw [mul_right_comm]


open Kyprianou.Ch07
theorem heavyRuinJointQuintupleRectangleEventV1
    {W : Type} [MeasurableSpace W] (P : Measure W)
    (X Xleft : NNReal → W → Real) (x alpha u v : Real)
    (hx : 0 < x) (ha : 0 < alpha) (hu : 0 < u)
    (hZero : ∀ᵐ w ∂P, X 0 w = 0) :
    let lifetime : W → WithTop NNReal := fun _ => ⊤
    P {w | Kyprianou.Ch05.PassageFinite X lifetime x w ∧
          u < Kyprianou.Ch05.passageOvershoot X lifetime x w / (x/alpha) ∧
          v < (-Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x w) w) / (x/alpha)} =
    P {w | let tau := Kyprianou.Ch05.passageFiniteTime X lifetime x w
          let g := lastMaximumContactBeforeUpcrossing X x w
          let high := maximumBeforeUpcrossing X x w
          Kyprianou.Ch05.PassageFinite X lifetime x w ∧
          tau-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
          X tau w-x ∈ Ioi (u*(x/alpha)) ∧ x-Xleft tau w ∈ Ioi (x+v*(x/alpha)) ∧
          x-high ∈ Icc (0:Real) x} := by
  dsimp only
  let death : W → WithTop NNReal := fun _ => ⊤
  have hd : 0 < x/alpha := div_pos hx ha
  have hU : 0 < u*(x/alpha) := mul_pos hu hd
  apply measure_congr
  filter_upwards [hZero] with w hw
  let t := Kyprianou.Ch05.passageFiniteTime X death x w
  let g := lastMaximumContactBeforeUpcrossing X x w
  let h := sSup {z : Real | ∃ r : NNReal, r < t ∧ z = X r w}
  change (Kyprianou.Ch05.PassageFinite X death x w ∧
      u < (X t w-x)/(x/alpha) ∧ v < (-Xleft t w)/(x/alpha)) =
    (Kyprianou.Ch05.PassageFinite X death x w ∧
      t-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
      X t w-x ∈ Ioi (u*(x/alpha)) ∧ x-Xleft t w ∈ Ioi (x+v*(x/alpha)) ∧
      x-h ∈ Icc (0:Real) x)
  apply propext
  constructor
  · rintro ⟨hf,hou,hov⟩
    have hu' : u*(x/alpha) < X t w-x := (lt_div_iff₀ hd).mp hou
    have hv' : v*(x/alpha) < -Xleft t w := (lt_div_iff₀ hd).mp hov
    have hXt : x < X t w := sub_pos.mp (hU.trans hu')
    have hX0 : X 0 w ≤ x := hw.symm ▸ hx.le
    obtain ⟨ht,_,hPre⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x hX0 t).1
      ⟨hf,rfl,hXt⟩
    have hBound : BddAbove {z : Real | ∃ r : NNReal, r < t ∧ z = X r w} :=
      ⟨x,by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr⟩
    have hz : 0 ≤ h := by
      have he := le_csSup hBound (show X 0 w ∈ {z : Real | ∃ r : NNReal, r < t ∧ z = X r w}
        from ⟨0,ht,rfl⟩)
      simpa [hw] using he
    have hhx : h ≤ x := csSup_le ⟨X 0 w,0,ht,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr)
    exact ⟨hf,trivial,trivial,hu',by change x+v*(x/alpha)<x-Xleft t w; linarith,
      ⟨sub_nonneg.mpr hhx,by linarith⟩⟩
  · rintro ⟨hf,_,_,hou,hov,_⟩
    refine ⟨hf,(lt_div_iff₀ hd).mpr hou,(lt_div_iff₀ hd).mpr ?_⟩
    change x+v*(x/alpha)<x-Xleft t w at hov
    linarith


theorem solution
    {W : Type} [MeasurableSpace W] (P : Measure W)
    (X Xleft : NNReal → W → Real) (Pi : Measure Real)
    (U Uhat : Measure (NNReal × Real)) (c : ENNReal)
    (hMap : Uhat.map Prod.snd = c • ((volume : Measure Real).restrict (Ici 0)))
    (hZero : ∀ᵐ w ∂P, X 0 w = 0)
    (hTail : ∀ z : Real, 0 < z → Pi (Ioi z) ≠ ⊤)
    (hQ : ∀ x a b : Real, 0 < x → 0 < a → 0 < b →
        P {w | let death : W → WithTop NNReal := fun _ => ⊤
          let tau := Kyprianou.Ch05.passageFiniteTime X death x w
          let g := lastMaximumContactBeforeUpcrossing X x w
          let high := maximumBeforeUpcrossing X x w
          Kyprianou.Ch05.PassageFinite X death x w ∧
          tau-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
          X tau w-x ∈ Ioi a ∧ x-Xleft tau w ∈ Ioi (x+b) ∧
          x-high ∈ Icc (0:Real) x} =
        ∫⁻ sh : NNReal × Real in {sh | 0 ≤ sh.2 ∧ sh.2 ≤ x},
          ∫⁻ tz : NNReal × Real in {tz | 0 ≤ tz.2},
          (if x-sh.2+tz.2 ∈ Ioi (x+b) then
            Pi {z : Real | 0 < z-(x-sh.2+tz.2) ∧ z-(x-sh.2+tz.2) ∈ Ioi a}
            else 0) ∂Uhat ∂U) :
    ∀ x alpha u v : Real, 0 < x → 0 < alpha → 0 < u → 0 < v →
    let lifetime : W → WithTop NNReal := fun _ => ⊤
    (P {w | Kyprianou.Ch05.PassageFinite X lifetime x w ∧
          u < Kyprianou.Ch05.passageOvershoot X lifetime x w / (x/alpha) ∧
          v < (-Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x w) w) / (x/alpha)}).toReal =
      (c.toReal * ((U.map Prod.snd) (Icc 0 x)).toReal) *
        (∫ z : Real in Ioi (x+u*(x/alpha)+v*(x/alpha)), (Pi (Ioi z)).toReal) := by
  intro x alpha u v hx ha hu hv
  dsimp only
  have hd : 0 < x/alpha := div_pos hx ha
  let a := u*(x/alpha)
  let b := v*(x/alpha)
  have hap : 0 < a := mul_pos hu hd
  have hbp : 0 < b := mul_pos hv hd
  rw [heavyRuinJointQuintupleRectangleEventV1 P X Xleft x alpha u v hx ha hu hZero]
  rw [hQ x a b hx hap hbp,
    quintupleTailWithLebesgueHeightMarginalV1 U Uhat Pi c hMap x a b hap hbp,
    ENNReal.toReal_mul,ENNReal.toReal_mul]
  have hMeas : Measurable (fun z : Real => Pi (Ioi z)) :=
    (show Antitone (fun z : Real => Pi (Ioi z)) from fun r s hrs =>
      measure_mono (Ioi_subset_Ioi hrs)).measurable
  have hFin : ∀ᵐ z ∂(volume : Measure Real).restrict (Ioi (x+a+b)), Pi (Ioi z) < ⊤ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (hTail z (show 0 < z from (by positivity : 0 < x+a+b).trans hz)).lt_top
  rw [integral_toReal hMeas.aemeasurable hFin]

