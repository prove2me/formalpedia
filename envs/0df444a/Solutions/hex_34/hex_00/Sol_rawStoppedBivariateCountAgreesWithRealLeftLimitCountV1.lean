-- Prove2me | solution 1 for rawStoppedBivariateCountAgreesWithRealLeftLimitCountV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:48:37.982411+00:00
-- url     : https://prove2.me/submissions/f3db1d5b-be73-459b-ba61-fc7516b410c2

import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Data.NNReal.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

/-- A measurable raw count, when evaluated on a positive real bivariate
path stopped at a lifetime, counts the actual real jump increments of
that path strictly before the lifetime. -/
theorem solution
    (X Y : NNReal → ℝ) (D : WithTop NNReal)
    (hX0 : X 0 = 0) (hY0 : Y 0 = 0) (hX : Monotone X) (hY : Monotone Y)
    (Xl Yl : NNReal → ℝ)
    (hL : ∀ s : NNReal, 0 < s →
      Tendsto X (𝓝[<] s) (𝓝 (Xl s)) ∧ Tendsto Y (𝓝[<] s) (𝓝 (Yl s)))
    (h : NNReal) (At : Set NNReal) (Ah : Set ℝ)
    (hsup : ∀ (f : NNReal → NNReal) (y s : NNReal), 0 < s →
      (s:WithTop NNReal) < D → Tendsto f (𝓝[<] s) (𝓝 y) →
      Monotone f →
      (⨆ r : NNReal, if r < s then
        (if (r:WithTop NNReal) < D then (f r:WithTop NNReal) else ⊤)
        else ⊥) = (y:WithTop NNReal)) :
    let p (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D then ((X s).toNNReal,(Y s).toNNReal) else (⊤,⊤)
    let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
    let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
    (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
        (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
        ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈
          (fun u : NNReal => (u:ℝ)) ⁻¹' Ah then (1:ENNReal) else 0) =
      ∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (s:WithTop NNReal) < D ∧
        X s-Xl s ∈ (fun u : NNReal => (u:ℝ)) '' At ∧
        Y s-Yl s ∈ Ah then (1:ENNReal) else 0 := by
  classical
  dsimp only
  let p (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D then ((X s).toNNReal,(Y s).toNNReal) else (⊤,⊤)
  let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
  let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
  apply tsum_congr
  intro s
  change (if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
      (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
      ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈
        (fun u : NNReal => (u:ℝ)) ⁻¹' Ah then (1:ENNReal) else 0) =
    if 0 < s ∧ s ≤ h ∧ (s:WithTop NNReal) < D ∧
      X s-Xl s ∈ (fun u : NNReal => (u:ℝ)) '' At ∧
      Y s-Yl s ∈ Ah then (1:ENNReal) else 0
  by_cases hs : 0 < s
  · by_cases hd : (s:WithTop NNReal) < D
    · have hR := hL s hs
      have hf : Tendsto Real.toNNReal (𝓝[<] (s:ℝ)) (𝓝[<] s) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · simpa using (continuous_real_toNNReal.tendsto (s:ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin (s := Iio (s:ℝ))] with a ha
          change a < (s:ℝ) at ha
          by_cases hz : 0 ≤ a
          · exact (Real.toNNReal_lt_iff_lt_coe hz).2 ha
          · rw [Real.toNNReal_of_nonpos (le_of_not_ge hz)]
            exact hs
      letI : (𝓝[<] (s:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
      letI : (𝓝[<] s).NeBot := hf.neBot
      have hXp (r : NNReal) : 0 ≤ X r := by rw [← hX0]; exact hX zero_le
      have hYp (r : NNReal) : 0 ≤ Y r := by rw [← hY0]; exact hY zero_le
      have hXl : 0 ≤ Xl s := ge_of_tendsto hR.1 (Eventually.of_forall hXp)
      have hYl : 0 ≤ Yl s := ge_of_tendsto hR.2 (Eventually.of_forall hYp)
      have hXX : Xl s ≤ X s := le_of_tendsto hR.1 (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hX (show r < s from hr).le)
      have hYY : Yl s ≤ Y s := le_of_tendsto hR.2 (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hY (show r < s from hr).le)
      have hx : xl s = ((Xl s).toNNReal:WithTop NNReal) := by
        simpa only [xl,p,apply_ite,Prod.fst] using
          hsup (fun r => (X r).toNNReal) (Xl s).toNNReal s hs hd
            (continuous_real_toNNReal.continuousAt.tendsto.comp hR.1)
            (fun a b hab => Real.toNNReal_le_toNNReal (hX hab))
      have hy : yl s = ((Yl s).toNNReal:WithTop NNReal) := by
        simpa only [yl,p,apply_ite,Prod.snd] using
          hsup (fun r => (Y r).toNNReal) (Yl s).toNNReal s hs hd
            (continuous_real_toNNReal.continuousAt.tendsto.comp hR.2)
            (fun a b hab => Real.toNNReal_le_toNNReal (hY hab))
      have hxD : ((((X s).toNNReal-(Xl s).toNNReal:NNReal):ℝ)) = X s-Xl s := by
        rw [NNReal.coe_sub (Real.toNNReal_le_toNNReal hXX),
          Real.coe_toNNReal _ (hXp _),Real.coe_toNNReal _ hXl]
      have hyD : ((((Y s).toNNReal-(Yl s).toNNReal:NNReal):ℝ)) = Y s-Yl s := by
        rw [NNReal.coe_sub (Real.toNNReal_le_toNNReal hYY),
          Real.coe_toNNReal _ (hYp _),Real.coe_toNNReal _ hYl]
      have hAt : (X s).toNNReal-(Xl s).toNNReal ∈ At ↔
          X s-Xl s ∈ (fun u : NNReal => (u:ℝ)) '' At := by
        rw [← hxD]
        exact ⟨fun hw => ⟨_,hw,rfl⟩, fun ⟨u,hu,he⟩ => (NNReal.coe_injective he) ▸ hu⟩
      have hp : p s = (((X s).toNNReal:WithTop NNReal),((Y s).toNNReal:WithTop NNReal)) :=
        if_pos hd
      have hXn : ((X s).toNNReal:WithTop NNReal) ≠ ⊤ := WithTop.coe_ne_top
      have hYn : ((Y s).toNNReal:WithTop NNReal) ≠ ⊤ := WithTop.coe_ne_top
      have hXLn : ((Xl s).toNNReal:WithTop NNReal) ≠ ⊤ := WithTop.coe_ne_top
      have hYLn : ((Yl s).toNNReal:WithTop NNReal) ≠ ⊤ := WithTop.coe_ne_top
      simp only [hp,hx,hy,Prod.fst,Prod.snd,WithTop.untopD_coe,mem_preimage,
        hs,hd,true_and,and_true,hyD,hAt]
      let a : Prop := s ≤ h ∧ X s-Xl s ∈ (fun u : NNReal => (u:ℝ)) '' At ∧ Y s-Yl s ∈ Ah
      let b : Prop := s ≤ h ∧ ((X s).toNNReal:WithTop NNReal) ≠ ⊤ ∧
        ((Y s).toNNReal:WithTop NNReal) ≠ ⊤ ∧ ((Xl s).toNNReal:WithTop NNReal) ≠ ⊤ ∧
        ((Yl s).toNNReal:WithTop NNReal) ≠ ⊤ ∧
        X s-Xl s ∈ (fun u : NNReal => (u:ℝ)) '' At ∧ Y s-Yl s ∈ Ah
      have he : b ↔ a := by
        constructor
        · rintro ⟨hH,_,_,_,_,hA,hAh⟩
          exact ⟨hH,hA,hAh⟩
        · rintro ⟨hH,hA,hAh⟩
          exact ⟨hH,hXn,hYn,hXLn,hYLn,hA,hAh⟩
      change (if b then (1:ENNReal) else 0) = if a then (1:ENNReal) else 0
      by_cases h : a
      · rw [if_pos (he.mpr h),if_pos h]
      · rw [if_neg (fun g => h (he.mp g)),if_neg h]
    · have hp : p s = (⊤,⊤) := if_neg hd
      rw [if_neg (fun h => h.2.2.1 (by rw [hp])),if_neg (fun h => hd h.2.2.1)]
  · simp only [hs,false_and,if_false]
