-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalFrozenTerminalMeshTendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:58:05.361686+00:00
-- url     : https://prove2.me/submissions/cabe9701-e968-4f5e-bddc-775b9e624f37

import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Theorems.hex_43.hex_38.Thm_Noba2018_Periodic_right_closed_cell_endpoints_tendsto
import Mathlib.Tactic.Linarith
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open MeasureTheory Set Filter Topology AvramDividend.Classical
open Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}
private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)
private theorem rightLimit_le_later
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {s t : ℝ≥0} (hst : s < t) :
    rightLimit D s ω ≤ D t ω := by
  unfold rightLimit
  exact ciInf_le ⟨D s ω, by
    rintro _ ⟨u, rfl⟩
    exact hD.2.1 ω u.property.le⟩ (⟨t, hst⟩ : Ioi s)
private theorem classicalRightLimitTendstoPrepayment
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => rightLimit D s ω) (𝓝[<] t) (𝓝 (D t ω)) := by
  have hleft : Tendsto (fun s : ℝ≥0 => D s ω) (𝓝[<] t) (𝓝 (D t ω)) :=
    (hD.2.2.1 ω t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    filter_upwards [(tendsto_order.1 hleft).1 l hl] with s hs
    exact hs.trans_le (at_le_rightLimit D hD ω s)
  · intro u hu
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (rightLimit_le_later D hD ω hs).trans_lt hu
private theorem classicalFrozenTerminalExcessTendstoZero
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q : ℝ) (hD : IsAdmissible X x D) (ω : Ω) (θ : ℝ≥0)
    (hθ : 0 < θ) (hδ : 0 ≤ δ) (hR : x + δ + X.X θ ω ≤ R)
    (a b : ℕ → ℝ≥0) (ha : Tendsto a atTop (𝓝[<] θ))
    (hb : Tendsto b atTop (𝓝[Ici θ] θ))
    (w : ℝ → ℝ) (hw : Differentiable ℝ w)
    (hw' : ∀ z ∈ Icc 0 R, 1 ≤ deriv w z) :
    let A := classicalFrozenPaid X D x ω θ
    Tendsto (fun m => max 0
      (Real.exp (-(q * (b m : ℝ))) *
        (A (b m) - A (a m) +
          (w (x + δ + X.X (b m) ω - A (b m)) -
           w (x + δ + X.X (b m) ω - A (a m)))))) atTop (𝓝 0) := by
  let A := classicalFrozenPaid X D x ω θ
  let B := if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω
    then rightLimit D θ ω else D θ ω
  let C := x + δ + X.X θ ω
  have haLt : ∀ᶠ m in atTop, a m < θ := by
    simpa only [mem_Iio] using (tendsto_nhdsWithin_iff.mp ha).2
  have hbLe : ∀ᶠ m in atTop, θ ≤ b m := by
    simpa only [mem_Ici] using (tendsto_nhdsWithin_iff.mp hb).2
  have hAleft : Tendsto (fun m => A (a m)) atTop (𝓝 (D θ ω)) := by
    refine ((classicalRightLimitTendstoPrepayment D hD.1 ω θ).comp ha).congr' ?_
    filter_upwards [haLt] with m hm
    simp [A,classicalFrozenPaid,hm]
  have hAright : Tendsto (fun m => A (b m)) atTop (𝓝 B) := by
    refine (tendsto_const_nhds (x := B)).congr' ?_
    filter_upwards [hbLe] with m hm
    simp [A,B,classicalFrozenPaid,not_lt_of_ge hm]
  have hX : Tendsto (fun m => x + δ + X.X (b m) ω) atTop (𝓝 C) := by
    exact tendsto_const_nhds.add ((X.rightCont ω θ).tendsto.comp hb)
  have he : Tendsto (fun m => Real.exp (-(q * (b m : ℝ)))) atTop
      (𝓝 (Real.exp (-(q * (θ : ℝ))))) := by
    have hc : Continuous (fun t : ℝ≥0 => Real.exp (-(q * (t : ℝ)))) :=
      Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).neg)
    exact (hc.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp hb).1)
  have hl : B - D θ ω + (w (C - B) - w (C - D θ ω)) ≤ 0 := by
    dsimp only [B]
    split_ifs with h
    · have hDB : D θ ω ≤ rightLimit D θ ω := at_le_rightLimit D hD.1 ω θ
      have hD0 : 0 ≤ D θ ω := by
        simpa [hD.1.1 ω] using hD.1.2.1 ω (show (0 : ℝ≥0) ≤ θ by positivity)
      have hfund := hD.2 ω θ h
      change rightLimit D θ ω - D θ ω ≤ x + X.X θ ω - D θ ω at hfund
      have hpost0 : 0 ≤ C - rightLimit D θ ω := by dsimp [C]; linarith
      have hpreR : C - D θ ω ≤ R := by dsimp [C]; linarith
      have hpostpre : C - rightLimit D θ ω ≤ C - D θ ω := by linarith
      have hsec := (convex_Icc 0 R).mul_sub_le_image_sub_of_le_deriv
        hw.continuous.continuousOn hw.differentiableOn
        (fun z hz => hw' z (interior_subset hz))
        _ ⟨hpost0,hpostpre.trans hpreR⟩ _ ⟨hpost0.trans hpostpre,hpreR⟩ hpostpre
      rw [one_mul] at hsec
      linarith
    · simp
  have hWl : Tendsto (fun m => w (x + δ + X.X (b m) ω - A (a m))) atTop
      (𝓝 (w (C - D θ ω))) := hw.continuous.continuousAt.tendsto.comp (hX.sub hAleft)
  have hWr : Tendsto (fun m => w (x + δ + X.X (b m) ω - A (b m))) atTop
      (𝓝 (w (C - B))) := hw.continuous.continuousAt.tendsto.comp (hX.sub hAright)
  have hExpr := he.mul ((hAright.sub hAleft).add (hWr.sub hWl))
  have hfactor := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-(q * (θ : ℝ)))) hl
  simpa only [max_eq_left hfactor] using (tendsto_const_nhds (x := (0 : ℝ))).max hExpr
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q M : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hD : IsAdmissible X x D) (ω : Ω) (θ : ℝ≥0)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ t ≤ θ, x + X.X t ω ≤ R)
    (w : ℝ → ℝ) (hw : Differentiable ℝ w) (hMono : Monotone w)
    (hw' : ∀ z ∈ Icc 0 (R+δ), 1 ≤ deriv w z) (hM : ∀ z, ‖w z‖ ≤ M)
    (u : ℕ → ℕ → ℝ≥0) (k : ℕ → ℕ) (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hu0 : ∀ m, u m 0 = 0)
    (hCover : ∀ m, θ ≤ u m (k m))
    (hPred : ∀ m, 0 < k m → u m (k m - 1) < θ)
    (hW : ∀ m i, u m (i+1) ≤ u m i + Δ m) :
    let A := classicalFrozenPaid X D x ω θ
    let a := fun m => u m (k m-1)
    let b := fun m => u m (k m)
    let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
    let Z := fun t => x + δ + X.X t ω - A t
    let T := fun m => E (b m) * w (Z (b m))
    let J := fun m => if k m = 0 then 0 else max 0
      (E (b m) * (A (b m)-A (a m) +
        (w (Z (b m)) - w (x + δ + X.X (b m) ω - A (a m)))))
    (∀ m, ‖T m‖ ≤ M ∧ ‖J m‖ ≤ R) ∧ Tendsto T atTop (𝓝 (E θ * w (Z θ))) ∧
      Tendsto J atTop (𝓝 0) := by
  let A := classicalFrozenPaid X D x ω θ
  let a := fun m => u m (k m-1)
  let b := fun m => u m (k m)
  let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
  let Z := fun t => x + δ + X.X t ω - A t
  let T := fun m => E (b m) * w (Z (b m))
  let J := fun m => if k m = 0 then 0 else max 0
    (E (b m) * (A (b m)-A (a m) +
      (w (Z (b m)) - w (x + δ + X.X (b m) ω - A (a m)))))
  change (∀ m, ‖T m‖ ≤ M ∧ ‖J m‖ ≤ R) ∧ Tendsto T atTop (𝓝 (E θ * w (Z θ))) ∧
     Tendsto J atTop (𝓝 0)
  obtain ⟨hAM,hAB⟩ := classicalFrozenPaidMonoCapV2 X D x R hD ω θ hθ hR
  have hR0 : 0 ≤ R := (hAB 0).1.trans (hAB 0).2
  have hE (t : ℝ≥0) : 0 ≤ E t ∧ E t ≤ 1 :=
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.2)⟩
  have hZ (m : ℕ) : A (b m) = A θ := by
    have H := hCover m
    change θ ≤ b m at H
    simp [A,classicalFrozenPaid,not_lt_of_ge H]
  have hWidth' (m : ℕ) : b m ≤ θ + Δ m := by
    by_cases h : k m = 0
    · simp [b,h,hu0]
    · have hpos := Nat.pos_of_ne_zero h
      have hh := hW m (k m-1)
      have hidx : k m - 1 + 1 = k m := by omega
      rw [hidx] at hh
      exact hh.trans (add_le_add_left (hPred m hpos).le _)
  have hbt : Tendsto b atTop (𝓝 θ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := θ)).add hΔ) hCover hWidth'
  have hbr : Tendsto b atTop (𝓝[Ici θ] θ) :=
    tendsto_nhdsWithin_iff.2 ⟨hbt,Eventually.of_forall hCover⟩
  have hZt : Tendsto (fun m => Z (b m)) atTop (𝓝 (Z θ)) := by
    dsimp only [Z]
    simp_rw [hZ]
    exact (tendsto_const_nhds.add ((X.rightCont ω θ).tendsto.comp hbr)).sub tendsto_const_nhds
  refine ⟨?_,?_,?_⟩
  · intro m
    constructor
    · rw [show T m = E (b m)*w (Z (b m)) from rfl, norm_mul,
        Real.norm_eq_abs,abs_of_nonneg (hE _).1]
      exact (mul_le_mul_of_nonneg_right (hE _).2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hM _)
    · by_cases hkm : k m = 0
      · simpa only [J,if_pos hkm,norm_zero] using hR0
      · have hk := Nat.pos_of_ne_zero hkm
        have hab : a m ≤ b m := ((hPred m hk).le.trans (hCover m))
        have htest := hMono (show Z (b m) ≤ x+δ+X.X (b m) ω-A (a m) from
          sub_le_sub_left (hAM hab) _)
        have hrow :
            A (b m)-A (a m)+(w (Z (b m))-w (x+δ+X.X (b m) ω-A (a m))) ≤ R :=
          by linarith [(hAB (a m)).1,(hAB (b m)).2]
        have hprod := (mul_le_mul_of_nonneg_left hrow (hE (b m)).1).trans
          ((mul_le_mul_of_nonneg_right (hE (b m)).2 hR0).trans_eq (one_mul _))
        have H := max_le hR0 hprod
        have hJ0 : 0 ≤ J m := by dsimp only [J]; rw [if_neg hkm]; exact le_max_left _ _
        rw [Real.norm_eq_abs,abs_of_nonneg hJ0]
        simpa only [J,if_neg hkm] using H
  · have hEc : Continuous E := by fun_prop
    exact (hEc.continuousAt.tendsto.comp hbt).mul (hw.continuous.continuousAt.tendsto.comp hZt)
  · by_cases h : θ = 0
    · have hk (m : ℕ) : k m = 0 := by
        by_contra hm
        exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ a m by positivity))
          (by simpa only [h] using hPred m (Nat.pos_of_ne_zero hm))
      simpa only [J,hk,if_pos] using (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto _ atTop _)
    · have hp : 0 < θ := pos_of_ne_zero h
      have hk (m : ℕ) : 0 < k m := by
        refine Nat.pos_of_ne_zero ?_
        intro hkm
        exact (not_le_of_gt hp) (by simpa only [hkm,hu0] using hCover m)
      have hB (m : ℕ) : u m (k m-1+1) = b m := by
        dsimp only [b]
        obtain H := hk m
        congr 1 <;> omega
      have hABlim := Noba2018.Periodic.right_closed_cell_endpoints_tendsto
        u Δ hΔ hW θ (fun m => k m-1) (fun m => ⟨hPred m (hk m), (hCover m).trans_eq (hB m).symm⟩)
      have hRl : x + δ + X.X θ ω ≤ R+δ := by linarith [hR θ le_rfl]
      have hJ' := classicalFrozenTerminalExcessTendstoZero X D x δ (R+δ) q hD ω θ
        hp hδ hRl a b hABlim.1 hbr w hw hw'
      have hne (m : ℕ) : k m ≠ 0 := (hk m).ne'
      simpa only [J,hne,if_false,E,Z,neg_mul] using hJ'
