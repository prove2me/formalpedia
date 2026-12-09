-- Prove2me | solution 1 for Noba2021.Bridges.barrierPairDiscountPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:23:08.413741+00:00
-- url     : https://prove2.me/submissions/178ae69d-7d38-49f1-bfea-d14aa04c67f3

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_2a.hex_f5.Thm_Noba2021_Bridges_pairExitCashImplications
import Theorems.hex_05.hex_35.Thm_Noba2021_Bridges_discountedExitCashSandwich
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x e : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hx : 0 ≤ x) (he : 0 ≤ e)
    (hxe : x+e ≤ a) :
    let π := barrier M a x
    let ρ := barrier M a (x+e)
    let W (b : ℝ) (t : ℝ≥0) (ω : Ω) := b+M.X t ω
    let U (b : ℝ) (ω : Ω) :=
      if firstAbove (W b) a ω < firstBelow (W b) 0 ω then disc q (firstAbove (W b) a ω) else 0
    let D (b : ℝ) (ω : Ω) :=
      if firstBelow (W b) 0 ω < firstAbove (W b) a ω then disc q (firstBelow (W b) 0 ω) else 0
    ∀ᵐ ω ∂P,
      let L := discountedIntegral q (fun t => ρ.L t ω-π.L t ω)
      let R := discountedIntegral q (fun t => π.R t ω-ρ.R t ω)
      (ENNReal.ofReal (e*U x ω) ≤ L ∧ L ≤ ENNReal.ofReal (e*U (x+e) ω)) ∧
      (ENNReal.ofReal (e*D (x+e) ω) ≤ R ∧ R ≤ ENNReal.ofReal (e*D x ω)) := by
  dsimp only
  let π := barrier M a x
  let ρ := barrier M a (x+e)
  have hπ := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  have hρ := (Noba2021.reflection_exists P F M a (x+e) (Or.inl ha)).1
  have hGap := Noba2021.reserve_perturbation P F M a x e ha hx he hxe
  filter_upwards [hπ.1.2.2,hρ.1.2.2,hπ.2,hρ.2,M.levy.cadlag_ae,hGap] with ω p q' rp rq hX g
  let X : ℝ≥0 → ℝ := fun t => x + M.X t ω
  let W : ℝ≥0 → ℝ := fun t => x + e + M.X t ω
  let Y : ℝ → ℝ := fun t => if t < 0 then 0 else X t.toNNReal
  let Z : ℝ → ℝ := fun t => if t < 0 then 0 else W t.toNNReal
  obtain ⟨L₁,R₁,hL₁,hR₁,hCash₁,h1,hU₁,hD₁,_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle X _ _ a ha.le p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 rp.1 rp.2.1 rp.2.2.1 rp.2.2.2
  obtain ⟨L₂,R₂,hL₂,hR₂,hCash₂,h2,hU₂,hD₂,_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle W _ _ a ha.le q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1
      q'.2.2.2.2.1 q'.2.2.2.2.2 rq.1 rq.2.1 rq.2.2.1 rq.2.2.2
  have hY := Noba2021.Bridges.initialAtomPathHyp (fun t => M.X t ω) hX x a ha
  have hZ := Noba2021.Bridges.initialAtomPathHyp (fun t => M.X t ω) hX (x+e) a ha
  have hx0 : M.X 0 ω = 0 := congrFun M.levy.start_zero ω
  have ydef (t : ℝ≥0) : Y (t:ℝ) = X t := by simp [Y,t.coe_nonneg.not_gt]
  have zdef (t : ℝ≥0) : Z (t:ℝ) = W t := by simp [Z,t.coe_nonneg.not_gt]
  have hYr (t : ℝ≥0) : ContinuousWithinAt (fun s : ℝ≥0 => Y (s:ℝ)) (Ici t) t := by
    simp_rw [ydef]
    exact continuousWithinAt_const.add (hX t).1
  have hZr (t : ℝ≥0) : ContinuousWithinAt (fun s : ℝ≥0 => Z (s:ℝ)) (Ici t) t := by
    simp_rw [zdef]
    exact continuousWithinAt_const.add (hX t).1
  have hy0 : Y 0 ∈ Icc 0 a := by
    simpa [Y,X,hx0] using (show x ∈ Icc (0:ℝ) a from ⟨hx,by linarith⟩)
  have hz0 : Z 0 ∈ Icc 0 a := by
    simpa [Z,W,hx0] using (show x+e ∈ Icc (0:ℝ) a from ⟨by linarith,hxe⟩)
  have hshift (t : ℝ) (ht : 0 ≤ t) : Z t = Y t+e := by
    simp only [Y,Z,ht.not_gt,if_false,X,W]; ring
  have hneg : (∀ t < 0, Y t ∈ Icc 0 a) ∧ (∀ t < 0, Z t ∈ Icc 0 a) :=
    ⟨fun t ht => by simp [Y,ht,ha.le],fun t ht => by simp [Z,ht,ha.le]⟩
  have order (t : ℝ) (ht : 0 ≤ t) :
      (Y t-L₁ t+R₁ t ≤ Z t-L₂ t+R₂ t) ∧ L₁ t ≤ L₂ t ∧ R₂ t ≤ R₁ t := by
    have H := g.2.2 t.toNNReal
    have h₁ := hCash₁ t.toNNReal
    have h₂ := hCash₂ t.toNNReal
    rw [Real.coe_toNNReal _ ht] at h₁ h₂
    simpa only [Y,Z,ht.not_gt,if_false,X,W,h₁.1,h₁.2,h₂.1,h₂.2,reserve] using
      (show reserve M x π t.toNNReal ω ≤ reserve M (x+e) ρ t.toNNReal ω ∧
        π.L t.toNNReal ω ≤ ρ.L t.toNNReal ω ∧ ρ.R t.toNNReal ω ≤ π.R t.toNNReal ω from
        ⟨sub_nonneg.mp H.2.2.1,sub_nonneg.mp H.1.1,sub_nonneg.mp H.2.1.1⟩)
  have E := Noba2021.Bridges.pairExitCashImplications Y Z a e ha hy0 hz0 hneg.1 hneg.2 hY hZ hYr hZr hshift
    L₁ R₁ L₂ R₂ hL₁ hR₁ hL₂ hR₂ h1 h2 hU₁ hU₂ hD₁ hD₂
    (fun t ht => (order t ht).1) (fun t ht => (order t ht).2.1) (fun t ht => (order t ht).2.2)
  dsimp only at E
  simp only [ydef,zdef,(hCash₁ _).1,(hCash₁ _).2,(hCash₂ _).1,(hCash₂ _).2] at E
  have above (b : ℝ) : firstAbove (fun t (_ : Unit) => b+M.X t ω) a () =
      firstAbove (fun t w => b+M.X t w) a ω := rfl
  have below (b : ℝ) : firstBelow (fun t (_ : Unit) => b+M.X t ω) 0 () =
      firstBelow (fun t w => b+M.X t w) 0 ω := rfl
  dsimp only [X,W] at E
  simp only [above,below] at E
  exact ⟨Noba2021.Bridges.discountedExitCashSandwich (fun t => ρ.L t ω-π.L t ω)
    g.1 (g.2.2 0).1.1 (fun t => (q'.2.2.2.2.1 t).sub (p.2.2.2.2.1 t))
    q hq e he (fun t => (g.2.2 t).1.2) _ _ _ _ E.1.1 E.1.2.1 E.1.2.2,
    Noba2021.Bridges.discountedExitCashSandwich (fun t => π.R t ω-ρ.R t ω)
      g.2.1 (g.2.2 0).2.1.1 (fun t => (p.2.2.2.2.2 t).sub (q'.2.2.2.2.2 t))
      q hq e he (fun t => (g.2.2 t).2.1.2) _ _ _ _ E.2.1 E.2.2.1 E.2.2.2⟩
