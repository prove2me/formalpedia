-- Prove2me | solution 1 for NullConeGravity.finite_cutoff_clock_resolvent
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:03:31.101919+00:00
-- url     : https://prove2.me/submissions/32f8145e-622c-4007-9cb8-175d1459a7e1

import Theorems.hex_51.hex_91.Thm_NullConeGravity_cutoff_clock_form_bounds
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory NullConeGravity Set Filter
open scoped InnerProductSpace

noncomputable section

local instance realInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℝ H := InnerProductSpace.complexToReal

variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ] {ε : ℝ}

private abbrev coordinate (D : FixedAreaClockSector μ ε H) :
    H →ₗ[ℂ] D.formDomain := (CFC.sqrt D.totalDensity).toLinearMap.rangeRestrict

private theorem inverse_coordinate (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1) (x : H) :
    D.inverseDensityRoot (coordinate D x) = x := by
  have h := cutoff_clock_form_bounds D he 0 le_rfl
  exact h.2.2.1 ((h.2.2.2.2 (coordinate D x)).1)

private abbrev clockMeasure (μ : Measure Y) (ε : ℝ) :=
  μ.prod (volume.restrict (Ioc ε 1))

private def field (D : FixedAreaClockSector μ ε H) (k : ℝ) (x : H) (p : Y × ℝ) : H :=
  (CFC.sqrt (cfc (cutoffClockSymbol k) (D.heat p.1 p.2))) (D.density p.1 x)

omit [CompleteSpace H] in
private theorem root_add (R : H →ₗ.[ℂ] H) {x y : H} (hx : x ∈ R.domain) (hy : y ∈ R.domain) :
    angularRootAction R (x + y) = angularRootAction R x + angularRootAction R y := by
  classical
  simp only [angularRootAction, dif_pos hx, dif_pos hy, dif_pos (R.domain.add_mem hx hy)]
  exact R.toFun.map_add ⟨x,hx⟩ ⟨y,hy⟩

omit [CompleteSpace H] in
private theorem root_smul (R : H →ₗ.[ℂ] H) (t : ℂ) {x : H} (hx : x ∈ R.domain) :
    angularRootAction R (t • x) = t • angularRootAction R x := by
  classical
  simp only [angularRootAction, dif_pos hx, dif_pos (R.domain.smul_mem t hx)]
  exact R.toFun.map_smul t ⟨x,hx⟩

omit [IsFiniteMeasure μ] in
private theorem field_add (D : FixedAreaClockSector μ ε H) (k : ℝ) (x y : H) :
    ∀ᵐ p ∂clockMeasure μ ε, field D k (x+y) p = field D k x p + field D k y p := by
  have h : ∀ᵐ z ∂μ, D.density z (x+y) = D.density z x + D.density z y := by
    filter_upwards [D.squareDomain x,D.squareDomain y] with z hx hy
    unfold FixedAreaClockSector.density angularDensityAction
    rw [root_add _ hx.1 hy.1, root_add _ hx.2 hy.2]
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := volume.restrict (Ioc ε 1))).tendsto_ae h] with p hp
  change D.density p.1 (x+y) = D.density p.1 x + D.density p.1 y at hp
  simp only [field, hp, map_add]

omit [IsFiniteMeasure μ] in
private theorem field_smul (D : FixedAreaClockSector μ ε H) (k t : ℝ) (x : H) :
    ∀ᵐ p ∂clockMeasure μ ε, field D k (t • x) p = t • field D k x p := by
  let s := algebraMap ℝ ℂ t
  have h : ∀ᵐ z ∂μ, D.density z (s • x) = s • D.density z x := by
    filter_upwards [D.squareDomain x] with z hx
    unfold FixedAreaClockSector.density angularDensityAction
    rw [root_smul _ s hx.1, root_smul _ s hx.2]
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := volume.restrict (Ioc ε 1))).tendsto_ae h] with p hp
  change D.density p.1 (s • x) = s • D.density p.1 x at hp
  change field D k (s • x) p = s • field D k x p
  simp only [field, hp, map_smul]

private theorem field_sq_integrable (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    (k : ℝ) (hk : 0 ≤ k) (x : H) :
    Integrable (fun p => ‖field D k x p‖^2) (clockMeasure μ ε) := by
  have h := ((cutoff_clock_form_bounds D he k hk).2.2.2.2 (coordinate D x)).2.1
  rw [inverse_coordinate D he] at h
  exact h

/-- Polarization uses only the measurable scalar energies supplied by the sector. -/
private theorem field_pair_integrable (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    (k : ℝ) (hk : 0 ≤ k) (x y : H) :
    Integrable (fun p => inner ℝ (field D k x p) (field D k y p)) (clockMeasure μ ε) := by
  have h := field_sq_integrable D he k hk
  apply ((((h (x+y)).sub (h x)).sub (h y)).div_const 2).congr
  filter_upwards [field_add D k x y] with p hp
  simp only [Pi.sub_apply, hp]
  linarith [norm_add_sq_real (field D k x p) (field D k y p)]

private def pairing (D : FixedAreaClockSector μ ε H) (k : ℝ) (x y : H) : ℝ :=
  ∫ p, inner ℝ (field D k x p) (field D k y p) ∂clockMeasure μ ε

omit [IsFiniteMeasure μ] in
private theorem pairing_symm (D : FixedAreaClockSector μ ε H) (k : ℝ) (x y : H) :
    pairing D k x y = pairing D k y x := by
  unfold pairing
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => real_inner_comm _ _

private def energyBilin (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    (k : ℝ) (hk : 0 ≤ k) : H →ₗ[ℝ] H →ₗ[ℝ] ℝ := by
  have add (x y z : H) : pairing D k (x+y) z = pairing D k x z + pairing D k y z := by
    unfold pairing
    rw [← integral_add (field_pair_integrable D he k hk x z) (field_pair_integrable D he k hk y z)]
    apply integral_congr_ae
    filter_upwards [field_add D k x y] with p hp
    simp only [hp, inner_add_left]
  have scale (t : ℝ) (x y : H) : pairing D k (t • x) y = t • pairing D k x y := by
    unfold pairing
    rw [smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [field_smul D k t x] with p hp
    simp only [hp, real_inner_smul_left]
  exact LinearMap.mk₂ ℝ (pairing D k) add scale
    (fun x y z => by rw [pairing_symm D k x, add, pairing_symm D k y x, pairing_symm D k z x])
    (fun t x y => by rw [pairing_symm D k x, scale, pairing_symm D k y x])

private theorem energy_diagonal (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    (k : ℝ) (hk : 0 ≤ k) (x : H) :
    energyBilin D he k hk x x = cutoffClockForm D k (coordinate D x) := by
  change pairing D k x x = _
  simp only [pairing, real_inner_self_eq_norm_sq, cutoffClockForm, inverse_coordinate D he]
  rfl

/-- For a symmetric positive real form its diagonal bound controls both arguments. -/
private theorem bilin_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (symm : ∀ x y, B x y = B y x)
    (pos : ∀ x, 0 ≤ B x x) {C : ℝ} (diag : ∀ x, B x x ≤ C * ‖x‖^2)
    (x y : E) : ‖B x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  have unit_bound (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖B u v‖ ≤ C := by
    have hplus := pos (u+v)
    have hminus := pos (u-v)
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, ← symm u v] at hplus hminus
    have h₁ := diag u
    have h₂ := diag v
    rw [hu,one_pow,mul_one] at h₁
    rw [hv,one_pow,mul_one] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  let u := ‖x‖⁻¹ • x
  let v := ‖y‖⁻¹ • y
  have unit_of (z : E) (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have unscale (z : E) (hz : z ≠ 0) : ‖z‖ • (‖z‖⁻¹ • z) = z := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  calc
    ‖B x y‖ = ‖B (‖x‖ • u) (‖y‖ • v)‖ := by rw [unscale x hx, unscale y hy]
    _ = ‖x‖ * (‖y‖ * ‖B u v‖) := by
      simp only [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      ring
    _ ≤ ‖x‖ * (‖y‖ * C) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (unit_bound u v (unit_of x hx) (unit_of y hy)) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

/-- In inverse-density coordinates the lower bound in (C.11) is coercive.
Solve the weak equation on the underlying real Hilbert space. -/
private theorem solve_form (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    (he' : ε < 1) (k L : ℝ) (hk : 0 ≤ k) (hL : 0 < L) (Ω : H) :
    ∃ u : H, ∀ x : H,
      inner ℝ (coordinate D u : H) (coordinate D x : H) + energyBilin D he k hk u x / L =
        inner ℝ Ω (coordinate D x : H) := by
  let A := (CFC.sqrt D.totalDensity).restrictScalars ℝ
  let e := energyBilin D he k hk
  let B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
    (innerₗ H).compl₁₂ A.toLinearMap A.toLinearMap + L⁻¹ • e
  have app (x y : H) : B x y = inner ℝ (A x) (A y) + e x y / L := by
    change inner ℝ (A x) (A y) + L⁻¹ * e x y = _
    rw [div_eq_inv_mul]
  have symm (x y : H) : B x y = B y x := by
    rw [app,app, real_inner_comm (A y) (A x)]
    change _ + pairing D k x y / L = _ + pairing D k y x / L
    rw [pairing_symm D k x y]
  let K := (1-ε)*D.area
  have hK : 0 < K := mul_pos (sub_pos.mpr he') D.area_pos
  have bounds (x : H) : K * ‖x‖^2 ≤ e x x ∧ e x x ≤ K * Real.exp k * ‖x‖^2 := by
    have h := ((cutoff_clock_form_bounds D he k hk).2.2.2.2 (coordinate D x)).2.2
    rwa [inverse_coordinate D he, ← energy_diagonal D he k hk] at h
  have lower (x : H) : (K/L)*‖x‖*‖x‖ ≤ B x x := by
    rw [app,real_inner_self_eq_norm_sq]
    calc
      _ = (K * ‖x‖^2)/L := by ring
      _ ≤ e x x / L := div_le_div_of_nonneg_right (bounds x).1 hL.le
      _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  let C := ‖A‖^2 + K * Real.exp k / L
  have upper (x : H) : B x x ≤ C * ‖x‖^2 := by
    rw [app, real_inner_self_eq_norm_sq]
    have ha := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 (A.le_opNorm x)
    have hq := div_le_div_of_nonneg_right (bounds x).2 hL.le
    calc
      _ ≤ (‖A‖ * ‖x‖)^2 + (K * Real.exp k * ‖x‖^2)/L := add_le_add ha hq
      _ = _ := by dsimp only [C]; ring
  have bound := bilin_bound B symm (fun x => (by positivity : 0 ≤ K/L*‖x‖*‖x‖).trans (lower x)) upper
  let Bc := B.mkContinuous₂ C bound
  have coercive : IsCoercive Bc := ⟨K/L,div_pos hK hL,lower⟩
  let T := coercive.continuousLinearEquivOfBilin
  let u := T.symm (A.adjoint Ω)
  refine ⟨u, fun x => ?_⟩
  calc
    _ = B u x := (app u x).symm
    _ = inner ℝ (T u) x := (coercive.continuousLinearEquivOfBilin_apply u x).symm
    _ = inner ℝ (A.adjoint Ω) x := by rw [show T u = A.adjoint Ω from T.apply_symm_apply _]
    _ = _ := A.adjoint_inner_left x Ω

theorem solution {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ]
    {ε : ℝ} (D : FixedAreaClockSector μ ε H) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (k L : ℝ) (hk : 0 ≤ k) (hL : 0 < L) (Ω : H) (hΩ : ‖Ω‖ = 1) :
    ∃ r : D.formDomain,
      (∀ y : D.formDomain, ‖(y : H) - Ω‖ ^ 2 + cutoffClockForm D k y / L =
        (1 - (inner ℂ Ω (r : H)).re) + ‖(y : H) - (r : H)‖ ^ 2 +
          cutoffClockForm D k (y - r) / L) ∧
      (∀ y : D.formDomain,
        let F := fun v : D.formDomain => ‖(v : H) - Ω‖ ^ 2 + cutoffClockForm D k v / L
        F r ≤ F y ∧ (F y = F r ↔ y = r)) := by
  let he : ε ∈ Icc 0 1 := ⟨hε₀,hε₁.le⟩
  let e := energyBilin D he k hk
  obtain ⟨u,weak⟩ := solve_form D he hε₁ k L hk hL Ω
  let r := coordinate D u
  have recover (y : D.formDomain) : coordinate D (D.inverseDensityRoot y) = y := by
    apply Subtype.ext
    exact ((cutoff_clock_form_bounds D he k hk).2.2.2.2 y).1
  have symm (x z : H) : e x z = e z x := pairing_symm D k x z
  have ident (y : D.formDomain) : ‖(y:H) - Ω‖^2 + cutoffClockForm D k y / L =
      (1-(inner ℂ Ω (r:H)).re) + ‖(y:H)-(r:H)‖^2 + cutoffClockForm D k (y-r)/L := by
    let x := D.inverseDensityRoot y
    have hxy : coordinate D x = y := recover y
    have hdiff : coordinate D (x-u) = y-r := by rw [map_sub,hxy]
    have cross := weak x
    have self := weak u
    change inner ℝ (r:H) (coordinate D x:H) + e u x / L = inner ℝ Ω (coordinate D x:H) at cross
    change inner ℝ (r:H) (r:H) + e u u / L = inner ℝ Ω (r:H) at self
    rw [hxy] at cross
    rw [real_inner_self_eq_norm_sq] at self
    have ex : cutoffClockForm D k y = e x x := by
      rw [← hxy]
      exact (energy_diagonal D he k hk x).symm
    have ed : cutoffClockForm D k (y-r) = e x x - e u x - (e x u - e u u) := by
      rw [← hdiff, ← energy_diagonal D he k hk]
      change e (x-u) (x-u) = _
      simp only [map_sub, LinearMap.sub_apply]
    rw [ex,ed, symm x u, norm_sub_sq_real, norm_sub_sq_real, hΩ, one_pow]
    change _ = (1-inner ℝ Ω (r:H)) + _ + _
    rw [real_inner_comm Ω (y:H), real_inner_comm (r:H) (y:H)]
    simp only [sub_div]
    linarith only [cross,self]
  refine ⟨r,ident,fun y => ?_⟩
  let F := fun v : D.formDomain => ‖(v:H)-Ω‖^2 + cutoffClockForm D k v / L
  have qnonneg (v : D.formDomain) : 0 ≤ cutoffClockForm D k v :=
    integral_nonneg fun _ => sq_nonneg _
  have qzero : cutoffClockForm D k 0 = 0 := by
    apply le_antisymm _ (qnonneg _)
    simpa using ((cutoff_clock_form_bounds D he k hk).2.2.2.2 0).2.2.2
  have hr : F r = 1 - (inner ℂ Ω (r:H)).re := by
    simpa only [F,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,qzero,zero_div] using ident r
  have hy : F y = F r + ‖(y:H)-(r:H)‖^2 + cutoffClockForm D k (y-r)/L := by
    rw [hr]; exact ident y
  have hrest := div_nonneg (qnonneg (y-r)) hL.le
  change F r ≤ F y ∧ (F y = F r ↔ y = r)
  refine ⟨by linarith [sq_nonneg ‖(y:H)-(r:H)‖], ⟨?_,fun h => h ▸ rfl⟩⟩
  intro h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖(y:H)-(r:H)‖, norm_nonneg ((y:H)-(r:H))]
