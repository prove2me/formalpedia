-- Prove2me | solution 1 for NullConeClock.radial_weyl_focusing_diverges
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:44:28.472084+00:00
-- url     : https://prove2.me/submissions/ca2f6098-3934-4bfd-9379-c79135e8603c

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Theorems.hex_87.hex_0e.Thm_NullConeClock_two_smearing_gram_and_bracket
import Theorems.hex_f8.hex_84.Thm_NullConeClock_weighted_radial_smearing_estimates
import Theorems.hex_e3.hex_44.Thm_NullConeClock_orthonormal_cell_form_lower_bound
import Theorems.hex_bc.hex_c7.Thm_NullConeClock_zero_point_focusing_radial_lower_bound

open Real intervalIntegral Finset Filter
open scoped Topology

-- BEGIN SOLUTION HELPERS
private theorem normalized_growth {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε L ℏ κ : ℝ)
    (hε : 0 < ε) (hL : ε < L) (hℏ : 0 < ℏ) (hκ : 0 < κ) (ψ : H) (hψ : ψ ≠ 0)
    (x y : (N : ℕ) → Fin N → E) (T : E → H) (Tsub : ∀ u v, T (u-v) = T u-T v)
    (Tsmul : ∀ (r : ℝ) u, T (r • u) = (r : ℂ) • T u) (Q : ℕ → ℝ) :
    let u := fun x : ℝ => Real.sin (Real.pi*x)^2 * Real.sin (2*Real.pi*x)
    let v := fun x : ℝ => Real.sin (Real.pi*x)^2 * (Real.cos (2*Real.pi*x)+1/2)
    let M := fun (n : ℕ) (f : ℝ → ℝ) (r : ℝ) => ∫ x in (0:ℝ)..1, (1+r*(x-1/2))^n * f x
    let a := M 3 (fun x => u x^2)
    let b := M 3 (fun x => u x * v x)
    let d := M 3 (fun x => v x^2)
    let D := fun r => a r * d r - (b r)^2
    let K := fun r => M 2 (fun x => deriv u x * v x) r + r*M 1 (fun x => u x*v x) r +
      r^2*M 0 (fun x => u x * ∫ y in (0:ℝ)..x, v y) r
    let l := fun N : ℕ => (L-ε)/(N:ℝ)
    let m := fun N (i : ℕ) => ε+((i:ℝ)+1/2)*l N
    let t := fun N i => l N / m N i
    let s := fun N i => (m N i)^3 * l N
    let br := fun N i => (m N i)^2/(2*κ)*K (t N i)
    (∀ (N : ℕ) (i : Fin N), ‖x N i‖^2 = s N i * a (t N i) ∧
        inner ℝ (x N i) (y N i) = s N i * b (t N i) ∧ ‖y N i‖^2 = s N i * d (t N i) ∧
        2*(inner ℂ (T (x N i)) (T (y N i))).im = ℏ*br N i*‖ψ‖^2) →
    (∀ (N : ℕ) (i j : Fin N), i ≠ j → inner ℝ (x N i) (x N j) = 0 ∧ inner ℝ (x N i) (y N j) = 0 ∧
        inner ℝ (y N i) (x N j) = 0 ∧ inner ℝ (y N i) (y N j) = 0) →
    (∀ (N : ℕ) (z : Fin N × Bool → E), Orthonormal ℝ z →
        (∑ i : Fin N, (‖T (z (i,false))‖^2 + ‖T (z (i,true))‖^2)/4) ≤ Q N) →
    (∃ C > 0, ∀ᶠ N in atTop, ‖ψ‖^2 * ((Real.pi/Real.sqrt 10)*(ℏ/κ)) *
        ((1-C*(l N/ε))/(1+C*(l N/ε))) * Real.log (L/ε) / ((1+l N/(2*ε))*(l N)^2) ≤ Q N) ∧
    Tendsto Q atTop atTop := by
  intro u v M a b d D K l m t s br identity orth form
  obtain ⟨C,hC,δ,hδ,weights⟩ := NullConeClock.weighted_radial_smearing_estimates
  have w (r : ℝ) (hr : |r| < δ) : 0 < a r ∧ 0 < D r ∧ |K r/(π/4)-1| ≤ C*|r| ∧
      |sqrt (D r)/(sqrt 10/32)-1| ≤ C*|r| := weights r hr
  let A := ‖ψ‖^2 * ((π/sqrt 10)*(ℏ/κ))
  let lb := fun N => A*((1-C*(l N/ε))/(1+C*(l N/ε)))*log (L/ε) / ((1+l N/(2*ε))*(l N)^2)
  have ltend : Tendsto l atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have rtend : Tendsto (fun N => l N / ε) atTop (𝓝 0) := by simpa using ltend.div_const ε
  have ctend : Tendsto (fun N => C*(l N/ε)) atTop (𝓝 0) := by simpa using rtend.const_mul C
  have ppos := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  have fine : ∀ᶠ N in atTop, lb N ≤ Q N := by
    filter_upwards [eventually_gt_atTop (0:ℕ),rtend.eventually (gt_mem_nhds hδ),
      ctend.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with N hN hsmall hρ
    let ρ := C*(l N/ε)
    have hl : 0 < l N := div_pos (sub_pos.mpr hL) (Nat.cast_pos.mpr hN)
    have hm (i : ℕ) : ε ≤ m N i := le_add_of_nonneg_right (mul_nonneg (by positivity) hl.le)
    have hmpos (i : ℕ) := hε.trans_le (hm i)
    have hs (i : ℕ) : 0 < s N i := mul_pos (pow_pos (hmpos i) _) hl
    have ht (i : ℕ) : 0 ≤ t N i := (div_pos hl (hmpos i)).le
    have ht' (i : ℕ) : t N i ≤ l N/ε := div_le_div_of_nonneg_left hl.le hε (hm i)
    have good (i : ℕ) := w (t N i) (by rw [abs_of_nonneg (ht i)]; exact (ht' i).trans_lt hsmall)
    have rel (i : ℕ) : C*|t N i| ≤ ρ := by rw [abs_of_nonneg (ht i)]; exact mul_le_mul_of_nonneg_left (ht' i) hC.le
    let gram := fun i => s N i * sqrt (D (t N i))
    have gd (i : Fin N) : ‖x N i‖^2*‖y N i‖^2-(inner ℝ (x N i) (y N i))^2 = (s N i)^2 * D (t N i) := by
      obtain ⟨xx,xy,yy,_⟩ := identity N i
      rw [xx,xy,yy]; dsimp only [D]; ring
    have gramid (i : Fin N) : sqrt (‖x N i‖^2*‖y N i‖^2-(inner ℝ (x N i) (y N i))^2) = gram i := by
      rw [gd,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hs i).le]
    have x_pos (i : Fin N) : 0 < ‖x N i‖ := by
      have xx : 0 < ‖x N i‖^2 := (identity N i).1.symm ▸ mul_pos (hs i) (good i).1
      by_contra! hn
      rw [le_antisymm hn (norm_nonneg _)] at xx
      norm_num at xx
    have energy := NullConeClock.orthonormal_cell_form_lower_bound (x N) (y N) T Tsub Tsmul ψ ℏ (Q N) hℏ.le
      (fun i => br N i) x_pos (fun i => by rw [gd]; exact mul_pos (sq_pos_of_pos (hs i)) (good i).2.1)
      (orth N) (fun i => (identity N i).2.2.2) (form N)
    simp_rw [gramid] at energy
    rw [Fin.sum_univ_eq_sum_range (fun i => ℏ*|br N i|/(4*gram i))] at energy
    apply NullConeClock.zero_point_focusing_radial_lower_bound ε L ℏ κ (‖ψ‖^2) hε hL hℏ hκ ppos N hN ρ
      (mul_nonneg hC.le (div_nonneg hl.le hε.le)) hρ (br N) gram (Q N)
    · exact fun i _ => mul_pos (hs i) (Real.sqrt_pos.mpr (good i).2.1)
    · intro i _
      have err := (abs_le.mp ((good i).2.2.1.trans (rel i))).1
      have lower : (1-ρ)*(π/4) ≤ K (t N i) := (le_div_iff₀ (by positivity : 0 < π/4)).mp (by linarith)
      apply le_trans _ (le_abs_self _)
      calc
        _ = (m N i)^2/(2*κ)*((1-ρ)*(π/4)) := by dsimp only [m,l]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)
    · intro i _
      have err := (abs_le.mp ((good i).2.2.2.trans (rel i))).2
      have upper : sqrt (D (t N i)) ≤ (1+ρ)*(sqrt 10/32) :=
        (div_le_iff₀ (by positivity : 0 < sqrt 10/32)).mp (by linarith)
      calc
        gram i ≤ s N i*((1+ρ)*(sqrt 10/32)) := mul_le_mul_of_nonneg_left upper (hs i).le
        _ = _ := by dsimp [s,m,l]; ring
    · exact energy
  refine ⟨⟨C,hC,fine⟩,tendsto_atTop_mono' _ fine ?_⟩
  let coeff := fun z : ℝ => A*((1-C*(z/ε))/(1+C*(z/ε)))*log (L/ε)/((1+z/(2*ε))*(L-ε)^2)
  have cc : ContinuousAt coeff 0 := by dsimp [coeff]; fun_prop (disch := simp [ne_of_gt (sub_pos.mpr hL)])
  have cp : 0 < coeff 0 := by
    have hlog := Real.log_pos ((one_lt_div hε).mpr hL)
    dsimp [coeff,A]; simp only [zero_div,mul_zero,sub_zero,add_zero,div_one,mul_one,one_mul]; positivity
  have poly : Tendsto (fun N : ℕ => (N:ℝ)^2) atTop atTop := (tendsto_pow_atTop (by decide : 2≠0)).comp tendsto_natCast_atTop_atTop
  have hprod := (cc.tendsto.comp ltend).pos_mul_atTop cp poly
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have rescale (num factor width n : ℝ) :
      num / (factor*width^2) * n^2 = num / (factor*(width/n)^2) := by
    by_cases hn : n = 0
    · simp [hn]
    by_cases hw : width = 0
    · simp [hw]
    by_cases hf : factor = 0
    · simp [hf]
    field_simp [hn,hw,hf] <;> ring
  exact rescale _ _ _ _

private theorem radial_change (m h : ℝ) (hm : 0 < m) (hh : 0 < h) (u v : ℝ → ℝ)
    (du : Differentiable ℝ u) (cu' : Continuous (deriv u)) (cv : Continuous v) :
    let o := m-h/2
    let τ := fun z : ℝ => (z-o)/h
    let w := fun x : ℝ => 1+(h/m)*(x-1/2)
    let M := fun (n : ℕ) (g : ℝ → ℝ) => ∫ x in (0:ℝ)..1, (w x)^n*g x
    let f := fun z : ℝ => z*u (τ z)
    let g := fun z : ℝ => z*v (τ z)
    (∀ p q : ℝ → ℝ, (∫ z in o..(o+h), z^3*(p (τ z)*q (τ z))) = m^3*h*M 3 (fun x => p x*q x)) ∧
    (∫ z in o..(o+h), deriv f z*g z + u (τ z)*(∫ j in o..z, v (τ j))) =
       m^2 * (M 2 (fun x => deriv u x*v x) + (h/m)*M 1 (fun x => u x*v x) +
           (h/m)^2*M 0 (fun x => u x * ∫ y in (0:ℝ)..x, v y)) := by
  intro o τ w M f g
  have inv (x : ℝ) : τ (o+h*x) = x := by dsimp [τ]; field_simp [hh.ne']; ring
  have wt (x : ℝ) : o+h*x = m*w x := by dsimp [w,o]; field_simp [hm.ne']; ring
  have pull (F : ℝ → ℝ) (b : ℝ) : (∫ z in o..(o+h*b), F z) = h*(∫ x in (0:ℝ)..b, F (o+h*x)) := by
    simpa only [mul_zero,add_zero,smul_eq_mul] using (smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=b) F h o).symm
  have unit (F : ℝ → ℝ) : (∫ z in o..(o+h), F z) = h*∫ x in (0:ℝ)..1, F (o+h*x) := by simpa only [mul_one] using pull F 1
  have prim (x : ℝ) : (∫ z in o..(o+h*x), v (τ z)) = h*∫ y in (0:ℝ)..x, v y := by
    rw [pull]; simp_rw [inv]
  constructor
  · intro p q
    rw [unit]; simp_rw [inv,wt,mul_pow]
    unfold M
    simp_rw [mul_assoc,integral_const_mul]
    ring
  · have derivative (z : ℝ) : deriv f z = u (τ z) + z*(deriv u (τ z)/h) := by
      have ht : HasDerivAt τ (1/h) z := ((hasDerivAt_id z).sub_const o).div_const h
      have result := ((hasDerivAt_id' z).mul ((du (τ z)).hasDerivAt.comp z ht)).deriv
      change deriv f z = _ at result
      simpa [Function.comp_def,mul_comm,div_eq_mul_inv] using result
    rw [unit]
    simp_rw [derivative, g, inv,prim]
    rw [←integral_const_mul]
    have expand (x : ℝ) : h*((u x+(o+h*x)*(deriv u x/h))*((o+h*x)*v x)+u x*(h*∫ y in (0:ℝ)..x,v y)) =
        m^2*(w x^2*(deriv u x*v x)) + (m^2*(h/m))*(w x*(u x*v x)) +
        (m^2*(h/m)^2)*(u x*∫ y in (0:ℝ)..x,v y) := by rw [wt]; field_simp [hm.ne',hh.ne']; ring
    simp_rw [expand]
    have cw : Continuous w := by dsimp [w]; fun_prop
    have cV := (intervalIntegral.differentiable_integral_of_continuous (a:=(0:ℝ)) cv).continuous
    have cu := du.continuous
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [M,integral_add,integral_const_mul,pow_zero,one_mul,pow_one]
    ring

theorem solution {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε L ℏ κ : ℝ)
    (hε : 0 < ε) (hL : ε < L) (hℏ : 0 < ℏ) (hκ : 0 < κ) (ψ : H) (hψ : ψ ≠ 0)
    (x y : (N : ℕ) → Fin N → E) (T : E → H) (Tsub : ∀ u v, T (u-v) = T u-T v)
    (Tsmul : ∀ (r : ℝ) u, T (r • u) = (r : ℂ) • T u) (Q : ℕ → ℝ) :
    let u := fun x : ℝ => Real.sin (Real.pi*x)^2 * Real.sin (2*Real.pi*x)
    let v := fun x : ℝ => Real.sin (Real.pi*x)^2 * (Real.cos (2*Real.pi*x)+1/2)
    let l := fun N : ℕ => (L-ε)/(N:ℝ)
    let o := fun N (i : ℕ) => ε+(i:ℝ)*l N
    let τ := fun N i z => (z-o N i)/l N
    let gram := fun N i (p q : ℝ → ℝ) => ∫ z in o N i..(o N i+l N), z^3*(p (τ N i z)*q (τ N i z))
    let f := fun N i z => z*u (τ N i z)
    let g := fun N i z => z*v (τ N i z)
    let br := fun N i => (1/(2*κ)) * ∫ z in o N i..(o N i+l N),
      deriv (f N i) z*g N i z + u (τ N i z)*(∫ j in o N i..z, v (τ N i j))
    (∀ (N : ℕ) (i : Fin N), ‖x N i‖^2 = gram N i u u ∧ inner ℝ (x N i) (y N i) = gram N i u v ∧
        ‖y N i‖^2 = gram N i v v ∧ 2*(inner ℂ (T (x N i)) (T (y N i))).im = ℏ*br N i*‖ψ‖^2) →
    (∀ (N : ℕ) (i j : Fin N), i ≠ j → inner ℝ (x N i) (x N j) = 0 ∧ inner ℝ (x N i) (y N j) = 0 ∧
        inner ℝ (y N i) (x N j) = 0 ∧ inner ℝ (y N i) (y N j) = 0) →
    (∀ (N : ℕ) (z : Fin N × Bool → E), Orthonormal ℝ z →
        (∑ i : Fin N, (‖T (z (i,false))‖^2 + ‖T (z (i,true))‖^2)/4) ≤ Q N) →
    (∃ C > 0, ∀ᶠ N in atTop, ‖ψ‖^2 * ((Real.pi/Real.sqrt 10)*(ℏ/κ)) *
        ((1-C*(l N/ε))/(1+C*(l N/ε))) * Real.log (L/ε) / ((1+l N/(2*ε))*(l N)^2) ≤ Q N) ∧
    Tendsto Q atTop atTop := by
  intro u v l o τ gram f g br physical orth form
  apply normalized_growth ε L ℏ κ hε hL hℏ hκ ψ hψ x y T Tsub Tsmul Q _ orth form
  intro N i
  have hn : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hl : 0 < l N := div_pos (sub_pos.mpr hL) (Nat.cast_pos.mpr hn)
  let mid := ε+((i.val:ℝ)+1/2)*l N
  have hm : 0 < mid := by dsimp [mid]; positivity
  have origin : mid-l N/2 = o N i := by dsimp [mid,o]; ring
  have hp := NullConeClock.two_smearing_gram_and_bracket
  have hud (z : ℝ) : HasDerivAt u (4*π*v z) z := hp.1 z
  have cv : Continuous v := by dsimp [v]; fun_prop
  have cd : Continuous (deriv u) := by rw [show deriv u = _ from funext (fun z => (hud z).deriv)]; fun_prop
  obtain ⟨gr,k⟩ := radial_change mid (l N) hm hl u v (fun z => (hud z).differentiableAt) cd cv
  simp only [origin] at gr k
  obtain ⟨xx,xy,yy,comm⟩ := physical N i
  refine ⟨?_,?_,?_,?_⟩
  · rw [xx]; simpa only [gram,τ,←sq] using gr u u
  · rw [xy]; exact gr u v
  · rw [yy]; simpa only [gram,τ,←sq] using gr v v
  · rw [comm]; dsimp only [br,f,g,τ]; rw [k]; ring
