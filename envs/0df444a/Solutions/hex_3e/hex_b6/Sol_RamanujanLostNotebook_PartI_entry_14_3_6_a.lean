-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_14_3_6_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T10:33:55.70914+00:00
-- url     : https://prove2.me/submissions/2eefb537-c1bb-4e48-83bc-6c1e915489dc

import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_03.hex_da.Def_RNotes_PartI_Chapter14_Entry_14_3_5
import Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
import Definitions.hex_b6.hex_af.Def_RamanujanLostNotebook_PartI_ch14_ch14A
import Definitions.hex_6e.hex_84.Def_RamanujanLostNotebook_PartI_ch14_ch14C
import Definitions.hex_03.hex_c2.Def_RamanujanLostNotebook_PartI_ch14_ch14Chi3
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib

set_option linter.all false
set_option linter.deprecated false

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
The endpoint kernel for Entry 14.3.6. The Lipschitz summation formula
is the already existing EisensteinSeries.qExpansion_identity at k=1.
The mesh estimates are ordinary right/left integral comparisons.
-/
namespace RNotes.PartI.Chapter14.Endpoint1436

open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators

noncomputable section

def cscale : ℝ := 2*Real.pi/3
def freq (n : ℕ) : ℝ := cscale*(n+1)
def kernel (a y : ℝ) : ℝ := a/(a^2+y^2)^2
def mass (a : ℝ) : ℝ := Real.pi/(4*a^2)
def rect (a s : ℝ) : ℝ := s*(∑' k : ℕ, kernel a (s*(k+1)))

theorem scale_pos : 0 < cscale := by unfold cscale; positivity
theorem freq_pos (n : ℕ) : 0 < freq n := by unfold freq; exact mul_pos scale_pos (by positivity)

theorem kernel_nonneg {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 ≤ kernel a y := by
  unfold kernel
  positivity

theorem kernel_denom_pos {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    0 < a^2+y^2 := by
  have ha2 : 0 < a^2 := by rw [← sq_abs]; exact pow_pos (abs_pos.mpr ha) 2
  exact add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)

theorem kernel_anti {a : ℝ} (ha : 0 < a) : AntitoneOn (kernel a) (Ici 0) := by
  intro x hx y hy hxy
  have h1 : x^2 ≤ y^2 := pow_le_pow_left₀ hx hxy 2
  have hxy' : a^2+x^2 ≤ a^2+y^2 := by linarith only [h1]
  have h2 : (a^2+x^2)^2 ≤ (a^2+y^2)^2 :=
    pow_le_pow_left₀ (by positivity : 0 ≤ a^2+x^2) hxy' 2
  unfold kernel
  exact div_le_div_of_nonneg_left ha.le (by positivity) h2

theorem kernel_zero {a : ℝ} (ha : 0 < a) : kernel a 0 = 1/a^3 := by
  unfold kernel
  field_simp [ha.ne'] <;> ring

def primitive (a y : ℝ) : ℝ :=
  y/(2*a*(a^2+y^2)) + Real.arctan (y/a)/(2*a^2)

theorem primitive_deriv {a : ℝ} (ha : 0 < a) (y : ℝ) :
    HasDerivAt (primitive a) (kernel a y) y := by
  have hp : 0 < a^2+y^2 := by positivity
  have hsq : HasDerivAt (fun t : ℝ => a^2+t^2) (2*y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (a^2)
  have hden := hsq.const_mul (2*a)
  have hfrac := (hasDerivAt_id y).div hden (by
    exact mul_ne_zero (by positivity : 2*a ≠ 0) hp.ne')
  have har := (Real.hasDerivAt_arctan (y/a)).comp y
    ((hasDerivAt_id y).div_const a)
  have h := hfrac.add (har.div_const (2*a^2))
  convert h using 1 <;> try rfl
  simp only [id_eq, Function.comp_def, Pi.add_apply, Pi.div_apply, Pi.mul_apply]
  unfold kernel
  field_simp [ha.ne',hp.ne'] <;> ring

theorem primitive_zero (a : ℝ) : primitive a 0 = 0 := by simp [primitive]

private theorem rational_tail {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y/(2*a*(a^2+y^2))) atTop (𝓝 0) := by
  have htop : Tendsto (fun y : ℝ => 2*a*y) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hu : Tendsto (fun y : ℝ => (2*a*y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hb : ∀ᶠ y : ℝ in atTop,
      0 ≤ y/(2*a*(a^2+y^2)) ∧ y/(2*a*(a^2+y^2)) ≤ (2*a*y)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    constructor
    · positivity
    · rw [← one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [sq_nonneg a, mul_nonneg ha.le (sq_nonneg a)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem primitive_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (primitive a) atTop (𝓝 (mass a)) := by
  have ha' : Tendsto (fun y : ℝ => y/a) atTop atTop := by
    have h : Tendsto (fun y : ℝ => a⁻¹*y) atTop atTop :=
      tendsto_id.const_mul_atTop (inv_pos.mpr ha)
    simpa only [div_eq_mul_inv,mul_comm] using h
  have ht : Tendsto (fun y : ℝ => Real.arctan (y/a)) atTop
      (𝓝 (Real.pi/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ha'
  have hh : Tendsto (primitive a) atTop
      (𝓝 (0+(Real.pi/2)/(2*a^2))) :=
    (rational_tail ha).add (ht.div_const (2*a^2))
  have he : 0+(Real.pi/2)/(2*a^2) = mass a := by
    unfold mass
    field_simp [ha.ne'] <;> ring
  rw [he] at hh
  exact hh

theorem kernel_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (kernel a) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun y _ => primitive_deriv ha y)
    (fun y _ => kernel_nonneg ha y) (primitive_limit ha)

theorem kernel_integral {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi 0, kernel a y) = mass a := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun y _ => primitive_deriv ha y)
    (fun y _ => kernel_nonneg ha y) (primitive_limit ha),
    primitive_zero,sub_zero]

private theorem scaled_anti {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    AntitoneOn (fun x : ℝ => kernel a (s*x)) (Ici 0) := by
  intro x hx y hy hxy
  exact kernel_anti ha (mul_nonneg hs.le hx) (mul_nonneg hs.le hy)
    (mul_le_mul_of_nonneg_left hxy hs.le)

private theorem scaled_integrable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => kernel a (s*x)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (kernel a) 0 hs).2
  apply h
  simpa using kernel_integrable ha

theorem kernel_mesh_summable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Summable (fun k : ℕ => kernel a (s*(k+1))) := by
  have h := (scaled_anti ha hs).summable_of_integrableOn_Ioi_zero
    (scaled_integrable ha hs) (fun x _ => kernel_nonneg ha (s*x))
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff (f := fun k : ℕ => kernel a (s*k)) 1).2 h

theorem rect_bounds {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    0 ≤ rect a s ∧ rect a s ≤ mass a ∧ mass a ≤ rect a s+s*kernel a 0 := by
  let f : ℝ → ℝ := fun x => kernel a (s*x)
  have hanti : AntitoneOn f (Ici 0) := scaled_anti ha hs
  have hint : IntegrableOn f (Ioi 0) := scaled_integrable ha hs
  have hnon : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun _ _ => kernel_nonneg ha _
  have hsum := hanti.summable_of_integrableOn_Ioi_zero hint hnon
  have hlow := hanti.tsum_add_one_le_integral hint hnon
  have hupp := hanti.integral_le_tsum hsum hnon
  have hsplit := hsum.tsum_eq_zero_add
  have hchange : s*(∫ x in Ioi 0, f x)=mass a := by
    simpa [f,smul_eq_mul,kernel_integral ha] using
      integral_comp_mul_left_Ioi' (kernel a) 0 hs
  have hlow' : s*(∑' k : ℕ, f ((k+1 : ℕ) : ℝ)) ≤
      s*(∫ x in Ioi 0, f x) := mul_le_mul_of_nonneg_left hlow hs.le
  have hupp' : s*(∫ x in Ioi 0, f x) ≤ s*(∑' k : ℕ, f k) :=
    mul_le_mul_of_nonneg_left hupp hs.le
  rw [hchange] at hlow' hupp'
  rw [hsplit,mul_add] at hupp'
  have hzero : f ((0:ℕ):ℝ)=kernel a 0 := by simp [f]
  rw [hzero] at hupp'
  refine ⟨mul_nonneg hs.le (tsum_nonneg fun k => kernel_nonneg ha _), ?_, ?_⟩
  · simpa [rect,f,Nat.cast_add] using hlow'
  · simpa [rect,f,Nat.cast_add,add_comm] using hupp'

theorem rect_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (rect a) (𝓝[>] (0:ℝ)) (𝓝 (mass a)) := by
  have hl : Tendsto (fun s : ℝ => mass a-s*kernel a 0)
      (𝓝[>] (0:ℝ)) (𝓝 (mass a)) := by
    have h : ContinuousAt (fun s : ℝ => mass a-s*kernel a 0) (0:ℝ) :=
      (continuous_const.sub (continuous_id.mul continuous_const) :
        Continuous (fun s : ℝ => mass a-s*kernel a 0)).continuousAt
    simpa only [zero_mul,sub_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h := (rect_bounds ha hs).2.2
    linarith
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (rect_bounds ha hs).2.1

theorem chi_abs (n : ℕ) : |(chi3 n : ℝ)| ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

theorem mass_summable : Summable (fun n : ℕ => mass (freq n)) := by
  have h := (summable_nat_add_iff
    (f := fun n : ℕ => 1/(n:ℝ)^2) 1).2
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  apply (h.mul_left (Real.pi/(4*cscale^2))).congr
  intro n
  unfold freq mass
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [scale_pos.ne',hn] <;> ring

theorem freq_kernel_summable (y : ℝ) : Summable (fun n : ℕ => kernel (freq n) y) := by
  have h := (summable_nat_add_iff
    (f := fun n : ℕ => 1/(n:ℝ)^3) 1).2
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3:ℕ)))
  refine (h.mul_left (1/cscale^3)).of_norm_bounded fun n => ?_
  have hn := freq_pos n
  have hden : (freq n)^2 ≤ (freq n)^2+y^2 := le_add_of_nonneg_right (sq_nonneg y)
  have hb : kernel (freq n) y ≤ kernel (freq n) 0 := by
    unfold kernel
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    apply div_le_div_of_nonneg_left hn.le (by positivity)
    exact pow_le_pow_left₀ (by positivity) hden 2
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg hn y)]
  apply hb.trans
  rw [kernel_zero hn]
  apply le_of_eq
  unfold freq
  push_cast
  have hn' : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [scale_pos.ne',hn'] <;> ring

private theorem chi_summable {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun n => (chi3 (n+1):ℝ)*f n) := by
  apply hf.norm.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (chi_abs _)

theorem chi_residue_sum {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, (chi3 (n+1):ℝ)*f n) =
      (∑' n : ℕ, f (3*n)) - (∑' n : ℕ, f (3*n+1)) := by
  let f0 : ℕ → ℝ := fun n => if n%3=0 then f n else 0
  let f1 : ℕ → ℝ := fun n => if n%3=1 then f n else 0
  have h0 : Summable f0 := hf.norm.of_norm_bounded fun n => by
    unfold f0
    split_ifs <;> simp
  have h1 : Summable f1 := hf.norm.of_norm_bounded fun n => by
    unfold f1
    split_ifs <;> simp
  have hpt : ∀ n, (chi3 (n+1):ℝ)*f n = f0 n-f1 n := by
    intro n
    have hh : n%3<3 := Nat.mod_lt _ (by decide)
    have hm : (n+1)%3 = (n%3+1)%3 := by omega
    have hc : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases hc with he | he | he <;> simp [f0,f1,chi3,hm,he]
  have i0 : Function.Injective (fun n : ℕ => 3*n) := by
    intro a b h
    change 3*a=3*b at h
    omega
  have i1 : Function.Injective (fun n : ℕ => 3*n+1) := by
    intro a b h
    change 3*a+1=3*b+1 at h
    omega
  have hs0 : Function.support f0 ⊆ range (fun n : ℕ => 3*n) := by
    intro n hn
    have h : n%3=0 := by
      by_contra hc
      exact hn (by simp [f0,hc])
    refine ⟨n/3,?_⟩
    change 3*(n/3)=n
    omega
  have hs1 : Function.support f1 ⊆ range (fun n : ℕ => 3*n+1) := by
    intro n hn
    have h : n%3=1 := by
      by_contra hc
      exact hn (by simp [f1,hc])
    refine ⟨n/3,?_⟩
    change 3*(n/3)+1=n
    omega
  have he0 : (∑' n : ℕ, f0 n) = ∑' n : ℕ, f (3*n) := by
    rw [← i0.tsum_eq hs0]
    apply tsum_congr
    intro n
    simp [f0]
  have he1 : (∑' n : ℕ, f1 n) = ∑' n : ℕ, f (3*n+1) := by
    rw [← i1.tsum_eq hs1]
    apply tsum_congr
    intro n
    have h : (3*n+1)%3=1 := by omega
    simp [f1,h]
  simp_rw [hpt]
  rw [h0.tsum_sub h1,he0,he1]

theorem weighted_rect_limit :
    Tendsto (fun s : ℝ => ∑' n : ℕ, (chi3 (n+1):ℝ)*rect (freq n) s)
      (𝓝[>] (0:ℝ)) (𝓝 (∑' n : ℕ, (chi3 (n+1):ℝ)*mass (freq n))) := by
  apply tendsto_tsum_of_dominated_convergence mass_summable
  · intro n
    exact (rect_limit (freq_pos n)).const_mul _
  · filter_upwards [self_mem_nhdsWithin] with s hs n
    have hb := rect_bounds (freq_pos n) hs
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left hb.1 (chi_abs _)).trans hb.2.1

theorem weighted_mass :
    (4/Real.sqrt 3)*(∑' n : ℕ, (chi3 (n+1):ℝ)*mass (freq n)) =
      constantC := by
  have hs : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold constantC
  have hc : (4/Real.sqrt 3)*(9/(16*Real.pi)) =
      3*Real.sqrt 3/(4*Real.pi) := by
    field_simp [hp,hs.ne'] <;> nlinarith only [hs2]
  rw [← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hm : mass (freq n) = (9/(16*Real.pi))/((n:ℝ)+1)^2 := by
    unfold mass freq cscale
    field_simp [hp,hn] <;> ring
  rw [hm,← hc]
  push_cast
  ring

end
end RNotes.PartI.Chapter14.Endpoint1436

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Absolute logarithmic double series, Lipschitz summation, and the
endpoint limit. No analytic transformation law for eta is assumed.
-/
namespace RNotes.PartI.Chapter14.Endpoint1436

open Filter Set
open scoped Topology BigOperators

noncomputable section

def W (q : ℝ) : ℝ :=
  ∑' n : ℕ, ((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1)))

def root3 : ℂ := Complex.exp (((2*Real.pi/3 : ℝ):ℂ)*Complex.I)

private theorem root3_cube : root3^3=1 := by
  unfold root3
  rw [← Complex.exp_nat_mul]
  rw [show ((3:ℕ):ℂ)*(((2*Real.pi/3:ℝ):ℂ)*Complex.I) =
    2*(Real.pi:ℂ)*Complex.I by push_cast <;> ring]
  exact Complex.exp_two_pi_mul_I

private theorem root3_im : root3.im=Real.sqrt 3/2 := by
  unfold root3
  rw [Complex.exp_im]
  simp only [Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,Real.exp_zero,one_mul]
  rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
    Real.sin_pi_sub,Real.sin_pi_div_three]

private theorem root3_sq_im : (root3^2).im=-(Real.sqrt 3/2) := by
  unfold root3
  rw [← Complex.exp_nat_mul,Complex.exp_im]
  have he : ((2:ℕ):ℂ)*(((2*Real.pi/3:ℝ):ℂ)*Complex.I) =
      ((4*Real.pi/3:ℝ):ℂ)*Complex.I := by push_cast <;> ring
  rw [he]
  simp only [Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,Real.exp_zero,one_mul]
  rw [show 4*Real.pi/3=2*Real.pi-(Real.pi-Real.pi/3) by ring,
    Real.sin_two_pi_sub,Real.sin_pi_sub,Real.sin_pi_div_three]

private theorem root_pow_im (n : ℕ) :
    (root3^n).im=(chi3 n:ℝ)*(Real.sqrt 3/2) := by
  have h : root3^n=root3^(n%3) := by
    calc
      _ = root3^(n%3+3*(n/3)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,root3_cube,one_pow,mul_one]
  rw [h]
  have hn : n%3<3 := Nat.mod_lt _ (by decide)
  have hc : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hc with he | he | he <;>
    simp [chi3,he,root3_im,root3_sq_im]

def zetaPoint (y : ℝ) (hy : 0 < y) : UpperHalfPlane :=
  ⟨(1/3:ℂ)+((y/(2*Real.pi):ℝ):ℂ)*Complex.I,by
    have hthird : (1/3:ℂ).im = 0 := by
      norm_num [Complex.div_im,Complex.normSq_apply]
    rw [Complex.add_im,hthird,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    exact div_pos hy (by positivity : 0 < 2*Real.pi)⟩

private theorem nome_at_point (y : ℝ) (hy : 0 < y) :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(zetaPoint y hy:ℂ)) =
      root3*(Real.exp (-y):ℂ) := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h :
      2*(Real.pi:ℂ)*Complex.I*(zetaPoint y hy:ℂ) =
        (((2*Real.pi/3:ℝ):ℂ)*Complex.I)+((-y:ℝ):ℂ) := by
    change 2*(Real.pi:ℂ)*Complex.I*((1/3:ℂ)+
      ((y/(2*Real.pi):ℝ):ℂ)*Complex.I)=_
    push_cast
    calc
      _ = 2*(Real.pi:ℂ)/3*Complex.I+
        (y:ℂ)*(Complex.I*Complex.I) := by field_simp [hp] <;> ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [h,Complex.exp_add,← Complex.ofReal_exp,root3]

private def signedFreq (j : ℤ) : ℝ := cscale*(3*(j:ℝ)+1)

private theorem signedFreq_pos (n : ℕ) :
    signedFreq (n:ℤ) = freq (3*n) := by
  unfold signedFreq freq
  push_cast
  ring

private theorem signedFreq_neg (n : ℕ) :
    signedFreq (-(n:ℤ)-1) = -freq (3*n+1) := by
  unfold signedFreq freq
  push_cast
  ring

private theorem signedFreq_ne (j : ℤ) : signedFreq j ≠ 0 := by
  unfold signedFreq
  apply mul_ne_zero scale_pos.ne'
  intro h
  have h' : (3*j+1 : ℤ)=0 := by exact_mod_cast h
  omega

private theorem kernel_neg (a y : ℝ) : kernel (-a) y = -kernel a y := by
  unfold kernel
  rw [neg_sq,neg_div]

private theorem lattice_im (y : ℝ) (hy : 0 < y) (j : ℤ) :
    (1/((zetaPoint y hy:ℂ)+(j:ℂ))^2).im =
      (-8*Real.pi^2*y)*kernel (signedFreq j) y := by
  let x : ℝ := (j:ℝ)+1/3
  let b : ℝ := y/(2*Real.pi)
  have hpoint : (zetaPoint y hy:ℂ)+(j:ℂ) =
      (x:ℂ)+(b:ℂ)*Complex.I := by
    change (1/3:ℂ)+((y/(2*Real.pi):ℝ):ℂ)*Complex.I+(j:ℂ)=_
    dsimp [x,b]
    push_cast <;> ring
  have hi : (((x:ℂ)+(b:ℂ)*Complex.I)^2).im=2*x*b := by
    rw [pow_two,Complex.mul_im]
    simp [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im]
    <;> ring
  have hn : Complex.normSq (((x:ℂ)+(b:ℂ)*Complex.I)^2) =
      (x^2+b^2)^2 := by
    calc
      _ = Complex.normSq ((x:ℂ)+(b:ℂ)*Complex.I) *
          Complex.normSq ((x:ℂ)+(b:ℂ)*Complex.I) := by
        rw [pow_two,Complex.normSq_mul]
      _ = _ := by rw [Complex.normSq_add_mul_I,← pow_two]
  rw [hpoint,one_div,Complex.inv_im,hi,hn]
  have hx : signedFreq j=2*Real.pi*x := by unfold signedFreq cscale; dsimp [x]; ring
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb : 0 < b := div_pos hy (by positivity)
  have hd : 0 < x^2+b^2 := by positivity
  have hd' : 0 < (signedFreq j)^2+y^2 := by positivity
  unfold kernel
  rw [hx] at hd' ⊢
  dsimp [b] at *
  field_simp [hp,hd.ne',hd'.ne'] <;> ring

set_option maxHeartbeats 800000 in
private theorem lattice_sum (y : ℝ) :
    (∑' j : ℤ, kernel (signedFreq j) y) =
      ∑' n : ℕ, (chi3 (n+1):ℝ)*kernel (freq n) y := by
  have i0 : Function.Injective (fun n : ℕ => 3*n) := by
    intro a b h
    change 3*a=3*b at h
    omega
  have i1 : Function.Injective (fun n : ℕ => 3*n+1) := by
    intro a b h
    change 3*a+1=3*b+1 at h
    omega
  have hp0 : Summable (fun n : ℕ => kernel (freq (3*n)) y) := by
    exact (freq_kernel_summable y).comp_injective i0
  have hn0 : Summable (fun n : ℕ => kernel (freq (3*n+1)) y) := by
    exact (freq_kernel_summable y).comp_injective i1
  have hneg (n : ℕ) : -((n:ℤ)+1)=-(n:ℤ)-1 := by ring
  have heP (n : ℕ) : kernel (signedFreq (n:ℤ)) y = kernel (freq (3*n)) y := by
    rw [signedFreq_pos]
  have heN (n : ℕ) : kernel (signedFreq (-((n:ℤ)+1))) y =
      -kernel (freq (3*n+1)) y := by
    rw [hneg,signedFreq_neg,kernel_neg]
  have hp : Summable (fun n : ℕ => kernel (signedFreq (n:ℤ)) y) :=
    hp0.congr (fun n => (heP n).symm)
  have hn' : Summable (fun n : ℕ => kernel (signedFreq (-((n:ℤ)+1))) y) :=
    hn0.neg.congr (fun n => (heN n).symm)
  have hP : (∑' n : ℕ, kernel (signedFreq (n:ℤ)) y) =
      ∑' n : ℕ, kernel (freq (3*n)) y := tsum_congr heP
  have hN : (∑' n : ℕ, kernel (signedFreq (-((n:ℤ)+1))) y) =
      -(∑' n : ℕ, kernel (freq (3*n+1)) y) := by
    calc
      _ = ∑' n : ℕ, -kernel (freq (3*n+1)) y := tsum_congr heN
      _ = _ := tsum_neg
  calc
    _ = (∑' n : ℕ, kernel (signedFreq (n:ℤ)) y) +
        (∑' n : ℕ, kernel (signedFreq (-((n:ℤ)+1))) y) :=
      tsum_of_nat_of_neg_add_one (f := fun j : ℤ => kernel (signedFreq j) y) hp hn'
    _ = (∑' n : ℕ, kernel (freq (3*n)) y) -
        (∑' n : ℕ, kernel (freq (3*n+1)) y) := by
      rw [hP,hN,sub_eq_add_neg]
    _ = _ := (chi_residue_sum (freq_kernel_summable y)).symm

def charExp (y : ℝ) : ℝ :=
  ∑' n : ℕ, ((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.exp (-y*(n+1)))

/-- The actual real kernel identity obtained from the imaginary part of
the differentiated cotangent formula. -/
theorem charExp_kernel (y : ℝ) (hy : 0 < y) :
    charExp y = (4/Real.sqrt 3)*y*
      (∑' n : ℕ, (chi3 (n+1):ℝ)*kernel (freq n) y) := by
  let z := zetaPoint y hy
  let C : ℤ → ℂ := fun j => 1/((z:ℂ)+(j:ℂ))^2
  let Q := Complex.exp (2*(Real.pi:ℂ)*Complex.I*(z:ℂ))
  have hC : Summable C := by
    simpa [C,one_div,zpow_natCast] using
      EisensteinSeries.linear_right_summable (z:ℂ) 1 (k := 2) (by decide)
  have hQ : ‖Q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hS : Summable (fun n : ℕ => (n:ℂ)*Q^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hQ
  have h := EisensteinSeries.qExpansion_identity (k := 1) (by decide) z
  simp only [Nat.factorial_one, Nat.cast_one] at h
  change (∑' j : ℤ, C j) = ((-2*(Real.pi:ℂ)*Complex.I)^2/(1:ℂ)) *
    (∑' n : ℕ, (n:ℂ)^1*Q^n) at h
  have hcoef : (-2*(Real.pi:ℂ)*Complex.I)^2/(1:ℂ) =
      ((-4*Real.pi^2:ℝ):ℂ) := by
    push_cast
    calc
      _ = 4*(Real.pi:ℂ)^2*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hcoef] at h
  simp only [pow_one] at h
  have him := congrArg Complex.im h
  rw [Complex.im_tsum hC,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,Complex.im_tsum hS] at him
  have hl :
      (∑' j : ℤ, (C j).im) =
        (-8*Real.pi^2*y)*(∑' j : ℤ, kernel (signedFreq j) y) := by
    rw [← tsum_mul_left]
    exact tsum_congr (lattice_im y hy)
  have hrterm (n : ℕ) : ((n:ℂ)*Q^n).im =
      (Real.sqrt 3/2)*((n:ℝ)*(chi3 n:ℝ)*Real.exp (-y*n)) := by
    have hq : Q=root3*(Real.exp (-y):ℂ) := nome_at_point y hy
    rw [hq,mul_pow,← Complex.ofReal_pow,Complex.mul_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,add_zero,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,root_pow_im]
    have he : Real.exp (-y)^n = Real.exp (-y*(n:ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1 <;> ring
    rw [he]
    ring
  have hshift : (∑' n : ℕ, ((n:ℂ)*Q^n).im) =
      (Real.sqrt 3/2)*charExp y := by
    have hsum : Summable (fun n : ℕ => ((n:ℂ)*Q^n).im) :=
      (Complex.hasSum_im hS.hasSum).summable
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero,zero_mul,Complex.zero_im,zero_add]
    unfold charExp
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simpa only [Nat.cast_add,Nat.cast_one] using hrterm (n+1)
  rw [hl,lattice_sum,hshift] at him
  have hs : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let A : ℝ := ∑' n : ℕ, (chi3 (n+1):ℝ)*kernel (freq n) y
  change (-8*Real.pi^2*y)*A = -4*Real.pi^2*(Real.sqrt 3/2*charExp y) at him
  have hcancel : (-4*Real.pi^2)*(2*y*A-(Real.sqrt 3/2)*charExp y)=0 := by
    linear_combination him
  have hn : (-4*Real.pi^2:ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hpi)
  have hcancel' := (mul_eq_zero.mp hcancel).resolve_left hn
  change charExp y = (4/Real.sqrt 3)*y*A
  have hh : charExp y * Real.sqrt 3 = 4*y*A := by
    linear_combination -2*hcancel'
  calc
    charExp y = (4*y*A)/Real.sqrt 3 := (eq_div_iff hs.ne').2 hh
    _ = _ := by field_simp [hs.ne'] <;> ring

/-! ## Absolute logarithmic series -/

def logPair (q : ℝ) (p : ℕ × ℕ) : ℝ :=
  (p.1+1:ℝ)*(chi3 (p.1+1):ℝ)*(q^(p.1+1))^(p.2+1)/(p.2+1)

private theorem logPair_summable {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Summable (logPair q) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos h0] using h1
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm).summable
  have ha : Summable (fun n : ℕ => (n+1:ℝ)*q^(n+1)) := by
    simpa [Nat.choose_one_right,pow_succ,mul_assoc] using hs.mul_right q
  have hb := summable_geometric_of_lt_one h0.le h1
  apply (ha.mul_of_nonneg hb (fun _ => by positivity) (fun _ => by positivity)).of_norm_bounded
  rintro ⟨n,k⟩
  have hk : (1:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hn0 : 0 ≤ (n:ℝ)+1 := by positivity
  have hk0 : 0 ≤ (k:ℝ)+1 := by positivity
  have hpow : q^((n+1)*(k+1)) ≤ q^(n+1+k) :=
    pow_le_pow_of_le_one h0.le h1.le (by nlinarith [Nat.zero_le (n*k)])
  have hcoef : (n+1:ℝ) * |(chi3 (n+1):ℝ)| ≤ (n+1:ℝ) :=
    mul_le_of_le_one_right hn0 (chi_abs _)
  rw [Real.norm_eq_abs]
  change |((n:ℝ)+1)*(chi3 (n+1):ℝ)*(q^(n+1))^(k+1)/((k:ℝ)+1)| ≤
    ((n:ℝ)+1)*q^(n+1)*q^k
  rw [← pow_mul]
  simp only [abs_div, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hk0,
    abs_of_nonneg (pow_nonneg h0.le ((n+1)*(k+1)))]
  calc
    _ ≤ ((n:ℝ)+1) * |(chi3 (n+1):ℝ)| * q^((n+1)*(k+1)) :=
      div_le_self (by positivity) hk
    _ ≤ ((n:ℝ)+1)*q^(n+1+k) :=
      mul_le_mul hcoef hpow (pow_nonneg h0.le _) hn0
    _ = _ := by rw [pow_add] <;> ring

private theorem logPair_row {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n : ℕ) :
    (∑' k : ℕ, logPair q (n,k)) =
      -((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1))) := by
  have hp : |q^(n+1)| < 1 := by
    rw [abs_of_nonneg (pow_nonneg h0.le _)]
    exact pow_lt_one₀ h0.le h1 (by omega)
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hp).mul_left
    ((n+1:ℝ)*(chi3 (n+1):ℝ))
  calc
    _ = ∑' k : ℕ, ((n+1:ℝ)*(chi3 (n+1):ℝ)) *
        ((q^(n+1))^(k+1)/((k:ℝ)+1)) := by
      apply tsum_congr
      intro k
      change ((n:ℝ)+1)*(chi3 (n+1):ℝ)*(q^(n+1))^(k+1)/((k:ℝ)+1) =
        (((n:ℝ)+1)*(chi3 (n+1):ℝ))*((q^(n+1))^(k+1)/((k:ℝ)+1))
      ring
    _ = ((n+1:ℝ)*(chi3 (n+1):ℝ)) * -Real.log (1-q^(n+1)) := h.tsum_eq
    _ = _ := by ring

theorem W_summable {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Summable (fun n : ℕ => (n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1))) := by
  have h := (logPair_summable h0 h1).prod
  have he : (fun n : ℕ => ∑' k : ℕ, logPair q (n,k)) =
      (fun n : ℕ => -((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1)))) :=
    funext (logPair_row h0 h1)
  rw [he] at h
  simpa using h.neg

private theorem logPair_col (s : ℝ) (hs : 0 < s) (k : ℕ) :
    (∑' n : ℕ, logPair (Real.exp (-s)) (n,k)) =
      charExp (s*(k+1))/(k+1) := by
  unfold charExp
  simp only [div_eq_mul_inv,← tsum_mul_right]
  apply tsum_congr
  intro n
  unfold logPair
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  have he : (k+1:ℝ)*((n+1:ℝ)*(-s)) = -(s*(k+1))*(n+1:ℝ) := by ring
  rw [he,div_eq_mul_inv]

theorem W_exp_series (s : ℝ) (hs : 0 < s) :
    W (Real.exp (-s)) = -(∑' k : ℕ, charExp (s*(k+1))/(k+1)) := by
  have h0 := Real.exp_pos (-s)
  have h1 : Real.exp (-s)<1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hs)
  have h := logPair_summable h0 h1
  have hrow :
      (∑' p : ℕ × ℕ, logPair (Real.exp (-s)) p) = -W (Real.exp (-s)) := by
    rw [h.tsum_prod,W,← tsum_neg]
    exact tsum_congr (logPair_row h0 h1)
  have hcol :
      (∑' p : ℕ × ℕ, logPair (Real.exp (-s)) p.swap) =
        ∑' k : ℕ, charExp (s*(k+1))/(k+1) := by
    rw [h.prod_symm.tsum_prod]
    exact tsum_congr (logPair_col s hs)
  have hre : (∑' p : ℕ × ℕ, logPair (Real.exp (-s)) p.swap) =
      (∑' p : ℕ × ℕ, logPair (Real.exp (-s)) p) :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (logPair (Real.exp (-s)))
  linarith only [hrow,hcol,hre]

private theorem kernel_double_summable (s : ℝ) (hs : 0 < s) :
    Summable (fun p : ℕ × ℕ => kernel (freq p.1) (s*(p.2+1))) := by
  apply (summable_prod_of_nonneg (fun p => kernel_nonneg (freq_pos p.1) _)).2
  constructor
  · intro n
    exact kernel_mesh_summable (freq_pos n) hs
  · apply (mass_summable.div_const s).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun k => kernel_nonneg (freq_pos n) _)]
    apply (le_div_iff₀ hs).2
    simpa [rect,mul_comm] using (rect_bounds (freq_pos n) hs).2.1

theorem W_exp_rect (s : ℝ) (hs : 0 < s) :
    W (Real.exp (-s)) =
      -(4/Real.sqrt 3)*(∑' n : ℕ, (chi3 (n+1):ℝ)*rect (freq n) s) := by
  let b : ℕ × ℕ → ℝ := fun p =>
    (chi3 (p.1+1):ℝ)*kernel (freq p.1) (s*(p.2+1))
  have hb : Summable b := by
    apply (kernel_double_summable s hs).of_norm_bounded
    intro p
    unfold b
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kernel_nonneg (freq_pos p.1) _)]
    exact mul_le_of_le_one_left (kernel_nonneg (freq_pos p.1) _) (chi_abs _)
  have h1 : (∑' k : ℕ, charExp (s*(k+1))/(k+1)) =
      (4/Real.sqrt 3)*s*(∑' k : ℕ, ∑' n : ℕ, b (n,k)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [charExp_kernel _ (by positivity)]
    have hk : (k:ℝ)+1 ≠ 0 := by positivity
    unfold b
    field_simp [hk] <;> ring
  have hswap : (∑' k : ℕ, ∑' n : ℕ, b (n,k)) =
      ∑' n : ℕ, ∑' k : ℕ, b (n,k) := by
    calc
      _ = ∑' p : ℕ × ℕ, b p.swap := by
        rw [hb.prod_symm.tsum_prod] <;> rfl
      _ = ∑' p : ℕ × ℕ, b p := (Equiv.prodComm ℕ ℕ).tsum_eq b
      _ = _ := hb.tsum_prod
  rw [W_exp_series s hs,h1,hswap]
  have hr :
      (∑' n : ℕ, (chi3 (n+1):ℝ)*rect (freq n) s) =
        s*(∑' n : ℕ, ∑' k : ℕ, b (n,k)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    change (chi3 (n+1):ℝ)*(s*(∑' k : ℕ, kernel (freq n) (s*(k+1)))) =
      s*(∑' k : ℕ, (chi3 (n+1):ℝ)*kernel (freq n) (s*(k+1)))
    rw [tsum_mul_left]
    ring
  rw [hr]
  ring

theorem W_exp_limit :
    Tendsto (fun s : ℝ => W (Real.exp (-s))) (𝓝[>] (0:ℝ))
      (𝓝 (-constantC)) := by
  have h := weighted_rect_limit.const_mul (-(4/Real.sqrt 3))
  have he : -(4/Real.sqrt 3)*
      (∑' n : ℕ, (chi3 (n+1):ℝ)*mass (freq n)) = -constantC := by
    linarith only [weighted_mass]
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (W_exp_rect s hs).symm

theorem W_limit :
    Tendsto W (𝓝[<] (1:ℝ)) (𝓝 (-constantC)) := by
  have hlog : Tendsto (fun q : ℝ => -Real.log q) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ => -Real.log q) (1:ℝ) :=
      (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).neg
    simpa only [Real.log_one,neg_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ q : ℝ in 𝓝[<] (1:ℝ), 0<q ∧ q<1 := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<1)),self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq,hq'⟩
  have hm : Tendsto (fun q : ℝ => -Real.log q) (𝓝[<] (1:ℝ))
      (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hlog,hp.mono fun q hq => neg_pos.mpr (Real.log_neg hq.1 hq.2)⟩
  apply (W_exp_limit.comp hm).congr'
  filter_upwards [hp] with q hq
  change W (Real.exp (- -Real.log q)) = W q
  rw [neg_neg,Real.exp_log hq.1]

end
end RNotes.PartI.Chapter14.Endpoint1436

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 14.3.6

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 14.3.6.
The statement is the proposition `RNotes.PartI.Chapter14.entry_14_3_6` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter14.Entry_14_3_6

open RNotes RNotes.PartI.Chapter14
open RNotes.PartI.Chapter14.Endpoint1436
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval

noncomputable section

private def ER (t : ℝ) : ℝ := qPochR t t

private theorem ER_pos {t : ℝ} (h0 : 0<t) (h1 : t<1) : 0<ER t := by
  have h : |t|<1 := by simpa [abs_of_pos h0] using h1
  exact qPochR_pos t t h h

private theorem ER_cast {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    (ER t:ℂ)=fMinus (t:ℂ) :=
  RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t
    (by simpa [abs_of_pos h0] using h1)

private theorem ER3_cast {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    (ER (t^3):ℂ)=fMinus ((t:ℂ)^3) := by
  simpa only [Complex.ofReal_pow] using
    ER_cast (pow_pos h0 3) (pow_lt_one₀ h0.le h1 (by decide : (3:ℕ) ≠ 0))

private def J (t : ℝ) : ℝ := ER t^9/(ER (t^3)^3*t)

private theorem J_pos {t : ℝ} (h0 : 0<t) (h1 : t<1) : 0<J t := by
  unfold J
  exact div_pos (pow_pos (ER_pos h0 h1) _)
    (mul_pos (pow_pos (ER_pos (pow_pos h0 3)
      (pow_lt_one₀ h0.le h1 (by decide : (3:ℕ) ≠ 0))) _) h0)

private theorem J_cast {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    (J t:ℂ)=fMinus (t:ℂ)^9/(fMinus ((t:ℂ)^3)^3*(t:ℂ)) := by
  unfold J
  push_cast
  rw [ER_cast h0 h1,ER3_cast h0 h1]

private theorem J_cast' {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    (J t:ℂ)=fMinus (t:ℂ)^9/((t:ℂ)*fMinus ((t:ℂ)^3)^3) := by
  rw [J_cast h0 h1,mul_comm (fMinus ((t:ℂ)^3)^3)]

/-- Transport the absolutely convergent real log series to the literal
complex product in the notebook statement. -/
private theorem weightedProduct_exp {q : ℝ} (h0 : 0<q) (h1 : q<1) :
    weightedProduct (q:ℂ) = (Real.exp (W q):ℂ) := by
  have hs : HasSum
      (fun n : ℕ => (((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1)) : ℝ):ℂ))
      (W q:ℂ) :=
    Complex.hasSum_ofReal.mpr (W_summable h0 h1).hasSum
  have hp := hs.cexp
  have hterm (n : ℕ) :
      Complex.exp (((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1)) : ℝ):ℂ) =
        (1-(q:ℂ)^(n+1))^((n+1:ℤ)*chi3 (n+1)) := by
    have hpos : 0 < 1-q^(n+1) :=
      sub_pos.mpr (pow_lt_one₀ h0.le h1 (by omega))
    have hcast : (((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1)) : ℝ):ℂ) =
        (((n+1:ℤ)*chi3 (n+1):ℤ):ℂ)*Complex.log (1-(q:ℂ)^(n+1)) := by
      rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
        ← Complex.ofReal_log hpos.le]
      push_cast
      ring
    have hnz : (1-(q:ℂ)^(n+1)) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [hcast,Complex.exp_int_mul,Complex.exp_log hnz]
  have hp' : HasProd (fun n : ℕ =>
      (1-(q:ℂ)^(n+1))^((n+1:ℤ)*chi3 (n+1))) (Complex.exp (W q:ℂ)) :=
    hp.congr_fun (fun n => (hterm n).symm)
  unfold weightedProduct
  rw [hp'.tprod_eq,Complex.ofReal_exp]

/-- The real part of any antiderivative supplied by 14.3.5 is
normalized by its product equation.  No choice of logarithm of an
arbitrary complex product is needed. -/
private theorem antiderivative_re
    (F : ℂ → ℂ) (q : ℝ) (h0 : 0<q) (h1 : q<1)
    (h : (Real.rpow q (1/9):ℂ)*weightedProduct (q:ℂ) =
      Complex.exp (F (q:ℂ)/9)) :
    (F (q:ℂ)).re = Real.log q+9*W q := by
  have hh := congrArg norm h
  have hpos : 0 < Real.rpow q (1/9:ℝ) * Real.exp (W q) :=
    mul_pos (Real.rpow_pos_of_pos h0 _) (Real.exp_pos _)
  rw [weightedProduct_exp h0 h1,← Complex.ofReal_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos,
    Complex.norm_exp] at hh
  have hr : (F (q:ℂ)/9).re = (F (q:ℂ)).re/9 := by
    have he : F (q:ℂ)/9 = F (q:ℂ)*((1/9:ℝ):ℂ) := by
      push_cast
      ring
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  have hpow : Real.rpow q (1/9:ℝ) = Real.exp (Real.log q*(1/9:ℝ)) := by
    simpa only [Real.rpow_eq_pow] using Real.rpow_def_of_pos h0 (1/9:ℝ)
  rw [hr,hpow,← Real.exp_add] at hh
  have he := Real.exp_injective hh
  linarith only [he]

private def H (q : ℝ) : ℝ :=
  if q=1 then -9*constantC else Real.log q+9*W q

private theorem H_one : H 1 = -9*constantC := by simp [H]

private theorem H_deriv (F : ℂ → ℂ)
    (hd : ∀ q : ℝ, domain q → HasDerivAt F
      (fMinus q^9/(q*fMinus (q^3)^3)) q)
    (he : ∀ q : ℝ, domain q →
      (Real.rpow q (1/9):ℂ)*weightedProduct q=Complex.exp (F q/9))
    (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    HasDerivAt H (J q) q := by
  have h := (hd q ⟨h0,h1⟩).real_of_complex
  change HasDerivAt (fun x : ℝ => (F (x:ℂ)).re)
    (fMinus (q:ℂ)^9/((q:ℂ)*fMinus ((q:ℂ)^3)^3)).re q at h
  rw [← J_cast' h0 h1,Complex.ofReal_re] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show q∈Ioo (0:ℝ) 1 from ⟨h0,h1⟩)]
    with x hx
  rw [H,if_neg hx.2.ne]
  exact (antiderivative_re F x hx.1 hx.2 (he x hx)).symm

private theorem H_left :
    Tendsto H (𝓝[<] (1:ℝ)) (𝓝 (-9*constantC)) := by
  have hlog : Tendsto Real.log (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa only [Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.mono_left
        nhdsWithin_le_nhds
  have h := hlog.add (W_limit.const_mul (9:ℝ))
  have hz : 0+9*(-constantC)=-9*constantC := by ring
  rw [hz] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hlt : x < (1:ℝ) := hx
  simp [H,hlt.ne]

private theorem H_continuous (F : ℂ → ℂ)
    (hd : ∀ q : ℝ, domain q → HasDerivAt F
      (fMinus q^9/(q*fMinus (q^3)^3)) q)
    (he : ∀ q : ℝ, domain q →
      (Real.rpow q (1/9):ℂ)*weightedProduct q=Complex.exp (F q/9))
    (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    ContinuousOn H (Icc q 1) := by
  intro t ht
  by_cases ht' : t=1
  · subst t
    have hset : Icc q 1 = Ico q 1 ∪ {1} := by
      ext x
      simp only [mem_Icc,mem_Ico,mem_union,mem_singleton_iff]
      constructor
      · rintro ⟨hx,hy⟩
        rcases lt_or_eq_of_le hy with hlt | heq
        · exact Or.inl ⟨hx,hlt⟩
        · exact Or.inr heq
      · rintro (⟨hx,hy⟩ | rfl)
        · exact ⟨hx,hy.le⟩
        · exact ⟨h1.le,le_rfl⟩
    change Tendsto H (𝓝[Icc q 1] (1:ℝ)) (𝓝 (H 1))
    rw [hset,nhdsWithin_union,tendsto_sup]
    constructor
    · rw [H_one]
      exact H_left.mono_left (nhdsWithin_mono _ fun x hx => hx.2)
    · simpa only [nhdsWithin_singleton] using (tendsto_pure_nhds H (1:ℝ))
  · exact (H_deriv F hd he t (h0.trans_le ht.1)
      (lt_of_le_of_ne ht.2 ht')).continuousAt.continuousWithinAt

private theorem integral_J (F : ℂ → ℂ)
    (hd : ∀ q : ℝ, domain q → HasDerivAt F
      (fMinus q^9/(q*fMinus (q^3)^3)) q)
    (he : ∀ q : ℝ, domain q →
      (Real.rpow q (1/9):ℂ)*weightedProduct q=Complex.exp (F q/9))
    (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    IntervalIntegrable J volume q 1 ∧
      (∫ t in q..1, J t)= -9*constantC-(Real.log q+9*W q) := by
  have hc := H_continuous F hd he q h0 h1
  have hder : ∀ t∈Ioo q 1, HasDerivAt H (J t) t := by
    intro t ht
    exact H_deriv F hd he t (h0.trans ht.1) ht.2
  have hp : ∀ t∈Ioo q 1, 0≤J t := by
    intro t ht
    exact (J_pos (h0.trans ht.1) ht.2).le
  have hi : IntervalIntegrable J volume q 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [uIcc_of_le h1.le] using hc
    · simpa only [min_eq_left h1.le,max_eq_right h1.le] using hder
    · simpa only [min_eq_left h1.le,max_eq_right h1.le] using hp
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1.le hc hder hi
  have hqval : H q=Real.log q+9*W q := by simp [H,h1.ne]
  rw [H_one,hqval] at hh
  exact ⟨hi,hh⟩

private theorem integral_cast (q : ℝ) (h0 : 0<q) (h1 : q<1)
    (hi : IntervalIntegrable J volume q 1) :
    (∫ t in q..1, fMinus t^9/(fMinus (t^3)^3*t)) =
      ((∫ t in q..1, J t : ℝ):ℂ) := by
  calc
    _ = ∫ t in q..1, (J t:ℂ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le h1.le
      intro t ht
      exact (J_cast (h0.trans ht.1) ht.2).symm
    _ = _ := Complex.ofRealCLM.intervalIntegral_comp_comm hi

/-- Entry 14.3.6: `entry_14_3_6` holds for all parameters. -/
theorem entry_14_3_6  : RNotes.PartI.Chapter14.entry_14_3_6  := by
  unfold RNotes.PartI.Chapter14.entry_14_3_6
  intro q hq
  obtain ⟨h0,h1⟩ := hq
  obtain ⟨F,hd,he⟩ :=
    RNotes.PartI.Chapter14.Entry_14_3_5.entry_14_3_5
  obtain ⟨hi,hI⟩ := integral_J F hd he q h0 h1
  rw [integral_cast q h0 h1 hi,weightedProduct_exp h0 h1]
  have hreal : -constantC-(1/9:ℝ)*(∫ t in q..1, J t) =
      Real.log q/9+W q := by rw [hI]; ring
  have hcomplex :
      -(constantC:ℂ)-((1/9:ℝ):ℂ)*((∫ t in q..1, J t : ℝ):ℂ) =
      ((Real.log q/9+W q : ℝ):ℂ) := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_mul] using
      congrArg Complex.ofReal hreal
  try simp only [Complex.ofReal_neg]
  rw [hcomplex,← Complex.ofReal_exp,← Complex.ofReal_mul]
  have hpow : Real.rpow q (1/9:ℝ) = Real.exp (Real.log q*(1/9:ℝ)) := by
    simpa only [Real.rpow_eq_pow] using Real.rpow_def_of_pos h0 (1/9:ℝ)
  apply congrArg Complex.ofReal
  change Real.rpow q (1/9:ℝ) * Real.exp (W q) =
    Real.exp (Real.log q/9+W q)
  rw [hpow,← Real.exp_add]
  congr 1 <;> ring

end

end RNotes.PartI.Chapter14.Entry_14_3_6

end


/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_14_3_6_a`

Title: Endpoint-normalized character eta integral.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.6, p. 318, eq. (14.3.1).
Follows from: `RNotes.PartI.Chapter14.Entry_14_3_6.entry_14_3_6`. Proves the statement def RNotes.PartI.Chapter14.entry_14_3_6: q^(1/9) weightedProduct q = exp(-C - (1/9) integral_q^1 f(-t)^9/(f(-t^3)^3 t)) with the same constant C = 3 sqrt3/(4 pi) sum chi3(n)/n^2; 0 sorry (uses Entry_14_3_5 and Entry_14_3_6_Log, also sorry-free). Confidence medium-high (ch14A/ch14C definitions not available locally; read from the nl).
Difference: the rnote statement is an equation in `ℂ` with `Complex.exp` of a complex interval integral and complex `phi`/`psi`; the node is real: `.re` of the theta values, `Real.exp`, and a real interval integral (interval integral `q..1` versus a set integral over `Set.Ioo q 1`; equal by `integral_of_le` and Ioc/Ioo a.e. equality)
Difference: the node adds conjuncts absent from rnote: `Multipliable` of the real product, nonvanishing of `f(-t^3)` on `Ioo q 1`, and `IntegrableOn` of the integrand on `Ioo q 1` (the improper-integral convergence)
Difference: rnote's constant is `constantC` and product is `weightedProduct` over `ℂ`; the node uses `ch14C`, `ch14A`, `ch14Chi3` (name-only unless their definitions differ; not checked)
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartI.Chapter14
open RNotes.PartI.Chapter14.Endpoint1436
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval

noncomputable section

/- The endpoint lemmas below are the proof bodies of the corresponding
   private lemmas in RNotes.PartI.Chapter14.Entry_14_3_6 at the pinned
   commit. They are local here because those declarations are private. -/

private def ER (t : ℝ) : ℝ := qPochR t t

private theorem ER_pos {t : ℝ} (h0 : 0<t) (h1 : t<1) : 0<ER t := by
  have h : |t|<1 := by simpa [abs_of_pos h0] using h1
  exact qPochR_pos t t h h

private theorem ER_cast {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    (ER t:ℂ)=fMinus (t:ℂ) :=
  RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t
    (by simpa [abs_of_pos h0] using h1)

private theorem ER3_cast {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    (ER (t^3):ℂ)=fMinus ((t:ℂ)^3) := by
  simpa only [Complex.ofReal_pow] using
    ER_cast (pow_pos h0 3) (pow_lt_one₀ h0.le h1 (by decide : (3:ℕ) ≠ 0))

private def J (t : ℝ) : ℝ := ER t^9/(ER (t^3)^3*t)

private theorem J_pos {t : ℝ} (h0 : 0<t) (h1 : t<1) : 0<J t := by
  unfold J
  exact div_pos (pow_pos (ER_pos h0 h1) _)
    (mul_pos (pow_pos (ER_pos (pow_pos h0 3)
      (pow_lt_one₀ h0.le h1 (by decide : (3:ℕ) ≠ 0))) _) h0)

private theorem J_cast {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    (J t:ℂ)=fMinus (t:ℂ)^9/(fMinus ((t:ℂ)^3)^3*(t:ℂ)) := by
  unfold J
  push_cast
  rw [ER_cast h0 h1,ER3_cast h0 h1]

private theorem J_cast' {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    (J t:ℂ)=fMinus (t:ℂ)^9/((t:ℂ)*fMinus ((t:ℂ)^3)^3) := by
  rw [J_cast h0 h1,mul_comm (fMinus ((t:ℂ)^3)^3)]

/-- Transport the absolutely convergent real log series to the literal
complex product in the notebook statement. -/
private theorem weightedProduct_exp {q : ℝ} (h0 : 0<q) (h1 : q<1) :
    weightedProduct (q:ℂ) = (Real.exp (W q):ℂ) := by
  have hs : HasSum
      (fun n : ℕ => (((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1)) : ℝ):ℂ))
      (W q:ℂ) :=
    Complex.hasSum_ofReal.mpr (W_summable h0 h1).hasSum
  have hp := hs.cexp
  have hterm (n : ℕ) :
      Complex.exp (((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1)) : ℝ):ℂ) =
        (1-(q:ℂ)^(n+1))^((n+1:ℤ)*chi3 (n+1)) := by
    have hpos : 0 < 1-q^(n+1) :=
      sub_pos.mpr (pow_lt_one₀ h0.le h1 (by omega))
    have hcast : (((n+1:ℝ)*(chi3 (n+1):ℝ)*Real.log (1-q^(n+1)) : ℝ):ℂ) =
        (((n+1:ℤ)*chi3 (n+1):ℤ):ℂ)*Complex.log (1-(q:ℂ)^(n+1)) := by
      rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
        ← Complex.ofReal_log hpos.le]
      push_cast
      ring
    have hnz : (1-(q:ℂ)^(n+1)) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [hcast,Complex.exp_int_mul,Complex.exp_log hnz]
  have hp' : HasProd (fun n : ℕ =>
      (1-(q:ℂ)^(n+1))^((n+1:ℤ)*chi3 (n+1))) (Complex.exp (W q:ℂ)) :=
    hp.congr_fun (fun n => (hterm n).symm)
  unfold weightedProduct
  rw [hp'.tprod_eq,Complex.ofReal_exp]

/-- The real part of any antiderivative supplied by 14.3.5 is
normalized by its product equation.  No choice of logarithm of an
arbitrary complex product is needed. -/
private theorem antiderivative_re
    (F : ℂ → ℂ) (q : ℝ) (h0 : 0<q) (h1 : q<1)
    (h : (Real.rpow q (1/9):ℂ)*weightedProduct (q:ℂ) =
      Complex.exp (F (q:ℂ)/9)) :
    (F (q:ℂ)).re = Real.log q+9*W q := by
  have hh := congrArg norm h
  have hpos : 0 < Real.rpow q (1/9:ℝ) * Real.exp (W q) :=
    mul_pos (Real.rpow_pos_of_pos h0 _) (Real.exp_pos _)
  rw [weightedProduct_exp h0 h1,← Complex.ofReal_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos,
    Complex.norm_exp] at hh
  have hr : (F (q:ℂ)/9).re = (F (q:ℂ)).re/9 := by
    have he : F (q:ℂ)/9 = F (q:ℂ)*((1/9:ℝ):ℂ) := by
      push_cast
      ring
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  have hpow : Real.rpow q (1/9:ℝ) = Real.exp (Real.log q*(1/9:ℝ)) := by
    simpa only [Real.rpow_eq_pow] using Real.rpow_def_of_pos h0 (1/9:ℝ)
  rw [hr,hpow,← Real.exp_add] at hh
  have he := Real.exp_injective hh
  linarith only [he]

private def H (q : ℝ) : ℝ :=
  if q=1 then -9*constantC else Real.log q+9*W q

private theorem H_one : H 1 = -9*constantC := by simp [H]

private theorem H_deriv (F : ℂ → ℂ)
    (hd : ∀ q : ℝ, domain q → HasDerivAt F
      (fMinus q^9/(q*fMinus (q^3)^3)) q)
    (he : ∀ q : ℝ, domain q →
      (Real.rpow q (1/9):ℂ)*weightedProduct q=Complex.exp (F q/9))
    (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    HasDerivAt H (J q) q := by
  have h := (hd q ⟨h0,h1⟩).real_of_complex
  change HasDerivAt (fun x : ℝ => (F (x:ℂ)).re)
    (fMinus (q:ℂ)^9/((q:ℂ)*fMinus ((q:ℂ)^3)^3)).re q at h
  rw [← J_cast' h0 h1,Complex.ofReal_re] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show q∈Ioo (0:ℝ) 1 from ⟨h0,h1⟩)]
    with x hx
  rw [H,if_neg hx.2.ne]
  exact (antiderivative_re F x hx.1 hx.2 (he x hx)).symm

private theorem H_left :
    Tendsto H (𝓝[<] (1:ℝ)) (𝓝 (-9*constantC)) := by
  have hlog : Tendsto Real.log (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa only [Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.mono_left
        nhdsWithin_le_nhds
  have h := hlog.add (W_limit.const_mul (9:ℝ))
  have hz : 0+9*(-constantC)=-9*constantC := by ring
  rw [hz] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hlt : x < (1:ℝ) := hx
  simp [H,hlt.ne]

private theorem H_continuous (F : ℂ → ℂ)
    (hd : ∀ q : ℝ, domain q → HasDerivAt F
      (fMinus q^9/(q*fMinus (q^3)^3)) q)
    (he : ∀ q : ℝ, domain q →
      (Real.rpow q (1/9):ℂ)*weightedProduct q=Complex.exp (F q/9))
    (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    ContinuousOn H (Icc q 1) := by
  intro t ht
  by_cases ht' : t=1
  · subst t
    have hset : Icc q 1 = Ico q 1 ∪ {1} := by
      ext x
      simp only [mem_Icc,mem_Ico,mem_union,mem_singleton_iff]
      constructor
      · rintro ⟨hx,hy⟩
        rcases lt_or_eq_of_le hy with hlt | heq
        · exact Or.inl ⟨hx,hlt⟩
        · exact Or.inr heq
      · rintro (⟨hx,hy⟩ | rfl)
        · exact ⟨hx,hy.le⟩
        · exact ⟨h1.le,le_rfl⟩
    change Tendsto H (𝓝[Icc q 1] (1:ℝ)) (𝓝 (H 1))
    rw [hset,nhdsWithin_union,tendsto_sup]
    constructor
    · rw [H_one]
      exact H_left.mono_left (nhdsWithin_mono _ fun x hx => hx.2)
    · simpa only [nhdsWithin_singleton] using (tendsto_pure_nhds H (1:ℝ))
  · exact (H_deriv F hd he t (h0.trans_le ht.1)
      (lt_of_le_of_ne ht.2 ht')).continuousAt.continuousWithinAt

private theorem integral_J (F : ℂ → ℂ)
    (hd : ∀ q : ℝ, domain q → HasDerivAt F
      (fMinus q^9/(q*fMinus (q^3)^3)) q)
    (he : ∀ q : ℝ, domain q →
      (Real.rpow q (1/9):ℂ)*weightedProduct q=Complex.exp (F q/9))
    (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    IntervalIntegrable J volume q 1 ∧
      (∫ t in q..1, J t)= -9*constantC-(Real.log q+9*W q) := by
  have hc := H_continuous F hd he q h0 h1
  have hder : ∀ t∈Ioo q 1, HasDerivAt H (J t) t := by
    intro t ht
    exact H_deriv F hd he t (h0.trans ht.1) ht.2
  have hp : ∀ t∈Ioo q 1, 0≤J t := by
    intro t ht
    exact (J_pos (h0.trans ht.1) ht.2).le
  have hi : IntervalIntegrable J volume q 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [uIcc_of_le h1.le] using hc
    · simpa only [min_eq_left h1.le,max_eq_right h1.le] using hder
    · simpa only [min_eq_left h1.le,max_eq_right h1.le] using hp
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1.le hc hder hi
  have hqval : H q=Real.log q+9*W q := by simp [H,h1.ne]
  rw [H_one,hqval] at hh
  exact ⟨hi,hh⟩

private theorem e1436a_chi (n : ℕ) : ch14Chi3 n = chi3 n := by
  have h : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h | h | h <;> simp [ch14Chi3, chi3, h]

private theorem e1436a_constant : ch14C = constantC := by
  simp only [ch14C, constantC, e1436a_chi, Nat.cast_add, Nat.cast_one]

private theorem e1436a_euler (z : ℂ) : eulerF z = fMinus z := rfl

private theorem e1436a_euler_re (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (eulerF (t : ℂ)).re = ER t := by
  rw [e1436a_euler, ← ER_cast h0 h1, Complex.ofReal_re]

private theorem e1436a_euler_re3 (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (eulerF ((t : ℂ)^3)).re = ER (t^3) := by
  rw [← Complex.ofReal_pow t 3]
  exact e1436a_euler_re (t^3) (pow_pos h0 3)
    (pow_lt_one₀ h0.le h1 (by decide : (3 : ℕ) ≠ 0))

/-- The real product converges to the exponential of the same log series. -/
private theorem e1436a_real_product (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    HasProd (fun n : ℕ =>
      (1 - q^(n+1))^(((n+1 : ℕ) : ℤ)*ch14Chi3 (n+1))) (Real.exp (W q)) := by
  have hs : HasSum
      (fun n : ℕ => (n+1 : ℝ)*(chi3 (n+1) : ℝ)*Real.log (1-q^(n+1)))
      (W q) := (W_summable h0 h1).hasSum
  have ht (n : ℕ) :
      Real.exp ((n+1 : ℝ)*(chi3 (n+1) : ℝ)*Real.log (1-q^(n+1))) =
        (1-q^(n+1))^(((n+1 : ℕ) : ℤ)*ch14Chi3 (n+1)) := by
    have hpos : 0 < 1-q^(n+1) :=
      sub_pos.mpr (pow_lt_one₀ h0.le h1 (by omega))
    rw [← Real.rpow_intCast (1-q^(n+1)) (((n+1 : ℕ) : ℤ)*ch14Chi3 (n+1)),
      Real.rpow_def_of_pos hpos]
    congr 1
    rw [e1436a_chi]
    push_cast
    ring
  exact hs.rexp.congr_fun (fun n => (ht n).symm)

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter14
open RNotes.PartI.Chapter14.Endpoint1436
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Multipliable (fun n : ℕ => (1 - q ^ (n + 1)) ^ (((n + 1 : ℕ) : ℤ) * ch14Chi3 (n + 1))) ∧
    (∀ t : ℝ, t ∈ Set.Ioo q 1 → (eulerF ((t : ℂ) ^ 3)).re ≠ 0) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ => (eulerF (t : ℂ)).re ^ 9 / ((eulerF ((t : ℂ) ^ 3)).re ^ 3 * t)) (Set.Ioo q 1) ∧
    ch14A q = Real.exp (-ch14C - (1 / 9 : ℝ) *
      ∫ t in Set.Ioo q 1, (eulerF (t : ℂ)).re ^ 9 / ((eulerF ((t : ℂ) ^ 3)).re ^ 3 * t)) := by
  obtain ⟨F, hd, he⟩ := RNotes.PartI.Chapter14.Entry_14_3_5.entry_14_3_5
  obtain ⟨hi, hI⟩ := integral_J F hd he q h0 h1
  have hp := e1436a_real_product q h0 h1
  let g : ℝ → ℝ := fun t =>
    (eulerF (t : ℂ)).re ^ 9 / ((eulerF ((t : ℂ)^3)).re ^ 3 * t)
  have hg : EqOn g J (Ioo q 1) := by
    intro t ht
    change (eulerF (t : ℂ)).re ^ 9 /
      ((eulerF ((t : ℂ)^3)).re ^ 3 * t) = J t
    rw [e1436a_euler_re t (h0.trans ht.1) ht.2,
      e1436a_euler_re3 t (h0.trans ht.1) ht.2]
    rfl
  have hiJ : IntegrableOn J (Ioo q 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h1.le).mp hi
  have hig : IntegrableOn g (Ioo q 1) volume :=
    hiJ.congr_fun hg.symm measurableSet_Ioo
  have hIg : (∫ t in Ioo q 1, g t) =
      -9*constantC-(Real.log q+9*W q) := by
    calc
      _ = ∫ t in Ioo q 1, J t := setIntegral_congr_fun measurableSet_Ioo hg
      _ = ∫ t in q..1, J t := by
        rw [intervalIntegral.integral_of_le h1.le, integral_Ioc_eq_integral_Ioo]
      _ = _ := hI
  have hA : ch14A q = Real.rpow q (1/9 : ℝ) * Real.exp (W q) := by
    unfold ch14A
    rw [hp.tprod_eq]
  refine ⟨hp.multipliable, ?_, hig, ?_⟩
  · intro t ht
    rw [e1436a_euler_re3 t (h0.trans ht.1) ht.2]
    exact (ER_pos (pow_pos (h0.trans ht.1) 3)
      (pow_lt_one₀ (h0.trans ht.1).le ht.2 (by decide : (3 : ℕ) ≠ 0))).ne'
  · change ch14A q = Real.exp (-ch14C - (1/9 : ℝ) * ∫ t in Ioo q 1, g t)
    rw [hA, e1436a_constant, hIg]
    have hpow : Real.rpow q (1/9 : ℝ) = Real.exp (Real.log q*(1/9 : ℝ)) :=
      Real.rpow_def_of_pos h0 (1/9 : ℝ)
    rw [hpow, ← Real.exp_add]
    congr 1 <;> ring
