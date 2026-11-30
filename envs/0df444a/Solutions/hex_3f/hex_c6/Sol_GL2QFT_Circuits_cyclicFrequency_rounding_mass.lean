-- Prove2me | solution 1 for GL2QFT.Circuits.cyclicFrequency_rounding_mass
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T06:15:13.462139+00:00
-- url     : https://prove2.me/submissions/8acf5e73-458a-4079-bb00-aa4232680bc0

import Definitions.hex_6f.hex_27.Def_GL2QFT_Circuits_CyclicFrequency
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! The normalized Fourier orthogonality argument uses the accepted cyclic-QFT
sketch  on Prove2Me (Apache-2.0). -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity
namespace FrequencyMath
variable {n : ℕ} [NeZero n]
lemma chi (x y : ZMod n) :
    qftModMat n y x = FieldData.isqrt n * ZMod.stdAddChar (x*y) := by
  have h := ZMod.toCircle_natCast (N := n) (x.val*y.val)
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at h
  simpa only [qftModMat, Matrix.of_apply, Nat.cast_mul, ZMod.stdAddChar_apply, h]

lemma chi_star (t : ZMod n) : star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change star ((ZMod.toCircle t : Circle) : ℂ) = ((ZMod.toCircle (-t) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

lemma scale (n : ℕ) [NeZero n] :
    (FieldData.isqrt n * FieldData.isqrt n) * (n : ℂ) = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := Real.sq_sqrt hn.le
  have hsp := Real.sqrt_pos.2 hn
  simp only [FieldData.isqrt]
  norm_cast
  field_simp
  nlinarith

lemma scale_star (n : ℕ) : star (FieldData.isqrt n) = FieldData.isqrt n := by
  simp [FieldData.isqrt, RCLike.star_def]

lemma orthogonal (a x : ZMod n) :
    ∑ z, star (qftModMat n z a) * qftModMat n z x = if a = x then 1 else 0 := by
  have hs (t : ZMod n) : ∑ z, ZMod.stdAddChar (t*z) = if t=0 then (n:ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
  have term (z : ZMod n) : star (qftModMat n z a) * qftModMat n z x =
      (FieldData.isqrt n * FieldData.isqrt n) * ZMod.stdAddChar ((x-a)*z) := by
    rw [chi, chi, star_mul, chi_star, scale_star, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, hs]
  by_cases h : a=x
  · subst x; simpa using scale n
  · simp [sub_ne_zero.mpr (Ne.symm h), h]


lemma norm_phase (t : ℝ) : ‖phase t‖=1 := by simp [phase,Complex.norm_exp]
lemma phase_add (s t : ℝ) : phase (s+t)=phase s*phase t := by
  unfold phase;rw [←Complex.exp_add];congr 1;push_cast;ring
lemma phase_int (k : ℤ) : phase (k:ℝ)=1 := by
  unfold phase;convert Complex.exp_int_mul_two_pi_mul_I k using 2 <;> push_cast <;> ring
lemma phase_pow (t : ℝ) (k : ℕ) : (phase t)^k=phase ((k:ℝ)*t) := by
  unfold phase;rw [←Complex.exp_nat_mul];congr 1;push_cast;ring
lemma phase_star (t : ℝ) : star (phase t)=phase (-t) := by simp [phase,RCLike.star_def,←Complex.exp_conj,map_ofNat]
lemma fourier_eq (x y : ZMod n) : qftModMat n y x=FieldData.isqrt n*phase ((x.val:ℝ)*y.val/n) := by
  unfold qftModMat phase;simp only [Matrix.of_apply];congr 2;push_cast;ring
lemma symm_fourier (x y : ZMod n) : qftModMat n x y=qftModMat n y x := by simp only [chi,mul_comm x y]
lemma sq_scale (n : ℕ) [NeZero n] : FieldData.isqrt n*FieldData.isqrt n=(n:ℂ)⁻¹ := by
  apply (eq_inv_of_mul_eq_one_left (scale n))
lemma Fourier_le_one (x y : ZMod n) : ‖qftModMat n x y‖≤1 := by
  rw [fourier_eq,norm_mul,norm_phase,mul_one];simp only [FieldData.isqrt,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply inv_le_one_of_one_le₀;apply Real.one_le_sqrt.mpr;exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))

lemma zmod_range {M : ℕ} [NeZero M] {α : Type} [AddCommMonoid α] (f : ℕ → α) :
    ∑ j : ZMod M,f j.val=∑ j ∈ Finset.range M,f j := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M);subst M
  exact Fin.sum_univ_eq_sum_range _ _
lemma prob_re (z : ℂ) : (star z*z).re=‖z‖^2 := by
  rw [RCLike.star_def,mul_comm,Complex.mul_conj];exact Complex.normSq_eq_norm_sq z

def seed (M : ℕ) (v : ℝ) (j : ZMod M) := FieldData.isqrt M*phase ((j.val:ℝ)*v)
lemma clock_transform (N M : ℕ) [NeZero M] (x : ZMod N) (y : ZMod M) :
    amplitude N M x y = ∑ j : ZMod M,star (qftModMat M j y)*seed M ((x.val:ℝ)/N) j := by
  unfold amplitude;rw [Finset.mul_sum,←zmod_range (fun j => (M:ℂ)⁻¹ * (phase ((x.val:ℝ)/N-(y.val:ℝ)/M))^j)]
  apply Finset.sum_congr rfl;intro j _
  rw [phase_pow,fourier_eq,star_mul,scale_star,phase_star,seed,←sq_scale]
  rw [show (j.val:ℝ)*((x.val:ℝ)/N-(y.val:ℝ)/M) = -((y.val:ℝ)*j.val/M)+((j.val:ℝ)*((x.val:ℝ)/N)) by ring,phase_add];ring
lemma parseval (M : ℕ) [NeZero M] (v : ZMod M → ℂ) :
    ∑ y : ZMod M,star (∑ j : ZMod M,star (qftModMat M j y)*v j)*(∑ j : ZMod M,star (qftModMat M j y)*v j)=
    ∑ j : ZMod M,star (v j)*v j := by
  simp only [star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  rw [Finset.sum_comm]
  calc _ = ∑ k : ZMod M,(star (v k)*v j)*(∑ y : ZMod M,star (qftModMat M y j)*qftModMat M y k) := by
             apply Finset.sum_congr rfl;intro k _;rw [Finset.mul_sum]
             apply Finset.sum_congr rfl;intro y _;rw [symm_fourier j y,symm_fourier k y];ring
       _ = _ := by simp_rw [orthogonal];simp
lemma normalization (N M : ℕ) [NeZero M] (x : ZMod N) : (∑ y : ZMod M,‖amplitude N M x y‖^2)=1 := by
  let v := seed M ((x.val:ℝ)/N)
  have h : (∑ y : ZMod M,star (amplitude N M x y)*amplitude N M x y)=1 := by
    simp_rw [clock_transform];rw [parseval]
    have he (j : ZMod M) : star (v j)*v j=(M:ℂ)⁻¹ := by
      unfold v seed;rw [star_mul,scale_star,phase_star,←sq_scale];let t := (j.val:ℝ)*((x.val:ℝ)/N)
      change (phase (-t)*_)*(_*phase t)=_
      calc _ = (FieldData.isqrt M*FieldData.isqrt M)*(phase (-t)*phase t) := by ring
           _ = _ := by rw [←phase_add,neg_add_cancel];simp [phase]
    change (∑ j : ZMod M,star (v j)*v j)=1
    simp_rw [he];simp [ZMod.card,NeZero.ne M]
  have hh := congrArg Complex.re h
  simpa only [Complex.re_sum,prob_re,Complex.one_re] using hh
end FrequencyMath
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency GL2QFT.Circuits.CyclicPhase QAlgorithms
namespace FrequencyMath

lemma gap {N M : ℕ} [NeZero N] [NeZero M] (x : ZMod N) (y : ZMod M) (h : readout N M y≠x)
    (d : ℝ) (hd : d=(x.val:ℝ)/N-(y.val:ℝ)/M) (k : ℤ) : 1/(2*(N:ℝ))≤|d-k| := by
  have hn : (0:ℝ)< N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply le_of_not_gt;intro hh
  have H : |(N:ℝ)*(d-k)|<1/2 := by
    rw [abs_mul,abs_of_pos hn];have H := (lt_div_iff₀ (by positivity : (0:ℝ)<2*N)).mp hh;nlinarith
  let z : ℤ := (x.val:ℤ)-(N:ℤ)*k
  have dz : ((z:ℤ):ℝ)-(N:ℝ)*y.val/M=N*(d-k) := by
    rw [hd];dsimp [z];push_cast;field_simp;ring
  have Z : round ((N:ℝ)*y.val/M)=z := by
    apply round_eq_iff.mpr
    rw [←dz,abs_lt] at H;exact ⟨by linarith [H.2],by linarith [H.1]⟩
  apply h;unfold readout;rw [Z];simp [z,ZMod.natCast_zmod_val]
lemma gap_circle (d : ℝ) : 4*|d-round d|≤‖phase d-1‖ := by
  let e := d-round d
  have ee : phase d=phase e := by
    calc _=phase (e+(round d:ℤ)) := by congr 1;dsimp [e];ring
         _=_ := by rw [phase_add,phase_int,mul_one]
  rw [ee];unfold phase;rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have h0 := abs_sub_round d
  have hh : |Real.pi*e|≤ Real.pi/2 := by rw [abs_mul,abs_of_pos Real.pi_pos];dsimp [e];nlinarith [mul_le_mul_of_nonneg_left h0 Real.pi_pos.le]
  have H := Real.mul_abs_le_abs_sin hh
  rw [abs_mul,abs_of_pos Real.pi_pos] at H
  have he : 2/Real.pi*(Real.pi*|e|)=2*|e| := by field_simp
  rw [he] at H
  rw [show 2*Real.pi*e/2=Real.pi*e by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*|e|≤_;linarith
lemma amplitude_bad {N M : ℕ} [NeZero N] [NeZero M] (x : ZMod N) (y : ZMod M) (h : readout N M y≠x) :
    ‖amplitude N M x y‖≤(N:ℝ)/M := by
  let d := (x.val:ℝ)/N-(y.val:ℝ)/M
  let r := phase d
  let S := ∑ j ∈ Finset.range M,r^j
  have hn : (0:ℝ)< N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : (0:ℝ)< M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hgap := gap x y h d rfl (round d)
  have hcirc := gap_circle d
  have hsep : 2/(N:ℝ)≤‖r-1‖ := by
    have hh : (2:ℝ)/N=4*(1/(2*(N:ℝ))) := by field_simp;ring
    rw [hh];exact (mul_le_mul_of_nonneg_left hgap (by norm_num)).trans hcirc
  have hmul : ‖S‖*‖r-1‖≤2 := by
    rw [←norm_mul,show S*(r-1)=r^M-1 from geom_sum_mul _ _]
    apply (norm_sub_le _ _).trans;rw [norm_pow,norm_phase,one_pow,norm_one];norm_num
  have hb : ‖S‖≤(N:ℝ) := by
    have h₁ := (mul_le_mul_of_nonneg_left hsep (norm_nonneg S)).trans hmul
    rw [←mul_div_assoc] at h₁;have h₂ := (div_le_iff₀ hn).mp h₁;linarith
  change ‖(M:ℂ)⁻¹*S‖≤_
  rw [norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)
theorem mass (N M : ℕ) [NeZero N] [NeZero M] (x : ZMod N) : 1-(N:ℝ)^2/M≤ success N M x := by
  have hm : (0:ℝ)< M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let bad := fun y : ZMod M => if readout N M y=x then 0 else ‖amplitude N M x y‖^2
  have hbad (y : ZMod M) : bad y≤((N:ℝ)/M)^2 := by
    unfold bad;split
    · positivity
    · exact sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (amplitude_bad _ _ ‹_›)
  have hsum : (∑ y : ZMod M,bad y)≤(N:ℝ)^2/M := by
    apply (Finset.sum_le_sum (fun y (_ : y∈Finset.univ) => hbad y)).trans
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    apply le_of_eq;field_simp
  have ht : success N M x+(∑ y : ZMod M,bad y)=1 := by
    unfold success;rw [←Finset.sum_add_distrib,←normalization N M x]
    apply Finset.sum_congr rfl;intro y _;unfold bad;split <;> simp_all
  linarith
end FrequencyMath
end


open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency QAlgorithms

theorem solution (N M : ℕ) [NeZero N] [NeZero M] (x : ZMod N) :
    1-(N:ℝ)^2/M ≤ success N M x := FrequencyMath.mass N M x
