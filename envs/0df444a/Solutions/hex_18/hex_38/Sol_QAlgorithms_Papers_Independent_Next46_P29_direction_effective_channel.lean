-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P29.direction_effective_channel
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T13:49:34.60346+00:00
-- url     : https://prove2.me/submissions/32c93882-48d3-409a-ad0f-6e05b0367206

import Definitions.hex_b9.hex_53.Def_QAlgorithms_Papers_Independent_Next46_P29
noncomputable section

open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace Spin
open QAlgorithms.Papers.Independent.Information100.P34 (dephasing)
open QAlgorithms.Papers.Independent.Information100.P71 (IsSubchannel)
variable {k : ℕ}
abbrev H (k : ℕ) := Fin (k+1) × Fin 2
def tot (i : H k) := i.1.val + i.2.val
def wt (i : H k) : ℝ := if i.2 = 0 then (k:ℝ)+1-i.1.val else i.1.val+1
lemma wp (i : H k) : 0 ≤ wt i := by
  have h : (i.1.val:ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp i.1.isLt
  unfold wt; split <;> linarith
lemma diagP (i : H k) : spinPlus k i i = (k+1:ℂ)⁻¹ * (wt i:ℂ) := by
  obtain ⟨n,a⟩ := i
  fin_cases a <;>
    simp [spinPlus,spinCoupling,Matrix.kronecker,Matrix.kroneckerMap_apply,spinZ,Matrix.single_apply,wt] <;> ring_nf <;> simp
lemma plus (i j : H k) : spinPlus k i j =
    if tot i = tot j then (k+1:ℂ)⁻¹ * (Real.sqrt (wt i):ℂ) * (Real.sqrt (wt j):ℂ) else 0 := by
  by_cases he : i=j
  · subst j
    rw [diagP,if_pos rfl,mul_assoc,← Complex.ofReal_mul,Real.mul_self_sqrt (wp _)]
  obtain ⟨n,a⟩ := i
  obtain ⟨m,b⟩ := j
  fin_cases a <;> fin_cases b <;>
    simp [spinPlus,spinCoupling,Matrix.kronecker,Matrix.kroneckerMap_apply,spinZ,Matrix.single_apply,wt,
      Matrix.one_apply,Matrix.diagonal_apply,spinRaise,tot,apply_ite (starRingEnd ℂ)] at he ⊢
  · simp [he,show n.val ≠ m.val by omega] <;> omega
  · by_cases h : n.val = m.val+1
    · rw [if_pos h,if_pos h,h]
      push_cast
      rw [Real.sqrt_mul (by positivity)]
      ring_nf
      push_cast; ring
    · simp [h]
  · by_cases h : m.val = n.val+1
    · rw [if_pos h,if_pos h.symm,h]
      push_cast
      rw [Real.sqrt_mul (by positivity)]
      ring_nf
      push_cast; ring
    · simp [h,Ne.symm h]
  · simp [he,show n.val ≠ m.val by omega]
def col (k : ℕ) : Matrix (H k) (Fin (k+2)) ℂ :=
  Matrix.of fun i n => if tot i = n.val then (Real.sqrt (wt i):ℂ) else 0
lemma pGram (k : ℕ) : spinPlus k = (k+1:ℂ)⁻¹ • (col k * (col k)ᴴ) := by
  ext i j
  let n : Fin (k+2) := ⟨tot i, by unfold tot; omega⟩
  have e (m : Fin (k+2)) : tot i = m.val ↔ n=m := by rw [Fin.ext_iff]
  rw [plus,Matrix.smul_apply,Matrix.mul_apply,Finset.sum_eq_single n]
  · by_cases h : tot i = tot j <;> simp [h,col,n,eq_comm (a:=tot j),mul_assoc]
  · intro b _ hb; simp [col,e,Ne.symm hb]
  · simp
lemma colNorm (k : ℕ) : (col k)ᴴ * col k = (k+1:ℂ) • 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : i=j
  · subst j
    have e (x : H k) : (col k)ᴴ i x * col k x i =
        if tot x = i.val then (wt x:ℂ) else 0 := by
      by_cases hx : tot x = i.val
      · simp [col,hx,← Complex.ofReal_mul,Real.mul_self_sqrt (wp x)]
      · simp [col,hx]
    simp_rw [e]
    rw [Fintype.sum_prod_type,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    simp only [Fin.sum_univ_two,tot,Fin.val_zero,Fin.val_one,Nat.add_zero,Finset.sum_add_distrib]
    have a : (∑ x : Fin (k+1), if x.val = i.val then (wt (x,0):ℂ) else 0) =
        ((k:ℂ)+1-i.val) := by
      by_cases hi : i.val < k+1
      · let t : Fin (k+1) := ⟨i.val,hi⟩
        have eq (x : Fin (k+1)) : x.val=i.val ↔ x=t := by rw [Fin.ext_iff]
        simp [eq,t,wt]
      · have eq (x : Fin (k+1)) : x.val ≠ i.val := by omega
        have ei : i.val=k+1 := by omega
        rw [Finset.sum_eq_zero (fun x _ => if_neg (eq x)),ei]; push_cast; ring
    have b : (∑ x : Fin (k+1), if x.val+1=i.val then (wt (x,1):ℂ) else 0) = (i.val:ℂ) := by
      by_cases hi : i.val = 0
      · simp [hi]
      · let t : Fin (k+1) := ⟨i.val-1,by omega⟩
        have eq (x : Fin (k+1)) : x.val+1=i.val ↔ x=t := by rw [Fin.ext_iff]; dsimp [t]; omega
        simp [eq,t,wt,Nat.cast_sub (show 1 ≤ i.val by omega)]
    exact (congrArg₂ (· + ·) a b).trans (by ring)
  · rw [Matrix.smul_apply,Matrix.one_apply_ne h,smul_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : tot x = i.val
    · simp [col,show tot x ≠ j.val by omega]
    · simp [col,hx]
lemma herm (k : ℕ) : (spinPlus k)ᴴ = spinPlus k := by
  rw [pGram,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp
lemma idem (k : ℕ) : spinPlus k * spinPlus k = spinPlus k := by
  have h : (k+1:ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [pGram,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_assoc (col k),colNorm,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,inv_smul_smul₀ h]
lemma plusPos (k : ℕ) : (spinPlus k).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (spinPlus k)
  rwa [herm,idem] at h
lemma minusPos (k : ℕ) : (spinMinus k).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (spinMinus k)
  simpa [spinMinus,herm,Matrix.sub_mul,Matrix.mul_sub,idem] using h
lemma traceP (k : ℕ) : (spinPlus k).trace = k+2 := by
  have h : (k+1:ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [pGram,Matrix.trace_smul,Matrix.trace_mul_comm,colNorm,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin,inv_smul_smul₀ h]; push_cast; rfl
lemma traceM (k : ℕ) : (spinMinus k).trace = k := by
  rw [spinMinus,Matrix.trace_sub,traceP,Matrix.trace_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  push_cast; ring
end Spin

end
noncomputable section

open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real
namespace Spin
def ph (t x : ℝ) := Complex.exp (Complex.I * (t:ℂ) * (x:ℂ))
lemma ph0 (x : ℝ) : ph 0 x = 1 := by simp [ph]
lemma phadd (t u x : ℝ) : ph t x * ph u x = ph (t+u) x := by
  simp [ph,← Complex.exp_add]; congr 1; ring
lemma phstar (t x : ℝ) : conj (ph t x) = ph (-t) x := by
  simp [ph,← Complex.exp_conj]
lemma pp (t u x : ℝ) : ph t x * conj (ph u x) = ph (t-u) x := by
  rw [phstar,phadd,sub_eq_add_neg]
lemma osc (n m l : ℕ) (hl : 0 < l) :
    (∫ x in Set.Icc 0 (l * (2 * π)), ph ((n:ℝ)-m) x) =
      if n=m then ((l * (2 * π):ℝ):ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity)]
  split
  · subst m; simp [ph0]
  · rename_i h
    have e : (n:ℂ) ≠ m := by exact_mod_cast h
    have hz : Complex.I * (((n:ℝ)-m:ℝ):ℂ) ≠ 0 := by
      push_cast; exact mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr e)
    unfold ph
    rw [integral_exp_mul_complex hz]
    have he : Complex.I * (((n:ℝ)-m:ℝ):ℂ) * ((l * (2 * π):ℝ):ℂ) =
        ↑(n*l:ℕ) * (2 * (π:ℂ) * Complex.I) - ↑(m*l:ℕ) * (2 * (π:ℂ) * Complex.I) := by
      push_cast; ring
    rw [he,Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I]
    simp
lemma beta (n m : ℕ) :
    ((∫ x in (0:ℝ)..1, x^n * (1-x)^m : ℝ):ℂ) =
      (n.factorial:ℂ) * m.factorial / ((n+m+1).factorial:ℂ) := by
  have e := Complex.betaIntegral_eq_Gamma_mul_div (n+1) (m+1) (by simp; positivity) (by simp; positivity)
  rw [show (n+1:ℂ)+(m+1) = (↑(n+m+1:ℕ):ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial] at e
  rw [← e,Complex.betaIntegral,← intervalIntegral.integral_ofReal]
  simp [Complex.cpow_natCast]
lemma polar (k n : ℕ) (hn : n ≤ k) :
    (∫ b in Set.Icc 0 π, Real.sin b *
      (Real.sin (b/2)^n * Real.cos (b/2)^(k-n))^2) =
      2 / ((k+1:ℝ) * k.choose n) := by
  let f := fun b : ℝ => Real.sin (b/2)^2
  let g := fun x : ℝ => x^n * (1-x)^(k-n)
  have h (b : ℝ) : HasDerivAt f (Real.sin b / 2) b := by
    have e := (((hasDerivAt_id' b).div_const 2).sin.pow 2)
    convert! e using 1
    rw [show Real.sin b = 2 * Real.sin (b/2) * Real.cos (b/2) by
      rw [← Real.sin_two_mul,show (2:ℝ)*(b/2)=b by ring]]
    norm_num; ring
  have e := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π) (f:=f) (g:=g)
    (f':=fun b => Real.sin b/2) (fun b _ => h b) (by fun_prop) (by unfold g; fun_prop)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le]
  have aux (b : ℝ) : Real.sin b * (Real.sin (b/2)^n * Real.cos (b/2)^(k-n))^2 =
      2 * ((g ∘ f) b * (Real.sin b / 2)) := by
    simp only [Function.comp_apply,g,f,← Real.cos_sq',mul_pow,← pow_mul]
    rw [Nat.mul_comm n 2,Nat.mul_comm (k-n) 2]; ring
  simp_rw [aux]
  rw [intervalIntegral.integral_const_mul,e,show f 0 = 0 by simp [f],show f π = 1 by simp [f]]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,beta n (k-n)]
  rw [Nat.add_sub_of_le hn,Nat.factorial_succ]
  have eq : (k.choose n:ℂ) * n.factorial * (k-n).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  have hc : (k.choose n : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hn' : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast
  field_simp
  linear_combination eq
end Spin

end
noncomputable section

open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real
namespace Spin
lemma count (k n : ℕ) : (Finset.univ.filter fun b : Qubits k => hammingWeight b = n).card =
    k.choose n := by
  have e : k.choose n = (Finset.univ.powersetCard n : Finset (Finset (Fin k))).card := by
    simp
  rw [e]
  refine Finset.card_bij (fun b _ => Finset.univ.filter fun i => b i = true) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb; simpa [Finset.mem_powersetCard,hammingWeight] using hb
  · intro a _ b _ he
    funext i
    have hi := Finset.ext_iff.mp he i
    simp at hi
    exact hi
  · intro t ht
    refine ⟨fun i => decide (i ∈ t),?_,?_⟩
    · rw [Finset.mem_filter]; simpa [hammingWeight,Finset.mem_powersetCard] using ht
    · ext; simp
def amp (k n : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) :=
  (Real.sqrt (k.choose n) : ℂ) * (V 1 0 ^ n * V 0 0 ^ (k-n))
lemma orbit (k : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) (n : Fin (k+1)) :
    act (spinMatrix k V) (directionKet k) n = amp k n.val V := by
  let z : Qubits k := fun _ => false
  have hz (b : Qubits k) : hammingWeight b = 0 ↔ b = z := by
    simp [hammingWeight,z,Finset.filter_eq_empty_iff,funext_iff]
  have hw (b : Qubits k) : (∏ i, V (if b i then 1 else 0) 0) =
      V 1 0 ^ hammingWeight b * V 0 0 ^ (k-hammingWeight b) := by
    have e := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => b i = true)
    rw [Finset.card_univ,Fintype.card_fin] at e
    simp_rw [apply_ite (fun i => V i 0)]
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
    unfold hammingWeight
    rw [← Nat.eq_sub_of_add_eq' e]
  change ((spinMatrix k V) *ᵥ (directionKet k)) n = _
  have hk (i : Fin (k+1)) : directionKet k i = if i.val=0 then 1 else 0 := by
    simp only [directionKet,ket,EuclideanSpace.single_apply,Fin.ext_iff]
  have eb (i : Fin (k+1)) : i.val = 0 ↔ i = ⟨0,Nat.zero_lt_succ k⟩ := by rw [Fin.ext_iff]
  simp only [Matrix.mulVec,dotProduct,hk,eb,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [spinMatrix,Matrix.mul_apply,Finset.sum_eq_single z]
  · have ez : spinBasis k z ⟨0,Nat.zero_lt_succ k⟩ = 1 := by simp [spinBasis,hz]
    rw [ez,mul_one,Matrix.mul_apply]
    let w : ℂ := (Real.sqrt (k.choose n.val) : ℂ)
    have he (b : Qubits k) :
        (spinBasis k)ᴴ n b * (∏ i, V (if b i then 1 else 0) (if z i then 1 else 0)) =
        if hammingWeight b = n.val then w⁻¹ * (V 1 0 ^ n.val * V 0 0 ^ (k-n.val)) else 0 := by
      by_cases h : hammingWeight b = n.val <;> simp [spinBasis,h,z,w,hw]
    simp only [Matrix.of_apply,he,← Finset.sum_filter,Finset.sum_const,count,nsmul_eq_mul]
    have ew : (k.choose n.val:ℂ) = w*w := by
      unfold w; rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]; simp
    have hn : w ≠ 0 := by
      have : (k.choose n.val:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : n.val ≤ k)).ne'
      rw [ew] at this; exact left_ne_zero_of_mul this
    change _ = w * _
    rw [ew]; field_simp
  · intro b _ hb; simp [spinBasis,hz,hb]
  · simp
end Spin

end
noncomputable section

open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real
namespace Spin
abbrev plane (f : ℝ → ℝ → ℂ) :=
  (16 * π ^ 2)⁻¹ • ∫ a in Set.Icc 0 (2 * π),
    ∫ b in Set.Icc 0 π, ((4*π:ℝ):ℂ) * (Real.sin b:ℂ) * f a b
def coord (k n : ℕ) (a b : ℝ) :=
    ph (n - (k:ℝ)/2) a * ((Real.sqrt (k.choose n) * (Real.sin (b/2)^n * Real.cos (b/2)^(k-n)):ℝ):ℂ)
lemma coordC (k n : ℕ) : Continuous (fun x : ℝ × ℝ => coord k n x.1 x.2) := by
  unfold coord ph; fun_prop
lemma pc (f : ℝ → ℝ → ℂ) (hf : Continuous f.uncurry) :
    Continuous (fun a => ∫ b in Set.Icc 0 π, ((4*π:ℝ):ℂ) * (Real.sin b:ℂ) * f a b) := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd))).mul hf
lemma padd (f g : ℝ → ℝ → ℂ) (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) :
    plane (fun a b => f a b + g a b) = plane f + plane g := by
  have h (f : ℝ → ℝ → ℂ) (hf : Continuous f.uncurry) (a : ℝ) :
      IntegrableOn (fun b => ((4*π:ℝ):ℂ) * (Real.sin b:ℂ) * f a b) (Set.Icc 0 π) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).mul
      (hf.comp (continuous_const.prodMk continuous_id))).integrableOn_Icc
  unfold plane
  simp_rw [mul_add,integral_add (h f hf _) (h g hg _)]
  rw [integral_add (pc f hf).integrableOn_Icc (pc g hg).integrableOn_Icc,smul_add]
lemma pscale (c : ℂ) (f : ℝ → ℝ → ℂ) :
    plane (fun a b => c * f a b) = c * plane f := by
  unfold plane
  simp_rw [mul_left_comm _ c (f _ _),integral_const_mul]
  rw [mul_smul_comm]
lemma moment (k n m : ℕ) (hn : n ≤ k) :
    plane (fun a b => coord k n a b * conj (coord k m a b)) =
      if n=m then (k+1:ℂ)⁻¹ else 0 := by
  let f (l : ℕ) (b : ℝ) := Real.sqrt (k.choose l) * (Real.sin (b/2)^l * Real.cos (b/2)^(k-l))
  have e (a b : ℝ) : ((4*π:ℝ):ℂ) * (Real.sin b:ℂ) * (coord k n a b * conj (coord k m a b)) =
      ph ((n:ℝ)-m) a * (((4*π:ℝ):ℂ) * ((Real.sin b * (f n b * f m b):ℝ):ℂ)) := by
    unfold coord f
    rw [map_mul,Complex.conj_ofReal,show (n:ℝ)-m=(n-k/2:ℝ)-(m-k/2:ℝ) by ring,← pp (n-k/2:ℝ) (m-k/2:ℝ)]
    push_cast; ring
  unfold plane
  simp_rw [e,integral_const_mul,integral_mul_const]
  rw [show 2*π=1*(2*π:ℝ) by ring]
  have ho := osc n m 1 (by decide)
  simp only [Nat.cast_one,one_mul] at ho
  rw [one_mul,ho]
  split
  · subst m
    have ef (b : ℝ) : f n b * f n b = (k.choose n:ℝ) * (Real.sin (b/2)^n * Real.cos (b/2)^(k-n))^2 := by
      unfold f; rw [← sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    simp_rw [ef]
    have ep := polar k n hn
    simp_rw [mul_left_comm (Real.sin _) (k.choose n : ℝ),integral_complex_ofReal,integral_const_mul,ep]
    have hc : (k.choose n:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Complex.real_smul]; push_cast; field_simp; ring
  · simp
end Spin

end
noncomputable section

open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real
namespace Spin
variable {k : ℕ}
def u (a b : ℝ) (i j : Fin 2) := ph ((i.val:ℝ)-1/2) a * yRotation b i j
lemma rowU (a b c : ℝ) (i j : Fin 2) : eulerFundamental a b c i j =
    u a b i j * ph ((j.val:ℝ)-1/2) c := by
  have e (x : ℝ) (l : Fin 2) :
      (if l = 0 then Complex.exp (-Complex.I * x / 2) else Complex.exp (Complex.I * x / 2)) =
        ph ((l.val:ℝ)-1/2) x := by
    fin_cases l <;> simp [ph] <;> congr 1 <;> ring
  rw [eulerFundamental,zRotation,zRotation,Matrix.mul_diagonal,Matrix.diagonal_mul,e,e]; rfl
lemma rows (a b : ℝ) (i j : Fin 2) :
    u a b i 0 * conj (u a b j 0) + u a b i 1 * conj (u a b j 1) =
      if i=j then 1 else 0 := by
  have h : (Real.sin (b/2):ℂ)^2 + (Real.cos (b/2):ℂ)^2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (b/2)
  have e (t : ℝ) : ph t a * conj (ph t a) = 1 := by rw [pp,sub_self,ph0]
  unfold u
  rw [map_mul,map_mul,mul_mul_mul_comm,mul_mul_mul_comm (ph _ _) (yRotation b i 1),← mul_add]
  by_cases h' : i=j
  · subst j; rw [e,one_mul]; fin_cases i <;> simp [yRotation,-Complex.ofReal_cos,-Complex.ofReal_sin,-Complex.ofReal_div] <;> linear_combination h
  · fin_cases i <;> fin_cases j <;> simp_all [yRotation,-Complex.ofReal_cos,-Complex.ofReal_sin,-Complex.ofReal_div] <;> first | ring1 | (right; ring)
lemma phpow (n : ℕ) (t x : ℝ) : ph t x ^ n = ph (n*t) x := by
  induction n with
  | zero => simp [ph0]
  | succ n ih => rw [pow_succ,ih,phadd]; push_cast; ring_nf
lemma ampE (a b c : ℝ) (n : Fin (k+1)) :
    amp k n.val (eulerFundamental a b c) = coord k n.val a b * ph (-(k:ℝ)/2) c := by
  have hn : n.val ≤ k := by omega
  have e : (u a b 1 0)^n.val * (u a b 0 0)^(k-n.val) =
      ph ((n.val:ℝ)-k/2) a * ((Real.sin (b/2)^n.val * Real.cos (b/2)^(k-n.val):ℝ):ℂ) := by
    simp only [u,yRotation,Fin.val_one,Fin.val_zero,one_ne_zero,if_false,if_true,mul_pow]
    rw [mul_mul_mul_comm,phpow,phpow,phadd,Nat.cast_sub hn]
    push_cast
    ring_nf
  rw [amp,rowU,rowU,mul_pow,mul_pow,mul_mul_mul_comm (u a b 1 0 ^ _),e,phpow,phpow,phadd]
  simp only [Fin.val_zero,Nat.cast_zero,Nat.cast_sub hn,coord,Complex.ofReal_mul]
  ring_nf
def base (x : H k) (i : Fin 2) (a b : ℝ) := coord k x.1.val a b * u a b x.2 i
lemma rowK (x : H k) (i : Fin 2) (a b c : ℝ) :
    directionKraus k a b c x i = base x i a b * ph ((i.val:ℝ)-(k+1)/2) c := by
  rw [directionKraus,orbit,ampE,rowU,mul_mul_mul_comm,phadd,base]; ring_nf
def idx (x : H k) : Fin (k+2) := ⟨tot x,by unfold tot; omega⟩
lemma scale (x : H k) : (k.choose x.1.val:ℝ) = wt x / (k+1:ℝ) * ((k+1).choose (tot x) : ℝ) := by
  obtain ⟨n,i⟩ := x
  have hn : n.val ≤ k+1 := by omega
  fin_cases i
  · simp [wt,tot]
    have h := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq k n.val)
    push_cast [Nat.cast_sub hn] at h
    field_simp
    linear_combination h
  · simp [wt,tot]
    have h := congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq k n.val)
    push_cast at h
    field_simp
    linear_combination h
lemma base0 (x : H k) (a b : ℝ) : base x 0 a b =
    ((Real.sqrt (wt x) / Real.sqrt (k+1):ℝ):ℂ) * coord (k+1) (tot x) a b := by
  have sqr : Real.sqrt (k.choose x.1.val:ℝ) =
      Real.sqrt (wt x) / Real.sqrt (k+1) * Real.sqrt ((k+1).choose (tot x)) := by
    rw [scale,Real.sqrt_mul (div_nonneg (wp x) (by positivity)),Real.sqrt_div (wp x)]
  unfold base coord u
  rw [sqr,mul_mul_mul_comm (ph _ a) _ (ph _ a),phadd]
  obtain ⟨n,i⟩ := x
  fin_cases i
  · simp only [tot,Fin.val_zero,zero_add,add_zero,yRotation,if_true]
    rw [show k+1-n.val = k-n.val+1 by omega,pow_succ]
    push_cast; ring_nf
  · simp only [tot,Fin.val_one,yRotation,one_ne_zero,if_false,if_true,Nat.add_sub_add_right,pow_succ]
    push_cast; ring_nf
end Spin

end
noncomputable section

set_option maxHeartbeats 1800000
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real Matrix.Norms.L2Operator
namespace Spin
variable {k : ℕ}
abbrev Triple {E : Type} (f : ℝ → ℝ → ℝ → E) := fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2
lemma avgL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → ℝ → ℝ → E) (hf : Continuous (Triple f)) (R : E →L[ℝ] ℂ) :
    R (su2Average f) = su2Average (fun a b c => R (f a b c)) := by
  let g := fun a b c => Real.sin b • f a b c
  let h := fun a b => ∫ c in Set.Icc 0 (4*π), g a b c
  let v := fun a => ∫ b in Set.Icc 0 π, h a b
  have hg : Continuous (Triple g) := (Real.continuous_sin.comp
    (continuous_snd.comp continuous_fst)).smul hf
  have hh : Continuous h.uncurry := by
    exact continuous_parametric_integral_of_continuous
      (f:=fun x : ℝ × ℝ => g x.1 x.2) hg isCompact_Icc
  have hv : Continuous v := continuous_parametric_integral_of_continuous hh isCompact_Icc
  have i (a b : ℝ) : IntegrableOn (g a b) (Set.Icc 0 (4*π)) :=
    (hg.comp ((continuous_const (y:=(a,b))).prodMk continuous_id)).integrableOn_Icc
  have j (a : ℝ) : IntegrableOn (h a) (Set.Icc 0 π) :=
    (hh.comp ((continuous_const (y:=a)).prodMk continuous_id)).integrableOn_Icc
  unfold su2Average
  rw [map_smul,← R.integral_comp_comm hv.integrableOn_Icc]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  unfold v
  rw [← R.integral_comp_comm (j a)]
  apply integral_congr_ae
  filter_upwards with b
  unfold h
  rw [← R.integral_comp_comm (i a b)]
  simp only [g,map_smul]
lemma mapAvg {A : Type} [Fintype A] [DecidableEq A]
    (f : ℝ → ℝ → ℝ → Matrix A A ℂ) (hf : Continuous (Triple f))
    (L : Matrix A A ℂ →ₗ[ℂ] ℂ) :
    L (su2Average f) = su2Average (fun a b c => L (f a b c)) :=
  avgL f hf (L.toContinuousLinearMap.restrictScalars ℝ)
lemma cInt (k i j : ℕ) (a z : ℂ) (b : ℝ) :
    (∫ c in Set.Icc 0 (4*π), Real.sin b •
      ((a * ph ((i:ℝ)-(k+1)/2) c) * conj (z * ph ((j:ℝ)-(k+1)/2) c))) =
    if i=j then ((4*π:ℝ):ℂ) * Real.sin b * (a * conj z) else 0 := by
  have e (c : ℝ) : Real.sin b • ((a * ph ((i:ℝ)-(k+1)/2) c) * conj (z * ph ((j:ℝ)-(k+1)/2) c)) =
      ((Real.sin b : ℂ) * (a * conj z)) * ph ((i:ℝ)-j) c := by
    rw [Complex.real_smul,map_mul,mul_mul_mul_comm a,pp,sub_sub_sub_cancel_right]; ring
  simp_rw [e,integral_const_mul]
  have h := osc i j 2 (by decide)
  rw [show (↑(2:ℕ):ℝ)*(2*π) = 4*π by push_cast; ring] at h
  rw [h]; split <;> ring
end Spin

end
noncomputable section

set_option maxHeartbeats 1800000
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real Matrix.Norms.L2Operator
namespace Spin
variable {k : ℕ}
lemma contK (k : ℕ) : Continuous (Triple (directionKraus k)) := by
  apply continuous_matrix
  intro i j
  simp only [Triple,rowK,base,u,ph,coord,yRotation]
  split_ifs <;> fun_prop
lemma innerC (x y : H k) (X : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) :
    (∫ c in Set.Icc 0 (4*π), Real.sin b •
      (directionKraus k a b c * X * (directionKraus k a b c)ᴴ) x y) =
    ((4*π:ℝ):ℂ) * (Real.sin b:ℂ) *
      ((X 0 0 - X 1 1) * (base x 0 a b * conj (base y 0 a b)) +
        ((if x.2=y.2 then 1 else 0 : ℂ) * X 1 1) *
          (coord k x.1.val a b * conj (coord k y.1.val a b))) := by
  let F := fun (i j : Fin 2) (c : ℝ) => Real.sin b •
    (directionKraus k a b c x i * X i j * conj (directionKraus k a b c y j))
  have hf (i j) : IntegrableOn (F i j) (Set.Icc 0 (4*π)) := by
    apply Continuous.integrableOn_Icc
    simp only [F,rowK,ph]
    fun_prop
  have eq (i j : Fin 2) : (∫ c in Set.Icc 0 (4*π), F i j c) =
      if i=j then ((4*π:ℝ):ℂ) * (Real.sin b:ℂ) * (base x i a b * X i j * conj (base y j a b)) else 0 := by
    unfold F
    simp_rw [rowK,mul_right_comm (base x i a b) _ (X i j),cInt,Fin.ext_iff]
  have e (c) : Real.sin b • (directionKraus k a b c * X * (directionKraus k a b c)ᴴ) x y =
      ∑ j, ∑ i, F i j c := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul,F,Finset.smul_sum,starRingEnd_apply]
  simp_rw [e]
  rw [integral_finsetSum Finset.univ (fun j _ => integrable_finsetSum _ fun i _ => hf i j)]
  simp_rw [fun j => integral_finsetSum Finset.univ (fun i _ => hf i j),eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,Fin.sum_univ_two]
  rw [← rows a b x.2 y.2]
  simp only [base,map_mul]; ring
lemma avgZero (x y : H k) :
    plane (fun a b => base x 0 a b * conj (base y 0 a b)) =
      (k+2:ℂ)⁻¹ * spinPlus k x y := by
  have rearr (u v : ℝ) (p q : ℂ) : (u:ℂ) * p * conj ((v:ℂ) * q) = ((u:ℂ) * v) * (p * conj q) := by rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm]
  simp_rw [base0,rearr]
  rw [pscale,moment _ _ _ (by unfold tot; omega),plus]
  split
  · have he : (Real.sqrt (k+1:ℝ):ℂ) ^ 2 = (k+1:ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]; simp
    push_cast
    rw [div_mul_div_comm,← sq,he]
    ring
  · simp
lemma enc (k : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    directionEncoding k X =
      ((X 0 0 - X 1 1) / (k+2:ℂ)) • spinPlus k + (X 1 1 / (k+1:ℂ)) • 1 := by
  have hk := contK k
  have hc : Continuous (Triple (fun a b c => directionKraus k a b c * X * (directionKraus k a b c)ᴴ)) :=
    (hk.matrix_mul continuous_const).matrix_mul hk.matrix_conjTranspose
  ext x y
  have h := mapAvg _ hc (Matrix.entryLinearMap ℂ ℂ x y)
  rw [directionEncoding]
  refine h.trans ?_
  simp only [su2Average,Matrix.entryLinearMap_apply,innerC,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hb (x : H k) : Continuous (fun p : ℝ × ℝ => base x 0 p.1 p.2) := by
    unfold base u yRotation coord ph; split_ifs <;> fun_prop
  have f := padd (fun a b => (X 0 0 - X 1 1) * (base x 0 a b * conj (base y 0 a b)))
    (fun a b => ((if x.2=y.2 then 1 else 0 : ℂ) * X 1 1) *
      (coord k x.1.val a b * conj (coord k y.1.val a b)))
    (continuous_const.mul ((hb x).mul (hb y).star))
    (continuous_const.mul ((coordC _ _).mul (coordC _ _).star))
  refine f.trans ?_
  rw [pscale,pscale,avgZero,moment _ _ _ (by omega)]
  by_cases e : x.1=y.1 <;> by_cases e' : x.2=y.2 <;>
    simp [Matrix.one_apply,Prod.ext_iff,← Fin.ext_iff,e,e'] <;> ring
end Spin

end
noncomputable section

open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real Matrix.Norms.L2Operator
namespace Spin
lemma cyc {A B : Type} [Fintype A] [Fintype B] (X : Matrix A A ℂ) (V : Matrix A B ℂ)
    (Y : Matrix B B ℂ) :
    (X * (V * Y * Vᴴ)).trace = (Vᴴ * X * V * Y).trace := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]
def pairing {A : Type} [Fintype A] (X : Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] ℂ :=
  { toFun := fun Y => (X * Y).trace
    map_add' := by intros; simp [Matrix.mul_add]
    map_smul' := by intros; simp }
lemma dual (k : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (H k) (H k) ℂ) :
    (X * directionRecovery k Y).trace =
      (k+1:ℂ) * (Y * directionEncoding k X).trace := by
  have h := contK k
  have hf : Continuous (Triple (fun a b c => directionKraus k a b c * X * (directionKraus k a b c)ᴴ)) :=
    (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose
  have hg : Continuous (Triple (fun a b c => (directionKraus k a b c)ᴴ * Y * directionKraus k a b c)) :=
    (h.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul h
  rw [directionRecovery,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  congr 1
  refine (mapAvg _ hg (pairing X)).trans (Eq.trans ?_ (mapAvg _ hf (pairing Y)).symm)
  congr 1
  funext a b c
  change (X * ((directionKraus k a b c)ᴴ * Y * directionKraus k a b c)).trace =
    (Y * (directionKraus k a b c * X * (directionKraus k a b c)ᴴ)).trace
  rw [cyc,Matrix.trace_mul_comm]
lemma nz (k : ℕ) : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
lemma nz' (k : ℕ) : (k+2:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+1)
lemma recov (k : ℕ) (Y : Matrix (H k) (H k) ℂ) :
    directionRecovery k Y = ((spinPlus k * Y).trace) • directionPlusState k +
        ((spinMinus k * Y).trace) • Matrix.single 1 1 1 := by
  ext i j
  have h := dual k (Matrix.single j i 1) Y
  rw [Matrix.trace_single_mul,one_smul,enc,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_mul_comm Y] at h
  rw [h,spinMinus,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub]
  have h1 := nz k
  have h2 := nz' k
  fin_cases i <;> fin_cases j <;>
    simp [directionPlusState] <;> field_simp <;> ring
lemma empty : spinMinus 0 = 0 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
    simp [spinMinus,plus,tot,wt]
end Spin

end
noncomputable section

open MeasureTheory QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder
namespace Spin
open scoped Kronecker
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
def gram (K : Matrix B A ℂ) : Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun i j => K i.1 i.2 * conj (K j.1 j.2)
def evalAt (X : Matrix A A ℂ) :
    Matrix (B × A) (B × A) ℂ →ₗ[ℂ] Matrix B B ℂ :=
  { toFun := fun M => Matrix.of fun i j => ∑ k, ∑ l, M (i,l) (j,k) * X l k
    map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_assoc,Finset.mul_sum] }
lemma applyGram (X : Matrix A A ℂ) (K : Matrix B A ℂ) :
    evalAt X (gram K) = K * X * Kᴴ := by
  ext i j
  simp [evalAt,gram,Matrix.mul_apply,Finset.sum_mul,mul_comm,mul_left_comm,mul_assoc]
lemma decompose (M : Matrix (B × A) (B × A) ℂ) (h : 0 ≤ M) :
    ∃ (n : ℕ) (E : Fin n → Matrix B A ℂ), M = ∑ i, gram (E i) := by
  obtain ⟨L,hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  let e := (Fintype.equivFin (B × A)).symm
  refine ⟨_,fun i => Matrix.of fun b a => conj (L (e i) (b,a)),?_⟩
  change M = Lᴴ * L at hL
  rw [hL]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.mul_apply,Matrix.sum_apply,gram]
  exact (Equiv.sum_comp e (fun z => conj (L z (i,x)) * L z (j,y))).symm
lemma evalPair (M : Matrix A A ℂ) (R : Matrix B B ℂ) (X : Matrix A A ℂ) :
    evalAt X (R ⊗ₖ Mᵀ) = (M * X).trace • R := by
  ext i j
  simp [evalAt,Matrix.kroneckerMap_apply,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
lemma prepare (F : Superop A B) (M N : Matrix A A ℂ) (R S : Matrix B B ℂ)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hR : R.PosSemidef) (hS : S.PosSemidef)
    (f : ∀ X, F X = (M*X).trace • R + (N*X).trace • S)
    (ht : ∀ X, (F X).trace = X.trace) : IsChannel F := by
  have hp := (hR.kronecker hM.transpose).add (hS.kronecker hN.transpose)
  obtain ⟨n,E,hE⟩ := decompose _ hp.nonneg
  have he (X : Matrix A A ℂ) : F X = krausApply E X := by
    rw [f,← evalPair,← evalPair,← map_add,hE,map_sum,krausApply]
    simp_rw [applyGram]
  refine ⟨n,E,?_,he⟩
  have h (X : Matrix A A ℂ) : ((∑ i, (E i)ᴴ * E i) * X).trace = X.trace := by
    have hx := ht X
    rw [he,krausApply,Matrix.trace_sum] at hx
    rw [Matrix.sum_mul,Matrix.trace_sum,← hx]
    exact Finset.sum_congr rfl fun i _ => (Matrix.trace_mul_cycle _ _ _).symm
  unfold IsKrausFamily
  ext i j
  have h' := h (Matrix.single j i 1)
  rw [Matrix.trace_mul_comm] at h'
  simpa [Matrix.trace,Matrix.diag,Matrix.single_apply,Matrix.mul_apply,Matrix.one_apply,ite_and,eq_comm] using h'
lemma laws (F : Superop A B) (h : IsChannel F) :
    ∃ L : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ, (∀ X, F X = L X) ∧
    (∀ X, (L X).trace = X.trace) ∧ (∀ X, X.PosSemidef → (L X).PosSemidef) := by
  obtain ⟨n,E,hE,f⟩ := h
  let L : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
    { toFun := krausApply E
      map_add' := by intros; simp [krausApply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [krausApply,Finset.smul_sum] }
  refine ⟨L,f,fun X => ?_,fun X hx => ?_⟩
  · change (∑ i, E i * X * (E i)ᴴ).trace = _
    calc
      _ = ((∑ i, (E i)ᴴ * E i) * X).trace := by
        rw [Matrix.trace_sum,Matrix.sum_mul,Matrix.trace_sum]
        exact Finset.sum_congr rfl fun i _ => Matrix.trace_mul_cycle _ _ _
      _ = X.trace := by rw [show ∑ i, (E i)ᴴ * E i = 1 from hE,Matrix.one_mul]
  · change (∑ i, E i * X * (E i)ᴴ).PosSemidef
    exact Matrix.posSemidef_sum _ (fun i _ => hx.mul_mul_conjTranspose_same _)
end Spin

end
noncomputable section

open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real Matrix.Norms.L2Operator
namespace Spin
open QAlgorithms.Papers.Independent.Information100.P34 (dephasing)
abbrev Q := Matrix (Fin 2) (Fin 2) ℂ
def proj (i : Fin 2) : Q := Matrix.single i i 1
lemma density (i : Fin 2) : IsDensityMatrix (proj i) := by
  constructor
  · have e : proj i * (proj i)ᴴ = proj i := by simp [proj]
    exact e ▸ Matrix.posSemidef_self_mul_conjTranspose (proj i)
  · simp [proj]
lemma decoder (k : ℕ) (R : Q) (h : IsDensityMatrix R) :
    IsChannel (ι:=H k) (κ:=Fin 2) (fun X => (spinPlus k * X).trace • R +
      (spinMinus k * X).trace • proj 1) := by
  refine prepare _ _ _ _ _ (plusPos k) (minusPos k) h.1 (density 1).1 (fun _ => rfl) fun X => ?_
  simp only [Matrix.trace_add,Matrix.trace_smul,h.2,(density 1).2,smul_eq_mul,mul_one,
    spinMinus,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub]
  abel
lemma optimalChan (k : ℕ) : IsChannel (directionOptimal k) := decoder k _ (density 0)
lemma mass (k : ℕ) (X : Q) :
    (spinPlus k * directionEncoding k X).trace =
      X 0 0 + X 1 1 / (k+1:ℂ) ∧
    (spinMinus k * directionEncoding k X).trace = (k:ℂ) * X 1 1 / (k+1:ℂ) := by
  have h1 := nz k
  have h2 := nz' k
  constructor
  · rw [enc,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,idem,
      Matrix.mul_one,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,traceP,smul_eq_mul,smul_eq_mul]
    field_simp; ring
  · have e : spinMinus k * spinPlus k = 0 := by
      rw [spinMinus,Matrix.sub_mul,Matrix.one_mul,idem,sub_self]
    rw [enc,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,e,smul_zero,zero_add,
      Matrix.mul_one,Matrix.trace_smul,traceM,smul_eq_mul]
    ring
lemma scoreEq (a b : ℂ) (r : ℝ) (h : (a+b)/2 = (r:ℂ)) : (a.re+b.re)/2 = r := by
  have h' := congrArg Complex.re h
  simpa [Complex.div_re,Complex.normSq_apply] using h'
lemma optScore (k : ℕ) :
    zBitFidelity (directionOptimal k ∘ directionEncoding k) =
      (2 * (k : ℝ) + 1) / (2 * (k + 1)) := by
  simp only [zBitFidelity,Function.comp_apply,directionOptimal,fun X => (mass k X).1,fun X => (mass k X).2]
  apply scoreEq
  have h1 := nz k
  have h2 := nz' k
  simp
  field_simp; ring
lemma roundTrip (k : ℕ) (X : Q) :
    directionRecovery k (directionEncoding k X) =
      (X 0 0 + X 1 1 / (k+1:ℂ)) • directionPlusState k +
      ((k:ℂ)*X 1 1 / (k+1:ℂ)) • proj 1 := by
  rw [recov,(mass k X).1,(mass k X).2]; rfl
lemma adjScore (k : ℕ) :
    zBitFidelity (directionRecovery k ∘ directionEncoding k) =
      (k + 1 : ℝ) / (k + 2) := by
  simp only [zBitFidelity,Function.comp_apply,roundTrip,directionPlusState,proj]
  apply scoreEq
  have h1 := nz k
  have h2 := nz' k
  simp
  field_simp; ring
lemma upper (k : ℕ) (D : Superop (H k) (Fin 2)) (hd : IsChannel D) :
    zBitFidelity (D ∘ directionEncoding k) ≤ (2 * (k : ℝ) + 1) / (2 * (k + 1)) := by
  obtain ⟨L,f,t,p⟩ := laws D hd
  have a := congrArg Complex.re (t (spinPlus k))
  have b := congrArg Complex.re (t (spinMinus k))
  rw [traceP] at a
  rw [traceM] at b
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at a b
  have u := (Complex.nonneg_iff.mp ((p _ (plusPos k)).diag_nonneg (i:=1))).1
  have v := (Complex.nonneg_iff.mp ((p _ (minusPos k)).diag_nonneg (i:=0))).1
  have l : L 1 = L (spinPlus k) + L (spinMinus k) := by
    rw [← map_add,spinMinus,add_sub_cancel]
  simp only [zBitFidelity,Function.comp_apply,f,enc,map_add,map_smul,l]
  have c1 : (k:ℂ)+1 = ((k+1:ℝ):ℂ) := by push_cast; rfl
  have c2 : (k:ℂ)+2 = ((k+2:ℝ):ℂ) := by push_cast; rfl
  simp only [Matrix.single_apply,ite_and,if_true,if_false,Fin.zero_ne_one,one_ne_zero,
    Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,zero_sub,sub_zero,zero_div,zero_mul,add_zero,c1,c2]
  simp only [← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_div,Complex.add_re,
    Complex.re_ofReal_mul]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * (k+1:ℝ)) a, congrArg (fun x : ℝ => x * (k+2:ℝ)) b]
end Spin

end
noncomputable section

open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real Matrix.Norms.L2Operator
namespace Spin
abbrev bell := pureDensity (finiteMaxEntangled (Fin 2))
lemma bellEntry (i j : Fin 2 × Fin 2) : bell i j =
    if i.1=i.2 ∧ j.1=j.2 then (2:ℂ)⁻¹ else 0 := by
  simp [bell,pureDensity,finiteMaxEntangled]
  split_ifs <;> simp_all
  rw [← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num
lemma blocks (i j : Fin 2) :
    (Matrix.of fun x y => bell (i,x) (j,y)) = (2:ℂ)⁻¹ • Matrix.single i j 1 := by
  ext x y; simp [bellEntry,Matrix.single_apply]
lemma bellTest (F : Superop (Fin 2) (Fin 2)) :
    QuditFidelity.entanglementFidelity 2 (by decide) F =
    ((∑ i, ∑ j, (2:ℂ)⁻¹ * F ((2:ℂ)⁻¹ • Matrix.single j i 1) j i) : ℂ).re := by
  change (bell * idTensorSuperop F bell).trace.re = _
  simp only [idTensorSuperop,blocks]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,bellEntry,ite_and,ite_mul]
lemma fidelity (k : ℕ) (D : Superop (H k) (Fin 2)) (hd : IsChannel D) :
    QuditFidelity.entanglementFidelity 2 (by decide) (D ∘ directionEncoding k) =
      zBitFidelity (D ∘ directionEncoding k) / 2 := by
  obtain ⟨L,f,_,_⟩ := laws D hd
  have e (i j : Fin 2) : directionEncoding k ((2:ℂ)⁻¹ • Matrix.single j i 1) =
      if i=j then (2:ℂ)⁻¹ • directionEncoding k (proj i) else 0 := by
    fin_cases i <;> fin_cases j <;> simp [enc,proj] <;> module
  rw [bellTest]
  simp only [Function.comp_apply,e,Fin.sum_univ_two,zBitFidelity,f,proj]
  simp
  ring
end Spin

end
noncomputable section

open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Real Matrix.Norms.L2Operator
namespace Spin
open QAlgorithms.Papers.Independent.Information100.P34 (dephasing)
open QAlgorithms.Papers.Independent.Information100.P63 (mixed)
lemma state (k : ℕ) : IsState (directionKet k) := by simp [directionKet,IsState,ket]
lemma pos1 (k : ℕ) : (0:ℂ) ≤ (k+1:ℂ)⁻¹ := by
  have h : (k+1:ℂ)⁻¹ = Complex.ofReal ((k+1:ℝ)⁻¹) := by push_cast; rfl
  rw [h,Complex.nonneg_iff,Complex.ofReal_re,Complex.ofReal_im]; exact ⟨by positivity,rfl⟩
lemma pos2 (k : ℕ) : (0:ℂ) ≤ (k+2:ℂ)⁻¹ := by
  have h : (k+2:ℂ)⁻¹ = Complex.ofReal ((k+2:ℝ)⁻¹) := by push_cast; rfl
  rw [h,Complex.nonneg_iff,Complex.ofReal_re,Complex.ofReal_im]; exact ⟨by positivity,rfl⟩
lemma channelE (k : ℕ) : IsChannel (directionEncoding k) := by
  have h1 := nz k
  have h2 := nz' k
  have p : (directionEncoding k (proj 0)).PosSemidef := by
    simp [enc,proj]; exact (plusPos k).smul (pos2 k)
  have q : (directionEncoding k (proj 1)).PosSemidef := by
    have e : directionEncoding k (proj 1) =
        ((k+1:ℂ)⁻¹ * (k+2:ℂ)⁻¹) • spinPlus k + (k+1:ℂ)⁻¹ • spinMinus k := by
      have h : (k+1:ℂ)⁻¹ * (k+2:ℂ)⁻¹ = (k+1:ℂ)⁻¹ - (k+2:ℂ)⁻¹ := by field_simp; ring
      rw [enc,spinMinus,h]
      simp [proj]; module
    rw [e]
    exact ((plusPos k).smul (mul_nonneg (pos1 k) (pos2 k))).add ((minusPos k).smul (pos1 k))
  refine prepare _ _ _ _ _ (density 0).1 (density 1).1 p q (fun X => ?_) fun X => ?_
  · simp [proj,Matrix.trace_single_mul,enc]; module
  · have e := congrArg Matrix.trace (show spinPlus k * directionEncoding k X +
        spinMinus k * directionEncoding k X = directionEncoding k X by
          rw [← Matrix.add_mul,spinMinus,add_sub_cancel,Matrix.one_mul])
    rw [← e,Matrix.trace_add,(mass k X).1,(mass k X).2]
    simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
    field_simp; ring
lemma channelR (k : ℕ) : IsChannel (directionRecovery k) := by
  have h : IsDensityMatrix (directionPlusState k) := by
    constructor
    · have e : directionPlusState k = ((k+1:ℂ)/(k+2)) • proj 0 + (k+2:ℂ)⁻¹ • proj 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [proj,directionPlusState]
      rw [e,div_eq_mul_inv]
      have z : (0:ℂ) ≤ k+1 := by rw [Complex.nonneg_iff]; simp; positivity
      exact ((density 0).1.smul (mul_nonneg z (pos2 k))).add ((density 1).1.smul (pos2 k))
    · have h2 := nz' k
      simp [directionPlusState,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
      field_simp; ring
  rw [show directionRecovery k = _ from funext (recov k)]
  exact decoder k _ h
lemma effective (k : ℕ) (rho : Q) (h : IsDensityMatrix rho) :
    directionRecovery k (directionEncoding k rho) =
        ((k : ℝ) / (k + 2) : ℂ) • dephasing rho +
        ((2 : ℝ) / (k + 2) : ℂ) • mixed (O := Fin 2) := by
  have ht : rho 0 0 + rho 1 1 = 1 := by simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_two] using h.2
  have h1 := nz k
  have h2 := nz' k
  rw [roundTrip]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dephasing,mixed,directionPlusState,proj] <;>
    field_simp <;> rw [show rho 0 0 = 1 - rho 1 1 by linear_combination ht] <;> ring
end Spin

end
noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator

open QAlgorithms QAlgorithms.Papers.Independent.Next46.P29

open QAlgorithms.Papers.Independent.Information100.P56 (IsIrreducible)

open QAlgorithms.Papers.Independent.Information100.P63 (mixed)

open QAlgorithms.Papers.Independent.Information100.P34 (dephasing)

open QAlgorithms.Papers.Independent.Information100.P71 (IsSubchannel)

attribute [local instance] Classical.decEq Classical.propDecidable


theorem solution (k : ℕ) :
    IsState (directionKet k) ∧ IsChannel (directionEncoding k) ∧
    IsChannel (directionRecovery k) ∧
    (∀ D : Superop (Fin (k + 1) × Fin 2) (Fin 2), IsChannel D →
      1 - QuditFidelity.entanglementFidelity 2 (by decide)
          (directionRecovery k ∘ directionEncoding k) ≤
        2 * (1 - QuditFidelity.entanglementFidelity 2 (by decide)
          (D ∘ directionEncoding k))) ∧
    ∀ rho, IsDensityMatrix rho →
      directionRecovery k (directionEncoding k rho) =
        ((k : ℝ) / (k + 2) : ℂ) • dephasing rho +
        ((2 : ℝ) / (k + 2) : ℂ) • mixed (O := Fin 2) ∧
      Filter.Tendsto (fun n : ℕ => directionRecovery n (directionEncoding n rho))
        Filter.atTop (nhds (dephasing rho)) := by
  refine ⟨Spin.state k,Spin.channelE k,Spin.channelR k,?_,?_⟩
  · intro D hd
    rw [Spin.fidelity k _ (Spin.channelR k),Spin.adjScore,Spin.fidelity k _ hd]
    have h := Spin.upper k D hd
    have h1 : (2 * (k:ℝ) + 1) / (2 * (k+1)) ≤ 1 := by field_simp; linarith
    have h2 : 0 ≤ ((k:ℝ)+1)/(k+2) := by positivity
    linarith
  · intro rho h
    refine ⟨Spin.effective k rho h, ?_⟩
    simp_rw [fun n => Spin.effective n rho h]
    have hu : Filter.Tendsto (fun n : ℕ => (n:ℝ)+2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
        (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    have hv : Filter.Tendsto (fun n : ℕ => (2:ℝ)/((n:ℝ)+2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hu
    have hw : Filter.Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+2)) Filter.atTop (nhds 1) := by
      have e (n : ℕ) : (n:ℝ)/(n+2) = 1 - 2/((n:ℝ)+2) := by field_simp; ring
      simp_rw [e]
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hv
    have hlim := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hw).smul
      (tendsto_const_nhds (x:=dephasing rho))).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hv).smul
          (tendsto_const_nhds (x:=mixed (O:=Fin 2))))
    simpa [Function.comp_def] using hlim

end
