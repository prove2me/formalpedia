-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.cq_reverse_shannon_application
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:10.87714+00:00
-- url     : https://prove2.me/submissions/1e09d284-6517-407e-9cf0-c8d25f680f5c

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

section

section
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace DecoderReference
private lemma le_scalar_of_eigs {O : Type} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ}
    (hp : A.PosSemidef) {x : ℝ} (h : ∀ i, hp.1.eigenvalues i ≤ x) : A ≤ (x:ℂ) • 1 := by
  let H := hp.1
  let V := H.eigenvectorUnitary.val
  let e := H.eigenvalues
  have spec : A = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := H.spectral_theorem
  have un : V * Vᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have pd : (diagonal (fun i => ((x-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (h i)
  have eq : diagonal (fun i => ((x-e i : ℝ):ℂ)) = (x:ℂ) • 1 - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,hij]
  have hc := pd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,un,← spec] at hc

private lemma trace_cap {O : Type} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ} (hp : A.PosSemidef) :
    A ≤ (A.trace.re:ℂ) • 1 := by
  apply le_scalar_of_eigs hp; intro i
  have h := congrArg Complex.re hp.1.trace_eq_sum_eigenvalues
  simp only [Complex.re_sum,Complex.ofReal_re] at h
  exact (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq h.symm

private theorem channel_facts {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {T : Superop n m} (ht : IsChannel T) (X Y : Matrix n n ℂ) :
    T (X+Y) = T X + T Y ∧ (T X).trace = X.trace ∧ (X.PosSemidef → (T X).PosSemidef) := by
  obtain ⟨l,E,he,h⟩ := ht
  simp only [h, krausApply]
  refine ⟨by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], ?_, ?_⟩
  · rw [trace_sum]
    simp_rw [trace_mul_cycle (E _) X _]
    rw [← trace_sum, ← Finset.sum_mul, show ∑ j, (E j)ᴴ * E j = 1 from he, one_mul]
  · intro hx
    exact posSemidef_sum _ (fun j _ => hx.mul_mul_conjTranspose_same _)



private theorem trace_pair_pos {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A*B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same X).trace_nonneg).1

private theorem trace_pair_mono {O : Type} [Fintype O] [DecidableEq O] {A B C : Matrix O O ℂ}
    (hA : A.PosSemidef) (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have hn := trace_pair_pos hA (Matrix.le_iff.mp h)
  simpa [Matrix.mul_sub,trace_sub] using hn

private lemma output_density {I O : Type} [Fintype O] [DecidableEq O] (P : RSPCode I O) (w : I) :
    (P.output w).PosSemidef ∧ (P.output w).trace = 1 := by
  let c := (P.S : ℂ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (by exact_mod_cast (Nat.zero_le P.S))
  let M (j : Fin P.K) := c • (P.effect w j).transpose
  have pm j : (M j).PosSemidef := ((P.povm w).1 j).transpose.smul hc
  have hb j : (P.branch w j).PosSemidef := (channel_facts (P.channel j) (M j) 0).2.2 (pm j)
  have htr j : (P.branch w j).trace = (M j).trace := (channel_facts (P.channel j) (M j) 0).2.1
  refine ⟨posSemidef_sum _ (fun j _ => hb j),?_⟩
  rw [RSPCode.output,trace_sum]; simp_rw [htr]; rw [← trace_sum]
  simp [M,← Finset.smul_sum,← Matrix.transpose_sum,(P.povm w).2,c,Matrix.trace_smul,
    (show (P.S : ℂ) ≠ 0 by exact_mod_cast P.Spos.ne')]

private lemma channel_mono {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {T : Superop I O} (hT : IsChannel T) {A B : Matrix I I ℂ} (h : A ≤ B) : T A ≤ T B := by
  have add := (channel_facts hT A (B-A)).1
  rw [show A+(B-A)=B by abel] at add
  rw [add]
  exact le_add_of_nonneg_right ((channel_facts hT (B-A) 0).2.2 (Matrix.le_iff.mp h)).nonneg

/-- Both branch bounds use one density matrix per message, independent of the word. -/
theorem branch_caps {I O : Type} [Fintype O] [DecidableEq O] (P : RSPCode I O) :
    ∃ B : Fin P.K → Matrix O O ℂ, (∀ j, (B j).PosSemidef ∧ (B j).trace = 1) ∧
      ∀ x j, let A := P.branch x j
             A.PosSemidef ∧ A ≤ B j ∧ A ≤ (A.trace.re * P.S : ℝ) • B j := by
  classical
  let u := (P.S : ℂ)⁻¹
  let M (x : I) (j : Fin P.K) := u • (P.effect x j).transpose
  let U : Matrix (Fin P.S) (Fin P.S) ℂ := u • 1
  have nz : (P.S : ℂ) ≠ 0 := by exact_mod_cast P.Spos.ne'
  have up : 0 ≤ u := inv_nonneg.mpr (by exact_mod_cast Nat.zero_le P.S)
  have mpos x j : (M x j).PosSemidef := ((P.povm x).1 j).transpose.smul up
  have sumM x : ∑ j,M x j = U := by simp [M,U,← Finset.smul_sum,← Matrix.transpose_sum,(P.povm x).2]
  refine ⟨fun j => P.decoder j U,fun j => ⟨(channel_facts (P.channel j) U 0).2.2 (.smul .one up),?_⟩,?_⟩
  · rw [(channel_facts (P.channel j) U 0).2.1]; simp [U,u,Matrix.trace_smul,nz]
  intro x j
  have tr : (P.branch x j).trace = (M x j).trace := (channel_facts (P.channel j) _ 0).2.1
  refine ⟨(channel_facts (P.channel j) _ 0).2.2 (mpos x j),channel_mono (P.channel j) ?_,?_⟩
  · change M x j ≤ U
    rw [← sumM x]
    exact Finset.single_le_sum (fun k _ => (mpos x k).nonneg) (Finset.mem_univ j)
  · have cap := channel_mono (P.channel j) (trace_cap (mpos x j))
    let r := (M x j).trace.re * P.S
    have inp : ((M x j).trace.re:ℂ) • (1 : Matrix (Fin P.S) (Fin P.S) ℂ) = (r:ℂ) • U := by
      simp [r,U,u,smul_smul,mul_assoc,nz]
    rw [inp] at cap
    have lin : P.decoder j ((r:ℂ) • U) = (r:ℂ) • P.decoder j U := by
      obtain ⟨_,K,_,hk⟩ := P.channel j
      simp [hk,krausApply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
    rw [lin] at cap
    change P.branch x j ≤ ((P.branch x j).trace.re * P.S : ℝ) • P.decoder j U
    rw [tr]
    exact cap

/-- Operator log comparison with an arbitrarily small, shared regularizer. -/
theorem smoothed_log_bound {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (cap : A ≤ r • B) :
    (A*CFC.log (A+(r*δ) • 1)).trace.re ≤
      A.trace.re * Real.log r + (A*CFC.log (B+δ • 1)).trace.re := by
  have pos : IsStrictlyPositive (B+δ • 1) :=
    (IsStrictlyPositive.smul hδ (isStrictlyPositive_one (A:=Matrix O O ℂ))).nonneg_add hB.nonneg
  have posA : IsStrictlyPositive (A+(r*δ) • 1) :=
    (IsStrictlyPositive.smul (mul_pos hr hδ) (isStrictlyPositive_one (A:=Matrix O O ℂ))).nonneg_add hA.nonneg
  have le : A+(r*δ) • 1 ≤ r • (B+δ • 1) := by
    rw [smul_add,smul_smul]; exact add_le_add_left cap _
  have logcap := trace_pair_mono hA (CFC.log_le_log le posA)
  rw [CFC.log_smul' _ hr pos,Matrix.mul_add,Matrix.trace_add,Complex.add_re] at logcap
  simpa [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.trace_smul,mul_comm] using logcap

private lemma tr_mono {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  simpa using trace_pair_mono (Matrix.PosSemidef.one : (1 : Matrix O O ℂ).PosSemidef) h

theorem entropy_log_reference {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (cap : A ≤ r • B) :
    -vnEntropy A * Real.log 2 ≤ A.trace.re * Real.log r + (A*CFC.log (B+δ • 1)).trace.re := by
  let s := r*δ
  have hs : 0 < s := mul_pos hr hδ
  have fc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn _
  have hf : cfc (fun x : ℝ => x+s) A = A+s • 1 := by
    simpa only [cfc_id' (p := IsSelfAdjoint) ℝ A hA.1,Algebra.algebraMap_eq_smul_one] using
      (cfc_add_const (p := IsSelfAdjoint) s (fun x : ℝ => x) A (fc _) hA.1)
  have hc : cfc (fun x : ℝ => Real.log (x+s)) A = CFC.log (A+s • 1) := by
    rw [← hf]; exact cfc_comp Real.log (fun x : ℝ => x+s) A hA.1
      ((A.finite_real_spectrum.image _).continuousOn _) (fc _)
  have e0 : cfc (fun x : ℝ => x*Real.log x) A =
      Real.log 2 • cfc (fun x : ℝ => x*Real.logb 2 x) A := by
    rw [← cfc_smul (Real.log 2) _ A (fc _)]
    congr 1; funext x; simp [Real.logb,smul_eq_mul]; field_simp
  have cmp : cfc (fun x : ℝ => x*Real.log x) A ≤
      cfc (fun x : ℝ => x*Real.log (x+s)) A := by
    apply cfc_mono _ (fc _) (fc _); intro x hx
    have xp : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
    rcases xp.eq_or_lt with hz | hpos
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by linarith)) xp
  rw [e0,cfc_mul (fun x : ℝ => x) (fun x : ℝ => Real.log (x+s)) A (fc _) (fc _),cfc_id' (p := IsSelfAdjoint) ℝ A hA.1,hc] at cmp
  have traced := (tr_mono cmp).trans (smoothed_log_bound hA hB hr hδ cap)
  simpa only [vnEntropy,neg_neg,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,mul_comm (Real.log 2)] using traced

private lemma cross {O : Type} [Fintype O] [DecidableEq O] (a b : O → ℝ)
    (W : Matrix O O ℂ) :
    (diagonal (fun i => (a i : ℂ))*W*diagonal (fun j => (b j:ℂ))*Wᴴ).trace.re =
      ∑ i, ∑ j, a i*b j*Complex.normSq (W i j) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.diagonal_apply,
    Matrix.conjTranspose_apply,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [show (a i : ℂ)*W i j*(b j:ℂ)*star (W i j) =
    ((a i:ℂ)*(b j:ℂ))*(W i j*star (W i j)) by ring]
  simp [Complex.mul_conj]

private lemma diag_trace {O : Type} [Fintype O] [DecidableEq O] (U : Matrix.unitaryGroup O ℂ)
    (v : O → ℝ) :
    (U.val*diagonal (fun i => (v i:ℂ))*U.valᴴ).trace.re = ∑ i,v i := by
  rw [Matrix.trace_mul_cycle,show U.valᴴ*U.val=1 from Unitary.coe_star_mul_self U,one_mul,trace_diagonal]; simp

/-- Unnormalized Klein inequality, with the second argument strictly positive. -/
theorem klein {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : IsStrictlyPositive B) :
    A.trace.re - B.trace.re ≤ -vnEntropy A * Real.log 2 - (A*CFC.log B).trace.re := by
  let HA := hA.1
  have pB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hB.nonneg
  let HB := pB.1
  let U := HA.eigenvectorUnitary
  let V := HB.eigenvectorUnitary
  let W := U.valᴴ*V.val
  let a := HA.eigenvalues
  let b := HB.eigenvalues
  have specA : A=U.val*diagonal (fun i => (a i:ℂ))*U.valᴴ := HA.spectral_theorem
  have specB : B=V.val*diagonal (fun i => (b i:ℂ))*V.valᴴ := HB.spectral_theorem
  have hlog : CFC.log B = V.val*diagonal (fun j => (Real.log (b j):ℂ))*V.valᴴ := by
    rw [CFC.log,HB.cfc_eq]; rfl
  have pair : (A*CFC.log B).trace.re = ∑ i, ∑ j, a i*Real.log (b j)*Complex.normSq (W i j) := by
    rw [specA,hlog,← cross]
    dsimp only [W]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm U.val]
    simp only [Matrix.mul_assoc]
  have un : W*Wᴴ=1 := by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc V.val,show V.val*V.valᴴ=1 from Unitary.coe_mul_star_self V,one_mul]
    exact Unitary.coe_star_mul_self U
  have un' : Wᴴ*W=1 := by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U.val,show U.val*U.valᴴ=1 from Unitary.coe_mul_star_self U,one_mul]
    exact Unitary.coe_star_mul_self V
  let w i j := Complex.normSq (W i j)
  have rows i : ∑ j,w i j = 1 := by
    have h := congrArg (fun M : Matrix O O ℂ => (M i i).re) un
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_conj,w] using h
  have cols j : ∑ i,w i j = 1 := by
    have h := congrArg (fun M : Matrix O O ℂ => (M j j).re) un'
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,← Complex.normSq_eq_conj_mul_self,w] using h
  have bp j : 0 < b j := hB.spectrum_pos (HB.eigenvalues_mem_spectrum_real j)
  have scalar (i j) : a i - b j ≤ a i*Real.log (a i)-a i*Real.log (b j) := by
    rcases (hA.eigenvalues_nonneg i).eq_or_lt with hz | hp
    · change 0 = a i at hz; rw [← hz]; linarith [bp j]
    · change 0 < a i at hp
      have l := Real.log_le_sub_one_of_pos (div_pos (bp j) hp)
      rw [Real.log_div (bp j).ne' hp.ne'] at l
      have t := mul_le_mul_of_nonneg_right l hp.le
      simp only [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at t
      linarith
  have line i : a i - ∑ j,b j*w i j ≤ a i*Real.log (a i) - ∑ j,a i*Real.log (b j)*w i j := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right (scalar i j) (Complex.normSq_nonneg (W i j)))
    change (∑ j,(a i-b j)*w i j) ≤ ∑ j,(a i*Real.log (a i)-a i*Real.log (b j))*w i j at h
    simpa only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,rows,mul_one] using h
  have col : (∑ i,∑ j,b j*w i j) = ∑ j,b j := by
    rw [Finset.sum_comm]; simp [← Finset.mul_sum,cols]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => line i)
  simp only [Finset.sum_sub_distrib,col] at h
  have en : -vnEntropy A * Real.log 2 = ∑ i,a i*Real.log (a i) := by
    rw [vnEntropy,neg_neg,HA.cfc_eq]
    change (U.val*diagonal (fun i => ((a i*Real.logb 2 (a i):ℝ):ℂ))*U.valᴴ).trace.re * _ = _
    rw [diag_trace,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    simp [Real.logb,mul_assoc,Real.log_pos (by norm_num : (1:ℝ)<2) |>.ne']
  rw [pair,en,specA,specB,diag_trace,diag_trace]
  exact h


end DecoderReference
end
end

section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace RankOverlap

/-- Gamma domination for a scaled beta variable with integer parameters a+1 and b+1.
Both integrals use the unnormalized beta density. -/
theorem beta_mgf (a b : ℕ) (t : ℝ) (ht : t < 1) :
    (1-t)^(a+1) * (∫ x : ℝ in 0..1, exp (((a+b+2:ℕ):ℝ)*(t*x)) * (x^a * (1-x)^b)) ≤
      ∫ x : ℝ in 0..1, x^a * (1-x)^b := by
  let f (x : ℝ) := (1-t)*x/(1-t*x)
  let d (x : ℝ) := (1-t)/(1-t*x)^2
  let g (x : ℝ) := x^a*(1-x)^b
  have hn (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) 1) : 0 < 1-t*x := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    by_cases h : 0 ≤ t
    · linarith [mul_le_mul_of_nonneg_left hx.2 h]
    · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hx.1]
  have hd (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt f (d x) x := by
    have h := (((hasDerivAt_id x).const_mul (1-t)).div
      ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul t)) (hn x hx).ne')
    convert h using 1 <;> first | rfl | (dsimp [d]; ring)
  have hc : ContinuousOn d (Set.uIcc (0:ℝ) 1) := by
    apply continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero _ (hn x hx).ne')
  have hg : Continuous g := by unfold g; fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv hd hc hg
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 1 := by simp [f,(sub_pos.mpr ht).ne']
  rw [h0,h1] at hsub
  change _ ≤ ∫ x in (0:ℝ)..1, g x
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) ..)
      (((hg.comp_continuousOn (fun x hx => (hd x hx).continuousAt.continuousWithinAt)).mul hc).intervalIntegrable)
  intro x hx
  have hh := hn x (Set.Icc_subset_uIcc hx)
  have he : exp (t*x) ≤ (1-t*x)⁻¹ := by
    rw [le_inv_comm₀ (exp_pos _) hh, ← exp_neg]
    linarith [add_one_le_exp (-(t*x))]
  have hden : 1-f x = (1-x)/(1-t*x) := by unfold f; field_simp; ring
  have eq : (g ∘ f) x * d x =
      (1-t)^(a+1) * (((1-t*x)⁻¹)^(a+b+2) * (x^a*(1-x)^b)) := by
    simp only [Function.comp_apply,g,hden,f,d,div_pow,mul_pow,pow_add,pow_one,inv_pow]
    field_simp
  change _ ≤ (g ∘ f) x * d x
  rw [eq,exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le he _) (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))) (pow_nonneg (sub_pos.mpr ht).le _)

theorem overlap_chernoff_rates (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) :
    a^2/4 ≤ a - Real.log (1+a) ∧ a^2/2 ≤ -a - Real.log (1-a) := by
  have aux (s c : ℝ) (hpos : ∀ x ∈ Set.Icc 0 a, 0 < 1+s*x)
      (hslope : ∀ x ∈ Set.Icc 0 a, 0 ≤ s - s/(1+s*x) - c*(2*x)) :
      c*a^2 ≤ s*a - Real.log (1+s*a) := by
    let f (x : ℝ) := s*x - Real.log (1+s*x) - c*x^2
    have hd (x : ℝ) (hx : x ∈ Set.Icc 0 a) :
        HasDerivAt f (s - s/(1+s*x) - c*(2*x)) x := by
      have hl := ((hasDerivAt_id x).const_mul s).const_add 1
      have hd' := (((hasDerivAt_id x).const_mul s).sub (hl.log (hpos x hx).ne')).sub
        (((hasDerivAt_id x).pow 2).const_mul c)
      simpa [f, id_eq, Pi.sub_def] using hd'
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).deriv.symm ▸ hslope x (interior_subset hx))
    have he := hm (show 0 ∈ Set.Icc 0 a from ⟨le_rfl, ha⟩)
      (show a ∈ Set.Icc 0 a from ⟨ha, le_rfl⟩) ha
    simp [f] at he
    linarith
  constructor
  · have h := aux 1 (1/4) (fun x hx => by linarith [hx.1]) (fun x hx => by
      have h : 0 < 1+x := by linarith [hx.1]
      simp only [one_mul]
      field_simp [h]
      nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith [hx.2])])
    simpa [div_eq_inv_mul] using h
  · have h := aux (-1) (1/2) (fun x hx => by linarith [hx.2]) (fun x hx => by
      have h : 0 < 1+ -x := by linarith [hx.2]
      simp only [neg_one_mul]
      field_simp [h]
      nlinarith [sq_nonneg x])
    simpa [div_eq_inv_mul, sub_eq_add_neg] using h

theorem rank_chernoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℕ) {K : ℕ} (X : Fin K → Ω → ℝ)
    (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (henv : ∀ i t, t < 1 → Integrable (fun ω => exp (t * X i ω)) μ ∧
      mgf (X i) μ t ≤ ((1-t)⁻¹)^p) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    μ.real {ω | ((p*K:ℕ):ℝ)*a < |(∑ i, X i ω) - (p*K:ℕ)|} ≤ 2 * exp (-((p*K:ℕ):ℝ)*a^2/4) := by
  let S := ∑ i, X i
  have hi (t : ℝ) (ht : t < 1) : Integrable (fun ω => exp (t * S ω)) μ :=
    hind.integrable_exp_mul_sum hm (fun i _ => (henv i t ht).1)
  have mg (t : ℝ) (ht : t < 1) : mgf S μ t ≤ ((1-t)⁻¹)^(p*K) := by
    rw [show mgf S μ t = _ from hind.mgf_sum hm Finset.univ]
    simpa [pow_mul] using Finset.prod_le_prod (s := Finset.univ) (fun i _ => show 0 ≤ mgf (X i) μ t from mgf_nonneg)
      (fun i _ => (henv i t ht).2)
  have bound (b : ℝ) (hb : 0 < b) :
      exp (-((b-1)/b) * (((p*K:ℕ):ℝ)*b)) * mgf S μ ((b-1)/b) ≤
        exp (-((p*K:ℕ):ℝ)*(b-1-log b)) := by
    have ht : (b-1)/b < 1 := (div_lt_iff₀ hb).mpr (by linarith)
    have he : (1-(b-1)/b)⁻¹ = b := by field_simp; ring
    calc
      _ ≤ exp _ * ((1-(b-1)/b)⁻¹)^(p*K) := mul_le_mul_of_nonneg_left (mg _ ht) (exp_pos _).le
      _ = _ := by
        rw [he, ← exp_log hb, ← exp_nat_mul, ← exp_add]
        simp only [exp_log hb]
        congr 1
        field_simp
        ring
  obtain ⟨hr,hl⟩ := overlap_chernoff_rates a ha.le ha'
  have eU := (measure_ge_le_exp_mul_mgf (((p*K:ℕ):ℝ)*(1+a))
    (show 0 ≤ ((1+a)-1)/(1+a) by exact div_nonneg (by linarith) (by linarith)) (hi _ (by
      apply (div_lt_iff₀ (by positivity)).mpr; linarith))).trans (bound (1+a) (by linarith))
  have eL := (measure_le_le_exp_mul_mgf (((p*K:ℕ):ℝ)*(1-a))
    (show ((1-a)-1)/(1-a) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    (hi _ (by apply (div_lt_iff₀ (by linarith)).mpr; linarith))).trans (bound (1-a) (by linarith))
  let U := {ω | ((p*K:ℕ):ℝ)*(1+a) ≤ S ω}
  let L := {ω | S ω ≤ ((p*K:ℕ):ℝ)*(1-a)}
  have sub : {ω | ((p*K:ℕ):ℝ)*a < |(∑ i, X i ω) - (p*K:ℕ)|} ⊆ U ∪ L := by
    intro ω h
    change ((p*K:ℕ):ℝ)*a < |(∑ i, X i ω) - (p*K:ℕ)| at h
    change _ ≤ S ω ∨ S ω ≤ _
    simp only [S, Finset.sum_apply]
    rcases lt_abs.mp h with h|h
    · left; linarith
    · right; linarith
  apply (measureReal_mono sub).trans ((measureReal_union_le U L).trans _)
  apply (add_le_add eU eL).trans
  have hk : (0:ℝ) ≤ ((p*K:ℕ):ℝ) := by positivity
  have up : exp (-((p*K:ℕ):ℝ)*(1+a-1-log (1+a))) ≤ exp (-((p*K:ℕ):ℝ)*a^2/4) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hr)]
  have low : exp (-((p*K:ℕ):ℝ)*(1-a-1-log (1-a))) ≤ exp (-((p*K:ℕ):ℝ)*a^2/4) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hl), mul_nonneg hk (sq_nonneg a)]
  linarith

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open scoped Matrix.Norms.Elementwise

/-- Reduction of the published statement to the single Haar overlap MGF. -/
theorem haar_overlap_of_moments {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu] (D K p : ℕ)
    (hD : 0 < D) (hK : 0 < K) (hp : p ≤ D)
    (phi : RSPVector (Fin D)) (P : Matrix (Fin D) (Fin D) ℂ)
    (_hHerm : P.IsHermitian) (_hProj : P * P = P) (hRank : P.trace.re = p)
    (U : Fin K → Omega → Matrix.unitaryGroup (Fin D) ℂ)
    (hMeas : ∀ k, Measurable (U k)) (hInd : iIndepFun U mu)
    (hHaar : ∀ k, Measure.map (U k) mu = QAlgorithms.Schur.unitaryHaar D)
    (hMoment : ∀ t : ℝ, t < 1 → mgf (fun V : Matrix.unitaryGroup (Fin D) ℂ =>
      (D:ℝ)*((V.val * pureDensity phi.val * V.valᴴ * P).trace.re))
      (QAlgorithms.Schur.unitaryHaar D) t ≤ ((1-t)⁻¹)^p)
    (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    mu {w | |(∑ k, ((U k w : Matrix (Fin D) (Fin D) ℂ) * pureDensity phi.val *
      (U k w : Matrix (Fin D) (Fin D) ℂ)ᴴ * P).trace.re) /
      (K : ℝ) - (p : ℝ) / D| ≥ eps * p / D} ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(K : ℝ) * p * eps ^ 2 / 6)) := by
  by_cases hp0 : p = 0
  · subst p
    simp
  have hp' : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  let Y (V : Matrix.unitaryGroup (Fin D) ℂ) := (V.val * pureDensity phi.val * V.valᴴ * P).trace.re
  let F (V : Matrix.unitaryGroup (Fin D) ℂ) := (D:ℝ)*Y V
  have hc : Continuous F := by unfold F Y; fun_prop
  let X (k : Fin K) := F ∘ U k
  have hm (k) : Measurable (X k) := hc.measurable.comp (hMeas k)
  have hi := hInd.comp (fun _ => F) (fun _ => hc.measurable)
  have env (k : Fin K) (t : ℝ) (ht : t < 1) :
      Integrable (fun w => exp (t*X k w)) mu ∧ mgf (X k) mu t ≤ ((1-t)⁻¹)^p := by
    let H := fun V => exp (t*F V)
    have hH : Continuous H := by unfold H; fun_prop
    have hl : HasLaw (U k) (QAlgorithms.Schur.unitaryHaar D) mu := ⟨(hMeas k).aemeasurable,hHaar k⟩
    constructor
    · apply (integrable_map_measure (g := H) hH.aestronglyMeasurable (hMeas k).aemeasurable).mp
      exact hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (hl.integral_comp (f := H) hH.aestronglyMeasurable).trans_le (hMoment t ht)
  let a := 5*eps/6
  have tail := rank_chernoff mu p X hi hm env a (by dsimp [a]; positivity) (by dsimp [a]; linarith)
  rw [← ofReal_measureReal (μ := mu)]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono ?_).trans (tail.trans ?_)
  · intro w hw
    change eps*p/D ≤ |(∑ k, Y (U k w))/(K:ℝ) - (p:ℝ)/D| at hw
    change ((p*K:ℕ):ℝ)*a < |(∑ k, X k w) - ((p*K:ℕ):ℝ)|
    have eq : (∑ k, X k w) - ((p*K:ℕ):ℝ) = ((D:ℝ)*K)*((∑ k, Y (U k w))/(K:ℝ) - (p:ℝ)/D) := by
      simp only [X,F,Function.comp_apply, ← Finset.mul_sum,Nat.cast_mul]
      field_simp
    rw [eq,abs_mul, abs_of_pos (mul_pos hd hk)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hw (mul_pos hd hk).le)
    dsimp [a]; push_cast; field_simp; nlinarith [mul_pos (mul_pos heps hp') hk]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply exp_le_exp.mpr
    have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp [a]; push_cast
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk.le hp'.le) (sq_nonneg eps)) (sub_nonneg.mpr hlog),
      mul_nonneg (mul_nonneg hk.le hp'.le) (sq_nonneg eps)]

end RankOverlap

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 MeasureTheory ProbabilityTheory Matrix
open MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise InnerProductSpace NNReal ENNReal
set_option maxHeartbeats 1000000
namespace RadialHaar
abbrev V (D : ℕ) := EuclideanSpace ℂ (Fin D)
abbrev U (D : ℕ) := Matrix.unitaryGroup (Fin D) ℂ
abbrev haar (D : ℕ) := QAlgorithms.Schur.unitaryHaar D
local instance (D : ℕ) : IsProbabilityMeasure (haar D) := ⟨Measure.haarMeasure_self⟩
def iso {D : ℕ} (A : U D) : V D ≃ₗᵢ[ℝ] V D :=
  let T := Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ)
  let B : unitary (V D →L[ℂ] V D) := ⟨T A.val, Unitary.map_mem T A.property⟩
  let u := Unitary.linearIsometryEquiv B
  { u.toLinearEquiv.restrictScalars ℝ with norm_map' := u.norm_map }
private theorem iso_mul {D : ℕ} (A B : U D) (x : V D) :
    iso (A*B) x = iso A (iso B x) := by
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin D) (A.val*B.val) x = _
  rw [map_mul]; rfl
private theorem send {D : ℕ} (i : Fin D) (x : V D) (hx : ‖x‖=1) :
    ∃ A : U D, iso A ((EuclideanSpace.basisFun _ ℂ) i) = x := by
  let s : Set (Fin D) := {i}
  let v : Fin D → V D := fun _ => x
  have orth : Orthonormal ℂ (s.domRestrict v) := by
    apply orthonormal_iff_ite.mpr
    intro j k
    have h : j=k := Subtype.ext ((Set.mem_singleton_iff.mp j.property).trans (Set.mem_singleton_iff.mp k.property).symm)
    subst k
    simp [s,v,Set.domRestrict,inner_self_eq_norm_sq_to_K,hx]
  obtain ⟨b,hb⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp [V])
  let e₀ := EuclideanSpace.basisFun (Fin D) ℂ
  let e := e₀.equiv b (Equiv.refl _)
  refine ⟨⟨_,e.toMatrix_mem_unitaryGroup e₀ e₀⟩,?_⟩
  have h := e.toLinearEquiv.toLinearMap.toMatrix_mulVec_repr e₀.toBasis e₀.toBasis (e₀ i)
  have hh : e (e₀ i) = x := (OrthonormalBasis.equiv_apply_basis ..).trans (hb i (by simp [s]))
  apply WithLp.ofLp_injective 2
  exact h.trans (congrArg WithLp.ofLp hh)
local instance (D : ℕ) : CompactSpace (U D) := QAlgorithms.Schur.unitaryCompact D
local instance (D : ℕ) : SecondCountableTopology (U D) := by
  letI : SecondCountableTopology (Matrix (Fin D) (Fin D) ℂ) := inferInstanceAs (SecondCountableTopology (Fin D → Fin D → ℂ))
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
private theorem right {D : ℕ} (A : U D) : (haar D).map (· * A) = haar D := by
  unfold haar QAlgorithms.Schur.unitaryHaar
  symm
  apply (haarMeasure_eq_iff _ _).mpr
  rw [Measure.map_apply (measurable_mul_const _) (by exact MeasurableSet.univ)]
  exact measure_univ (μ := haar D)
private theorem cont {D : ℕ} : Continuous (fun p : U D × V D => iso p.1 p.2) := by
  change Continuous (fun p : U D × V D => WithLp.toLp 2 (p.1.val *ᵥ p.2.ofLp))
  apply (PiLp.continuous_toLp ..).comp
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp ..).comp continuous_snd)
attribute [local irreducible] iso
private theorem fixed_cont {D : ℕ} (v : V D) : Continuous (fun A : U D => iso A v) := by
  let k : U D → U D × V D := fun A => (A,v)
  have hk : Continuous k := continuous_id.prodMk continuous_const
  change Continuous ((fun p : U D × V D => iso p.1 p.2) ∘ k)
  exact Continuous.comp (g := fun p : U D × V D => iso p.1 p.2) (f := k) cont hk
private theorem smap {D : ℕ} (x : V D) : Measurable (fun p : U D × V D => ‖p.2‖ • iso p.1 x) := measurable_snd.norm.smul ((fixed_cont x).measurable.comp measurable_fst)
private theorem gmap {D : ℕ} : Measurable (fun p : U D × V D => iso p.1 p.2) := cont.measurable
private theorem orbit {D : ℕ} (i : Fin D) (x y : V D) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    (haar D).map (fun A => iso A x) = (haar D).map (fun A => iso A y) := by
  have aux (z : V D) (hz : ‖z‖=1) :
      (haar D).map (fun A => iso A z) = (haar D).map (fun A => iso A ((EuclideanSpace.basisFun _ ℂ) i)) := by
    obtain ⟨B,rfl⟩ := send i z hz
    simp_rw [← iso_mul]
    exact (Measure.map_map (cont.comp (continuous_id.prodMk continuous_const)).measurable (measurable_mul_const B)).symm.trans (by rw [right]; rfl)
  exact (aux x hx).trans (aux y hy).symm

/-- An independent Gaussian radius times a Haar-rotated unit vector is standard Gaussian. -/
theorem synthesis {D : ℕ} (hd : 0<D) (x : V D) (hx : ‖x‖=1) :
    ((haar D).prod (stdGaussian (V D))).map (fun p : U D × V D => ‖p.2‖ • iso p.1 x) = stdGaussian (V D) := by
  let γ := stdGaussian (V D)
  let m := haar D
  haveI : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure (haar D))
  haveI : IsProbabilityMeasure γ := inferInstanceAs (IsProbabilityMeasure (stdGaussian (V D)))
  haveI : SFinite m := inferInstanceAs (SFinite (haar D))
  haveI : SFinite γ := inferInstanceAs (SFinite (stdGaussian (V D)))
  let F (p : U D × V D) := ‖p.2‖ • iso p.1 x
  let G (p : U D × V D) := iso p.1 p.2
  have hc (v : V D) : Continuous (fun A : U D => iso A v) := fixed_cont v
  have hf : Measurable F := smap x
  have hg : Measurable G := gmap
  have h (z : V D) : m.map (fun A => F (A,z)) = m.map (fun A => G (A,z)) := by
    by_cases hz : z=0
    · subst z; simp [F,G]
    let y := ‖z‖⁻¹ • z
    have hy : ‖y‖=1 := by simp [y,norm_smul,hz]
    have he : ‖z‖ • y = z := by simp [y,smul_smul,hz]
    have hor := congrArg (Measure.map (fun v : V D => ‖z‖ • v)) (orbit ⟨0,hd⟩ x y hx hy)
    have ms : Measurable (fun v : V D => ‖z‖ • v) := (continuous_const_smul (T := V D) ‖z‖).measurable
    rw [Measure.map_map ms (hc x).measurable,Measure.map_map ms (hc y).measurable] at hor
    change m.map _ = m.map _ at hor
    refine hor.trans ?_
    congr 1; funext A
    exact ((iso A).map_smul _ _).symm.trans (congrArg (iso A) he)
  ext s hs
  change (m.prod γ).map F s = γ s
  rw [Measure.map_apply hf hs,Measure.prod_apply_symm (hf hs)]
  calc
    _ = ∫⁻ z, m ((fun A => G (A,z)) ⁻¹' s) ∂γ := by
      apply lintegral_congr; intro z
      exact (Measure.map_apply ((hf.comp (measurable_id.prodMk measurable_const))) hs).symm.trans ((congrArg (fun ν : Measure (V D) => ν s) (h z)).trans (Measure.map_apply (hc z).measurable hs))
    _ = (m.prod γ) (G ⁻¹' s) := (Measure.prod_apply_symm (hg hs)).symm
    _ = _ := by
      rw [Measure.prod_apply (hg hs)]
      calc
        _ = ∫⁻ _ : U D, γ s ∂m := by
          apply lintegral_congr; intro A
          exact (Measure.map_apply (iso A).continuous.measurable hs).symm.trans (congrArg (fun ν : Measure (V D) => ν s) (stdGaussian_map (iso A)))
        _ = _ := by simp [m]
private abbrev J (D : ℕ) := (_i : Fin D) × Fin 2
private def basis (D : ℕ) := Pi.orthonormalBasis (fun _ : Fin D => Complex.orthonormalBasisOneI)
private def C {D : ℕ} (z : V D) := ((basis D).repr z).ofLp
private theorem cmeas {D : ℕ} : Measurable (@C D) := by unfold C; fun_prop
private theorem coordlaw (D : ℕ) :
    (stdGaussian (V D)).map C = Measure.pi (fun _ : J D => gaussianReal 0 1) := by
  change ((stdGaussian (V D)).map (WithLp.ofLp ∘ (basis D).repr)) = _
  rw [← Measure.map_map (by fun_prop) (basis D).repr.continuous.measurable, stdGaussian_map,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id
private theorem energy (D : ℕ) (z : V D) (i : Fin D) :
    ‖z i‖^2 = ∑ k : Fin 2, C z ⟨i,k⟩ ^ 2 := by
  rw [Fin.sum_univ_two]
  change ‖z i‖ ^ 2 = ((Complex.orthonormalBasisOneI.repr (z i)) 0)^2 + ((Complex.orthonormalBasisOneI.repr (z i)) 1)^2
  rw [Complex.orthonormalBasisOneI_repr_apply, Complex.sq_norm]
  simp [Complex.normSq_apply,sq]
private theorem radial_mean (D : ℕ) :
    Integrable (fun z : V D => ‖z‖^2) (stdGaussian _) ∧
    (∫ z : V D, ‖z‖^2 ∂stdGaussian _) = 2*D := by
  let γ := stdGaussian (V D)
  let X (j : J D) (z : V D) := C z j
  have laws (j) : HasLaw (X j) (gaussianReal 0 1) γ := by
    exact ⟨((measurable_pi_apply j).comp cmeas).aemeasurable,
      (Measure.map_map (measurable_pi_apply j) cmeas).symm.trans (by rw [coordlaw]; exact (measurePreserving_eval _ j).map_eq)⟩
  have lp := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have vi := variance_eq_sub (X := id) (μ := gaussianReal 0 1) lp
  rw [variance_id_gaussianReal] at vi
  change ((1:ℝ≥0):ℝ) = (∫ x : ℝ, x^2 ∂gaussianReal 0 1) - (∫ x,x ∂gaussianReal 0 1)^2 at vi
  have eq : (fun z : V D => ‖z‖^2) = fun z => ∑ j, X j z ^2 := by
    funext z; rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sigma]
    simp only [X,energy D z]
  have hi (j) : Integrable (fun z => X j z ^2) γ := by
    apply (integrable_map_measure (g := fun x : ℝ => x^2) (by fun_prop) (laws j).aemeasurable).mp
    rw [(laws j).map_eq]; exact lp.integrable_sq
  have he (j) : (∫ z, X j z ^2 ∂γ) = 1 :=
    ((laws j).integral_comp (f := fun x : ℝ => x^2) (by fun_prop)).trans (by simpa [integral_id_gaussianReal] using vi.symm)
  rw [eq]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
  change (∫ z, ∑ j, X j z ^2 ∂γ) = _
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp [he,J,Fintype.card_sigma,mul_comm]

/-- A quadratic observable of a Haar unit vector is dominated in exponential
moments by the same observable of a standard Gaussian with half-energy scaling. -/
theorem radial_jensen {D : ℕ} (hd : 0<D) (x : V D) (hx : ‖x‖=1)
    (q : V D → ℝ) (hc : Continuous q)
    (hq : ∀ (r : ℝ) (z : V D), q (r • z) = r^2*q z)
    (t : ℝ) (hi : Integrable (fun z => Real.exp (t*q z/2)) (stdGaussian (V D))) :
    (∫ A : U D, Real.exp (t*D*q (iso A x)) ∂haar D) ≤
      ∫ z, Real.exp (t*q z/2) ∂stdGaussian (V D) := by
  let γ := stdGaussian (V D)
  let m := haar D
  haveI : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure (haar D))
  haveI : IsProbabilityMeasure γ := inferInstanceAs (IsProbabilityMeasure (stdGaussian (V D)))
  haveI : SFinite m := inferInstanceAs (SFinite (haar D))
  haveI : SFinite γ := inferInstanceAs (SFinite (stdGaussian (V D)))
  let S (p : U D × V D) := ‖p.2‖ • iso p.1 x
  let F (p : U D × V D) := Real.exp (t*q (S p)/2)
  have cx : Continuous (fun A : U D => iso A x) := fixed_cont x
  have hS : Measurable S := smap x
  have law : HasLaw S γ (m.prod γ) := ⟨hS.aemeasurable,synthesis hd x hx⟩
  have iF : Integrable F (m.prod γ) := by
    apply (integrable_map_measure (g := fun z => Real.exp (t*q z/2)) (by fun_prop) hS.aemeasurable).mp
    rw [law.map_eq]; exact hi
  have eq := law.integral_comp (f := fun z => Real.exp (t*q z/2)) hi.aestronglyMeasurable
  change (∫ A : U D, _ ∂m) ≤ _
  rw [← eq,show (fun z => Real.exp (t*q z/2)) ∘ S = F from rfl,integral_prod _ iF]
  apply integral_mono_ae ((show Continuous (fun A : U D => Real.exp (t*D*q (iso A x))) by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) iF.integral_prod_left
  filter_upwards [iF.prod_right_ae] with A hA
  let c := t*q (iso A x)/2
  have he (z : V D) : F (A,z) = Real.exp (c*‖z‖^2) := by
    unfold F S c; rw [hq]; congr 1; ring
  simp_rw [he] at hA ⊢
  have j := convexOn_exp.map_integral_le (μ := γ) Real.continuous_exp.continuousOn isClosed_univ
    (f := fun z : V D => c*‖z‖^2) (ae_of_all _ fun _ => Set.mem_univ _) ((radial_mean D).1.const_mul c) hA
  rw [integral_const_mul,(radial_mean D).2] at j
  rw [show t*D*q (iso A x) = c*(2*D) by unfold c; ring]
  exact j

open Real
theorem gaussian_half_square_mgf (t : ℝ) (ht : t < 1) :
    (∫ x : ℝ, Real.exp (t*x^2/2) ∂gaussianReal 0 1) = (Real.sqrt (1-t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
    mul_assoc, ← Real.exp_add]
  simp_rw [show ∀ x : ℝ, -x^2/2 + t*x^2/2 = -((1-t)/2)*x^2 by intro x; ring]
  rw [integral_const_mul, integral_gaussian]
  have hh : Real.pi / ((1-t)/2) = (2*Real.pi)/(1-t) := by field_simp
  rw [hh, Real.sqrt_div (by positivity)]
  field_simp

def masked {D : ℕ} (s : Finset (Fin D)) (z : V D) := ∑ i ∈ s, ‖z i‖^2

theorem gaussian_mask (D : ℕ) (s : Finset (Fin D)) (t : ℝ) (ht : t < 1) :
    (∫ z : V D, exp (t*masked s z/2) ∂stdGaussian _) = (1-t)⁻¹^s.card := by
  classical
  let γ := stdGaussian (V D)
  let R := Measure.pi (fun _ : J D => gaussianReal 0 1)
  let h (j : J D) (v : ℝ) := exp ((if j.1 ∈ s then t else 0)*v^2/2)
  have eq (z : V D) : exp (t*masked s z/2) = ∏ j, h j (C z j) := by
    unfold h
    rw [← Real.exp_sum]
    congr 1
    rw [Fintype.sum_sigma]
    simp only [masked,energy D z,Finset.mul_sum,Finset.sum_div]
    rw [← Finset.sum_subset (Finset.subset_univ s) (f := fun i => ∑ k : Fin 2, (if i ∈ s then t else 0)*C z ⟨i,k⟩^2/2) (by intro i _ hi; simp [hi])]
    apply Finset.sum_congr rfl; intro i hi; simp [hi]
  simp_rw [eq]
  have hl : HasLaw (@C D) R γ := ⟨cmeas.aemeasurable,coordlaw D⟩
  rw [show (∫ z : V D, ∏ j, h j (C z j) ∂stdGaussian _) = (∫ g, ∏ j, h j (g j) ∂ R) from
    hl.integral_comp (f := fun g => ∏ j, h j (g j)) (by apply Continuous.aestronglyMeasurable; apply continuous_finsetProd; intro j _; unfold h; fun_prop)]
  rw [show R = _ from rfl,integral_fintype_prod_eq_prod (f := h),Fintype.prod_sigma]
  have m (i : Fin D) : (∏ k : Fin 2, ∫ v, h ⟨i,k⟩ v ∂gaussianReal 0 1) = if i ∈ s then (1-t)⁻¹ else 1 := by
    by_cases hi : i ∈ s
    · simp [h,hi,gaussian_half_square_mgf t ht,inv_pow,Real.sq_sqrt (sub_pos.mpr ht).le]
    · simp [h,hi]
  simp_rw [m]
  rw [← Finset.prod_filter]; simp

attribute [local semireducible] iso
private theorem conjugate {D : ℕ} (A : U D) (z : V D) :
    pureDensity (iso A z) = A.val * pureDensity z * A.valᴴ := by
  change vecMulVec (A.val *ᵥ z.ofLp) (star (A.val *ᵥ z.ofLp)) =
    A.val * vecMulVec z.ofLp (star z.ofLp) * A.valᴴ
  rw [mul_vecMulVec,vecMulVec_mul,star_mulVec]

private def payoff {D : ℕ} (P : Matrix (Fin D) (Fin D) ℂ) (z : V D) := (pureDensity z * P).trace.re

private theorem diagonal_payoff {D p : ℕ} (P : Matrix (Fin D) (Fin D) ℂ)
    (hh : P.IsHermitian) (hp : P*P=P) (ht : P.trace.re = p) :
    ∃ (s : Finset (Fin D)) (W : U D), s.card=p ∧ ∀ z : V D, payoff P (iso W z) = masked s z := by
  classical
  let W := hh.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ _ (star W)
  let d := hh.eigenvalues
  have hd : T P = diagonal (fun i => (d i:ℂ)) := hh.conjStarAlgAut_star_eigenvectorUnitary
  have hi := congrArg T hp
  rw [map_mul,hd,diagonal_mul_diagonal] at hi
  have hval (i) : d i = 0 ∨ d i = 1 := by
    have h := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M i i) hi
    simp only [diagonal_apply_eq] at h
    have h' : d i * d i = d i := by exact_mod_cast h
    by_cases hz : d i = 0
    · exact Or.inl hz
    · exact Or.inr (by apply (mul_right_inj' hz).mp; simpa using h')
  let s := Finset.univ.filter (fun i => d i = 1)
  have ind (i) : d i = if i ∈ s then 1 else 0 := by
    rcases hval i with h|h <;> simp [s,h]
  have htr := congrArg Complex.re hh.trace_eq_sum_eigenvalues
  change P.trace.re = (∑ i, (d i:ℂ)).re at htr
  have hsum : (p:ℝ) = ∑ i, d i := by simpa [ht] using htr
  refine ⟨s,W,?_,?_⟩
  · simp_rw [ind] at hsum
    exact_mod_cast (by simpa using hsum.symm : (s.card:ℝ) = p)
  · intro z
    unfold payoff
    rw [conjugate, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm W.val, Matrix.mul_assoc]
    have he : W.valᴴ*P*W.val = diagonal (fun i => (d i:ℂ)) := by simpa only [T,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose] using hd
    rw [he]
    simp [trace,mul_diagonal,pureDensity,Complex.mul_conj,ind,masked,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow]

theorem haar_mgf {D p : ℕ} (hd : 0<D) (x : RSPVector (Fin D)) (P : Matrix (Fin D) (Fin D) ℂ)
    (hh : P.IsHermitian) (hp : P*P=P) (ht : P.trace.re = p) (t : ℝ) (h : t<1) :
    mgf (fun A : U D => (D:ℝ)*((A.val*pureDensity x.val*A.valᴴ*P).trace.re)) (haar D) t ≤ (1-t)⁻¹^p := by
  obtain ⟨s,W,hcard,he⟩ := diagonal_payoff P hh hp ht
  let F := fun z : V D => exp (t*payoff P z/2)
  have hc : Continuous (payoff P) := by
    unfold payoff pureDensity
    change Continuous (fun z : V D => (∑ i, ∑ j, (z i * (starRingEnd ℂ) (z j))*P j i).re)
    fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have law : HasLaw (iso W) (stdGaussian (V D)) (stdGaussian (V D)) :=
    ⟨(iso W).continuous.aemeasurable,stdGaussian_map _⟩
  have eq : (∫ z, F z ∂stdGaussian (V D)) = (1-t)⁻¹^p := by
    rw [← law.integral_comp hF.aestronglyMeasurable]
    change (∫ z : V D, exp (t*payoff P (iso W z)/2) ∂stdGaussian _) = _
    simp_rw [he]
    exact (gaussian_mask D s t h).trans (by rw [hcard])
  have hf : Integrable F (stdGaussian (V D)) := by
    by_contra hn
    rw [integral_undef hn] at eq
    exact (pow_pos (inv_pos.mpr (sub_pos.mpr h)) p).ne' eq.symm
  have hom (r : ℝ) (z : V D) : payoff P (r • z) = r^2 * payoff P z := by
    have e : pureDensity (r • z) = r^2 • pureDensity z := by
      ext i j
      simp [pureDensity,Complex.real_smul,smul_eq_mul,Complex.ofReal_pow,sq]
      <;> ring
    simp only [payoff,e,smul_mul_assoc,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rw [← eq]
  refine le_trans (le_of_eq ?_) (radial_jensen hd x.val x.property (payoff P) hc hom t hf)
  unfold mgf payoff
  simp_rw [conjugate,mul_assoc t]
end RadialHaar
end
open MeasureTheory ProbabilityTheory QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54
open scoped Matrix ENNReal
theorem packingHaarTail {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu] (D K p : ℕ)
    (hD : 0 < D) (hK : 0 < K) (hp : p ≤ D)
    (phi : RSPVector (Fin D)) (P : Matrix (Fin D) (Fin D) ℂ)
    (hHerm : P.IsHermitian) (hProj : P * P = P) (hRank : P.trace.re = p)
    (U : Fin K → Omega → Matrix.unitaryGroup (Fin D) ℂ)
    (hMeas : ∀ k, Measurable (U k)) (hInd : iIndepFun U mu)
    (hHaar : ∀ k, Measure.map (U k) mu = QAlgorithms.Schur.unitaryHaar D)
    (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    mu {w | |(∑ k, ((U k w : Matrix (Fin D) (Fin D) ℂ) * pureDensity phi.val *
      (U k w : Matrix (Fin D) (Fin D) ℂ)ᴴ * P).trace.re) /
      (K : ℝ) - (p : ℝ) / D| ≥ eps * p / D} ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(K : ℝ) * p * eps ^ 2 / 6)) := RankOverlap.haar_overlap_of_moments mu D K p hD hK hp phi P hHerm hProj hRank U hMeas hInd hHaar
      (RadialHaar.haar_mgf hD phi P hHerm hProj hRank) eps heps hepsOne
end

section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54
open scoped ENNReal MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace EntangledPreparation
abbrev Register (D : ℕ) := Matrix (Fin D) (Fin D) ℂ
abbrev Gates (D : ℕ) := Matrix.unitaryGroup (Fin D) ℂ

def testMean {D K : ℕ} (U : Fin K → Gates D) (x : RSPVector (Fin D)) (P : Register D) : ℝ :=
  (∑ k,((U k).val * pureDensity x.val * (U k).valᴴ * P).trace.re) / K

private theorem exists_avoiding {Ω T : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset T) (bad : T → Set Ω)
    (b : ℝ) (h : ∀ j ∈ s, μ.real (bad j) ≤ b) (hb : s.card * b < 1) :
    ∃ ω, ∀ j ∈ s, ω ∉ bad j := by
  classical
  by_contra! hn
  have hu : (⋃ j ∈ s, bad j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨j, hj, hm⟩ := hn ω
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hm⟩
  have hm := measureReal_biUnion_finset_le (μ := μ) s bad
  rw [hu] at hm
  have hs := (Finset.sum_le_sum h)
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  simp [Measure.real] at hm
  exact (not_lt_of_ge (hm.trans hs)) hb

/-- A single deterministic list of unitaries works for all projectors and all
test vectors. The smallest allowed rank controls the required sample size. -/
theorem simultaneous_projector_tests {D K r : ℕ} (hD : 0<D) (hK : 0<K)
    {I : Type} [Fintype I] (P : I → Register D) (p : I → ℕ)
    (hr : ∀ i,r ≤ p i) (hd : ∀ i,p i ≤ D)
    (herm : ∀ i,(P i).IsHermitian) (idem : ∀ i,P i*P i=P i) (rank : ∀ i,(P i).trace.re=p i)
    (N : Finset (RSPVector (Fin D))) {ε : ℝ} (he : 0<ε) (he' : ε≤1)
    (budget : (Fintype.card I : ℝ)*N.card*(2 * (2:ℝ)^(-(K:ℝ)*r*ε^2/6)) < 1) :
    ∃ U : Fin K → Gates D, ∀ i, ∀ x ∈ N,
      testMean U x (P i) ≤ (1+ε)*p i/D := by
  classical
  let H := QAlgorithms.Schur.unitaryHaar D
  letI : IsProbabilityMeasure H := ⟨Measure.haarMeasure_self⟩
  let μ := Measure.pi (fun _ : Fin K => H)
  let U (i : Fin K) (ω : Fin K → Gates D) := ω i
  have ind : iIndepFun U μ := iIndepFun_pi (X:=fun _ : Fin K => id) (μ:=fun _ => H) (fun _ => measurable_id.aemeasurable)
  let bad (j : I × RSPVector (Fin D)) := {ω : Fin K → Gates D |
    ε * p j.1 / D ≤ |testMean ω j.2 (P j.1) - (p j.1 : ℝ)/D|}
  let B := 2*(2:ℝ)^(-(K:ℝ)*r*ε^2/6)
  have tail (j : I × RSPVector (Fin D)) : μ.real (bad j) ≤ B := by
    have t := packingHaarTail μ D K (p j.1) hD hK (hd _) j.2 (P j.1) (herm _) (idem _) (rank _)
      U (fun i => measurable_pi_apply i) ind (fun i => (measurePreserving_eval (fun _ : Fin K => H) i).map_eq) ε he he'
    have t' := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ 2*(2:ℝ)^(-(K:ℝ)*p j.1*ε^2/6)) t
    apply le_trans t'
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh : (r:ℝ) ≤ p j.1 := by exact_mod_cast hr j.1
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hh)) (sq_nonneg ε)]
  obtain ⟨ω,hω⟩ := exists_avoiding μ (Finset.univ ×ˢ N) bad B (fun j _ => tail j) (by
    simpa [B,Finset.card_product] using budget)
  refine ⟨ω,?_⟩
  intro i x hx
  have h := hω (i,x) (Finset.mem_product.mpr ⟨Finset.mem_univ _,hx⟩)
  change ¬ ε * p i / D ≤ |testMean ω x (P i) - (p i : ℝ)/D| at h
  have g := (abs_lt.mp (lt_of_not_ge h)).2
  rw [add_mul,one_mul,add_div]
  linarith

private theorem gram_test {D : ℕ} (B : Register D) (x : RSPVector (Fin D)) :
    (pureDensity x.val * (Bᴴ*B)).trace.re = ‖toEuclideanCLM (n:=Fin D) (𝕜:=ℂ) B x.val‖^2 := by
  rw [trace_mul_cycle' (pureDensity x.val) Bᴴ B]
  change (B*(vecMulVec x.val.ofLp (star x.val.ofLp)*Bᴴ)).trace.re = _
  rw [← Matrix.mul_assoc,mul_vecMulVec,vecMulVec_mul,← star_mulVec,trace_vecMulVec]
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow]

theorem psd_upper_of_net {D : ℕ} {α t : ℝ} (hα : 0≤α) (hα' : α<1) (ht : 0≤t)
    (N : Finset (RSPVector (Fin D)))
    (cover : ∀ x : RSPVector (Fin D),∃ y ∈ N,‖x.val-y.val‖≤α)
    {Z : Register D} (hz : Z.PosSemidef)
    (test : ∀ y ∈ N,(pureDensity y.val * Z).trace.re ≤ t) :
    Z ≤ ((Real.sqrt t/(1-α):ℝ):ℂ)^2 • 1 := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz.nonneg
  let T := toEuclideanCLM (n:=Fin D) (𝕜:=ℂ) B
  have op : ‖T‖ ≤ Real.sqrt t + ‖T‖*α := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    obtain ⟨y,hy,hd⟩ := cover ⟨x,hx⟩
    have hh := test y hy
    change (pureDensity y.val*(Bᴴ*B)).trace.re ≤ t at hh
    rw [gram_test] at hh
    have hn : ‖T y.val‖ ≤ Real.sqrt t := by
      change ‖toEuclideanCLM (n:=Fin D) (𝕜:=ℂ) B y.val‖ ≤ _
      nlinarith [Real.sq_sqrt ht,Real.sqrt_nonneg t,norm_nonneg (toEuclideanCLM (n:=Fin D) (𝕜:=ℂ) B y.val)]
    calc
      ‖T x‖ ≤ ‖T y.val‖ + ‖T (x-y.val)‖ := by
        rw [map_sub]; exact norm_le_norm_add_norm_sub' ..
      _ ≤ _ := add_le_add hn ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg T)))
  have hb : ‖B‖ ≤ Real.sqrt t/(1-α) := by
    change ‖T‖ ≤ _
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hh := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a:=B)
  apply hh.trans
  have h2 := pow_le_pow_left₀ (norm_nonneg B) hb 2
  rw [Algebra.algebraMap_eq_smul_one,← Complex.ofReal_pow]
  exact smul_le_smul_of_nonneg_right h2 (zero_le_one : (0:Register D) ≤ 1)

def scrambled {D K : ℕ} (U : Fin K → Gates D) (P : Register D) : Register D :=
  (K:ℝ)⁻¹ • ∑ k,(U k).valᴴ * P * (U k).val

private theorem test_scrambled {D K : ℕ} (U : Fin K → Gates D) (P : Register D) (x : RSPVector (Fin D)) :
    (pureDensity x.val*scrambled U P).trace.re = testMean U x P := by
  have eq k : (pureDensity x.val*((U k).valᴴ*P*(U k).val)).trace =
      ((U k).val*pureDensity x.val*(U k).valᴴ*P).trace := by
    rw [trace_mul_cycle']; simp only [Matrix.mul_assoc]
  simp [scrambled,Matrix.mul_smul,Matrix.mul_sum,trace_smul,trace_sum,Complex.re_sum,
    Complex.real_smul,eq,testMean,div_eq_inv_mul] <;> left <;> by_cases h : (K:ℝ)=0 <;> simp [h, mul_assoc]
/-
The packing argument generalizes Mathlib's Besicovitch.card_le_of_separated.
That proof is copyright 2021 Sébastien Gouëzel, Apache License 2.0.
-/

open Metric Set Module MeasureTheory
open scoped ENNReal Function

section SphereCover
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem unit_ball_packing {r : ℝ} (hr : 0 < r) (s : Finset E)
    (hs : ∀ x ∈ s, ‖x‖ ≤ 1) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) :
    (s.card : ℝ) ≤ (1 + 2/r)^finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let d := r/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hR : 0 < 1+d := by linarith
  have disj : Set.Pairwise (s : Set E) (Disjoint on fun c => ball c d) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    dsimp [d]
    linarith [hsep x hx y hy hxy]
  have sub : (⋃ x ∈ s, ball x d) ⊆ ball (0:E) (1+d) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hs x hx]
  have vol := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset disj fun c _ => measurableSet_ball] at vol
  simp only [μ.addHaar_ball_of_pos _ hd, μ.addHaar_ball_of_pos _ hR,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at vol
  have cut := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0:E) zero_lt_one).ne'
    measure_ball_lt_top.ne).1 vol
  have realcut := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) cut
  have h : (s.card : ℝ) * d^finrank ℝ E ≤ (1+d)^finrank ℝ E := by
    simpa [ENNReal.toReal_mul, hd.le] using realcut
  have eq : 1 + 2/r = (1+d)/d := by dsimp [d]; field_simp; ring
  rw [eq, div_pow]
  exact (le_div_iff₀ (pow_pos hd _)).2 h

/-- Internal net, in the same norm and with the cardinality needed for the
ordered-pair union bound. Valid also in real dimension zero. -/
theorem unit_sphere_net {r : ℝ} (hr : 0 < r) :
    ∃ N : Finset E, (∀ z ∈ N, ‖z‖ = 1) ∧
      (∀ x : E, ‖x‖ = 1 → ∃ z ∈ N, ‖x-z‖ ≤ r) ∧
      (N.card : ℝ) ≤ (1 + 2/r)^finrank ℝ E := by
  classical
  let good (s : Finset E) := (∀ x ∈ s, ‖x‖ = 1) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y)
  let P (m : ℕ) := ∃ s : Finset E, good s ∧ s.card = m
  let b := ⌈(1+2/r)^finrank ℝ E⌉₊
  have bound (s : Finset E) (hs : good s) := unit_ball_packing hr s
    (fun x hx => (hs.1 x hx).le) hs.2
  have hb (s : Finset E) (hs : good s) : s.card ≤ b := by
    exact_mod_cast (bound s hs).trans (Nat.le_ceil _)
  have zero : P 0 := ⟨∅, by simp [good], by simp⟩
  obtain ⟨s, hs, hm⟩ := Nat.findGreatest_spec (Nat.zero_le b) zero
  refine ⟨s, hs.1, ?_, bound s hs⟩
  intro x hx
  by_contra! miss
  have hxout : x ∉ s := by intro h; simpa using (hr.trans (miss x h))
  have ins : good (insert x s) := by
    constructor
    · simpa using And.intro hx hs.1
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hus <;> rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact False.elim (huv rfl)
      · simpa [dist_eq_norm] using (miss v hvs).le
      · rw [dist_comm, dist_eq_norm]; exact (miss u hus).le
      · exact hs.2 u hus v hvs huv
  have := Nat.le_findGreatest (P := P) (hb _ ins) (show P (insert x s).card from ⟨_, ins, rfl⟩)
  rw [Finset.card_insert_of_notMem hxout, hm] at this
  omega

end SphereCover
open Module

/-- Finite-family Haar packing in operator order. One list of K gates controls
every projector, with a sample budget inversely proportional to minimum rank. -/
theorem simultaneous_projector_packing {D K r : ℕ} (hD : 0<D) (hK : 0<K)
    {I : Type} [Fintype I] (P : I → Register D) (p : I → ℕ)
    (hr : ∀ i,r ≤ p i) (hd : ∀ i,p i ≤ D)
    (herm : ∀ i,(P i).IsHermitian) (idem : ∀ i,P i*P i=P i) (rank : ∀ i,(P i).trace.re=p i)
    {α ε : ℝ} (ha : 0<α) (ha' : α<1) (he : 0<ε) (he' : ε≤1)
    (budget : (Fintype.card I : ℝ)*(1+2/α)^(2*D)*(2 * (2:ℝ)^(-(K:ℝ)*r*ε^2/6)) < 1) :
    ∃ U : Fin K → Gates D, ∀ i, scrambled U (P i) ≤
      ((((1+ε)*p i/D/(1-α)^2):ℝ):ℂ) • 1 := by
  classical
  obtain ⟨S,hS,hcover,hcount⟩ := unit_sphere_net (E:=EuclideanSpace ℂ (Fin D)) ha
  let f (z : S) : RSPVector (Fin D) := ⟨z.val,hS z.val z.property⟩
  let N := Finset.univ.image f
  have count : (N.card : ℝ) ≤ (1+2/α)^(2*D) := by
    rw [finrank_real_of_complex,finrank_euclideanSpace_fin] at hcount
    have h : N.card ≤ S.card := by simpa [N] using Finset.card_image_le (f:=f) (s:=Finset.univ)
    exact le_trans (by exact_mod_cast h) hcount
  obtain ⟨U,ok⟩ := simultaneous_projector_tests hD hK P p hr hd herm idem rank N he he'
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count (by positivity)) (by positivity)) budget)
  refine ⟨U,?_⟩
  intro i
  have hP : (P i).PosSemidef := by
    simpa only [(herm i).eq,idem i] using posSemidef_conjTranspose_mul_self (P i)
  have hz : (scrambled U (P i)).PosSemidef := (posSemidef_sum _ (fun k _ =>
    hP.conjTranspose_mul_mul_same (U k).val)).smul (show 0≤(K:ℝ)⁻¹ by positivity)
  have ht : 0≤(1+ε)*p i/D := by positivity
  have h := psd_upper_of_net ha.le ha' ht N (fun x => by
    obtain ⟨z,hz,near⟩ := hcover x.val x.property
    exact ⟨f ⟨z,hz⟩,Finset.mem_image_of_mem f (Finset.mem_univ _),near⟩) hz
    (fun x hx => (test_scrambled U (P i) x).trans_le (ok i x hx))
  simpa only [← Complex.ofReal_pow,div_pow,Real.sq_sqrt ht] using h


end EntangledPreparation
end

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace EntangledPreparation

private lemma tail_sum (L : ℕ → ℝ) (i d : ℕ) :
    (∑ k ∈ Finset.range d, if i≤k then L k-L (k+1) else 0) =
      if i<d then L i-L d else 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,ih]
    rcases lt_trichotomy i d with h|h|h
    · simp only [if_pos h,if_pos h.le,if_pos (Nat.lt_succ_of_lt h)]; ring
    · subst i; simp
    · simp [Nat.not_lt.mpr h.le,not_le.mpr h,show ¬i<d+1 by omega]

private lemma rank_sum (L : ℕ → ℝ) (d : ℕ) :
    (∑ k ∈ Finset.range d,(L k-L (k+1))*((k:ℝ)+1)) =
      (∑ k ∈ Finset.range d,L k) - d*L d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]; push_cast; ring

private lemma conj_mono {D : ℕ} (U : Gates D) {A B : Register D} (h : A≤B) :
    Unitary.conjStarAlgAut ℂ _ U A ≤ Unitary.conjStarAlgAut ℂ _ U B := by
  rw [Matrix.le_iff,← map_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same U.val

/-- A capped matrix is dominated by a positive sum of at most D projectors
of rank ≥ r. Enlarging the ranks costs at most (r−1)τ in total weighted rank. -/
theorem spectral_projector_envelope {D r : ℕ} (hD : 0<D) (hr : 0<r) (hrD : r≤D)
    {A : Register D} (hA : A.PosSemidef) {τ : ℝ} (cap : A ≤ (τ:ℂ) • 1) :
    ∃ (P : Fin D → Register D) (w : Fin D → ℝ), (∀ k,0≤w k) ∧
    (∀ k,(P k).IsHermitian ∧ P k*P k=P k ∧ (P k).trace.re = (max (k.val+1) r : ℕ)) ∧
    A ≤ ∑ k,(w k:ℂ) • P k ∧
    (∑ k,w k*(max (k.val+1) r : ℕ)) ≤ A.trace.re + ((r:ℝ)-1)*τ := by
  classical
  let H := hA.1
  let e0 : Fin (Fintype.card (Fin D)) ≃ Fin D := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e : Fin D ≃ Fin D := e0.symm.trans (finCongr (Fintype.card_fin D))
  let L (k : ℕ) := if h : k<D then H.eigenvalues₀ ⟨k,by simpa using h⟩ else 0
  have eig i : L (e i).val = H.eigenvalues i := by
    simp only [L,dif_pos (e i).isLt]; rfl
  have L0 (k : ℕ) : 0≤L k := by
    by_cases h : k<D
    · let j : Fin D := ⟨k,h⟩
      simpa only [← eig,e.apply_symm_apply,j] using hA.eigenvalues_nonneg (e.symm j)
    · simp [L,h]
  have anti (k : Fin D) : L (k.val+1) ≤ L k.val := by
    by_cases h : k.val+1<D
    · simp only [L,dif_pos h,dif_pos k.isLt]
      apply H.eigenvalues₀_antitone
      exact Nat.le_succ _
    · simpa only [L,dif_neg h] using (L0 k.val)
  let w (k : Fin D) := L k.val-L (k.val+1)
  have w0 k : 0≤w k := sub_nonneg.mpr (anti k)
  have endL : L D=0 := by simp [L]
  let U := H.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ _ U
  let mask (k i : Fin D) : ℂ := if (e i).val < max (k.val+1) r then 1 else 0
  let B k := diagonal (mask k)
  let P k := T (B k)
  have card (l : ℕ) (hl : l≤D) :
      (∑ i : Fin D, if (e i).val < l then (1:ℝ) else 0) = l := by
    rw [e.sum_comp (fun j => if j.val<l then (1:ℝ) else 0),
      Fin.sum_univ_eq_sum_range (fun j => if j<l then (1:ℝ) else 0),Finset.sum_boole]
    have hf : (Finset.range D).filter (·<l) = Finset.range l := by ext; simp; omega
    simp [hf]
  refine ⟨P,w,w0,?_,?_,?_⟩
  · intro k
    have self : star (B k)=B k := by
      ext i j; by_cases h : i=j <;> simp [B,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Matrix.diagonal_apply,mask,h,eq_comm,apply_ite]
    have proj : B k*B k=B k := by
      rw [show B k=diagonal (mask k) from rfl,diagonal_mul_diagonal]
      congr 1; funext i; by_cases h : (e i).val < max (k.val+1) r <;> simp [mask,h]
    refine ⟨show star (T (B k)) = T (B k) by rw [← map_star,self],by change T (B k)*T (B k)=_; rw [← map_mul,proj],?_⟩
    simpa [P,T,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,B,trace_diagonal,
      Complex.re_sum,mask,apply_ite] using card (max (k.val+1) r) (max_le (by omega) hrD)
  · rw [H.spectral_theorem]
    change T _ ≤ ∑ k,(w k:ℂ) • T (B k)
    simp_rw [← map_smul,← map_sum]
    apply conj_mono
    have diag : (∑ k,(w k:ℂ) • B k) = diagonal (fun i => ∑ k,(w k:ℂ)*mask k i) := by
      ext i j; by_cases h : i=j <;> simp [B,Matrix.sum_apply,Matrix.diagonal_apply,h]
    rw [diag,Matrix.le_iff,diagonal_sub,posSemidef_diagonal_iff]
    intro i
    rw [sub_nonneg]
    change (H.eigenvalues i:ℂ) ≤ _
    rw [← eig]
    have tel := tail_sum L (e i).val D
    rw [if_pos (e i).isLt,endL,sub_zero,← Fin.sum_univ_eq_sum_range] at tel
    calc
      (L (e i).val:ℂ) = ∑ k : Fin D, if (e i).val ≤ k.val then (w k:ℂ) else 0 := by
        have hh := congrArg Complex.ofReal tel.symm
        simpa only [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero,w] using hh
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        have hn : (0:ℂ)≤w k := by exact_mod_cast w0 k
        dsimp only [mask]; split_ifs <;> simp_all only [mul_one,mul_zero,le_refl] <;> omega
  · have tr : (∑ k ∈ Finset.range D,L k) = A.trace.re := by
      rw [← Fin.sum_univ_eq_sum_range,← e.sum_comp (fun j => L j.val)]
      simpa [eig,Complex.re_sum] using congrArg Complex.re H.trace_eq_sum_eigenvalues.symm
    have top : L 0 ≤ τ := by
      have h := conj_mono (star U) cap
      rw [H.conjStarAlgAut_star_eigenvectorUnitary,map_smul,map_one] at h
      let i := e.symm ⟨0,hD⟩
      have t := (Matrix.le_iff.mp h).diag_nonneg (i:=i)
      simpa [Matrix.sub_apply,← eig,i,sub_nonneg] using (Complex.nonneg_iff.mp t).1
    have tot := tail_sum L 0 D
    simp only [Nat.zero_le,if_true,if_pos hD,endL,sub_zero,← Fin.sum_univ_eq_sum_range] at tot
    have wt := rank_sum L D
    rw [endL,mul_zero,sub_zero,tr,← Fin.sum_univ_eq_sum_range] at wt
    calc
      _ ≤ ∑ k : Fin D,w k*((k.val:ℝ)+1)+∑ k,w k*((r:ℝ)-1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro k _
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (w0 k)
        rw [Nat.cast_max,Nat.cast_add,Nat.cast_one,max_le_iff]
        constructor <;> push_cast <;> linarith [show (1:ℝ)≤r by exact_mod_cast hr, (Nat.cast_nonneg k.val : (0:ℝ) ≤ k.val)]
      _ ≤ _ := by
        rw [← Finset.sum_mul,show (∑ k,w k*((k.val:ℝ)+1)) = A.trace.re from wt,
          show (∑ k,w k)=L 0 from tot]
        nlinarith [mul_nonneg (sub_nonneg.mpr top) (show 0≤(r:ℝ)-1 by linarith [show (1:ℝ)≤r by exact_mod_cast hr])]

private theorem scrambled_mono {D K : ℕ} (U : Fin K → Gates D) {A B : Register D} (h : A≤B) :
    scrambled U A ≤ scrambled U B := by
  apply smul_le_smul_of_nonneg_left _ (by positivity : 0≤(K:ℝ)⁻¹)
  apply Finset.sum_le_sum
  intro k _
  rw [Matrix.le_iff]
  simpa only [Matrix.mul_sub,Matrix.sub_mul] using (Matrix.le_iff.mp h).conjTranspose_mul_mul_same (U k).val

private theorem scrambled_sum {D K : ℕ} {J : Type} [Fintype J] (U : Fin K → Gates D)
    (w : J → ℝ) (P : J → Register D) :
    scrambled U (∑ j,(w j:ℂ) • P j) = ∑ j,(w j:ℂ) • scrambled U (P j) := by
  unfold scrambled
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.smul_sum,smul_comm]

/-- One common unitary ensemble packs arbitrary capped subnormalized states.
All words may have different spectra and eigenbases. -/
theorem simultaneous_capped_packing {D K r : ℕ} (hD : 0<D) (hK : 0<K) (hr : 0<r) (hrD : r≤D)
    {I : Type} [Fintype I] (A : I → Register D) {τ : ℝ}
    (pos : ∀ i,(A i).PosSemidef) (cap : ∀ i,A i ≤ (τ:ℂ) • 1) (tr : ∀ i,(A i).trace.re ≤ 1)
    {α ε : ℝ} (ha : 0<α) (ha' : α<1) (he : 0<ε) (he' : ε≤1)
    (budget : (Fintype.card I : ℝ)*D*(1+2/α)^(2*D)*(2 * (2:ℝ)^(-(K:ℝ)*r*ε^2/6)) < 1) :
    ∃ U : Fin K → Gates D, ∀ i, scrambled U (A i) ≤
      (((1+ε)/D/(1-α)^2 * (1+((r:ℝ)-1)*τ) : ℝ):ℂ) • 1 := by
  classical
  choose P w hw hp dom cost using fun i => spectral_projector_envelope hD hr hrD (pos i) (cap i)
  let p (j : I × Fin D) := max (j.2.val+1) r
  obtain ⟨U,pack⟩ := simultaneous_projector_packing (I:=I × Fin D) (r:=r) hD hK
    (fun j => P j.1 j.2) p (fun _ => le_max_right ..) (fun j => max_le (by have := j.2.isLt; omega) hrD)
    (fun j => (hp j.1 j.2).1) (fun j => (hp j.1 j.2).2.1) (fun j => (hp j.1 j.2).2.2)
    ha ha' he he' (by simpa using budget)
  refine ⟨U,?_⟩
  intro i
  let c := (1+ε)/D/(1-α)^2
  have c0 : 0≤c := by dsimp [c]; positivity
  have cost' : (∑ k,w i k*p (i,k)) ≤ 1+((r:ℝ)-1)*τ :=
    (cost i).trans (add_le_add_left (tr i) _)
  apply (scrambled_mono U (dom i)).trans
  rw [scrambled_sum]
  calc
    _ ≤ ∑ k : Fin D,(w i k:ℂ) • ((((1+ε)*p (i,k)/D/(1-α)^2:ℝ):ℂ) • (1:Register D)) := by
      apply Finset.sum_le_sum; intro k _
      rw [Matrix.le_iff,← smul_sub]
      exact (Matrix.le_iff.mp (pack (i,k))).smul (show (0:ℂ)≤w i k by exact_mod_cast hw i k)
    _ = ((c*(∑ k,w i k*p (i,k)):ℝ):ℂ) • 1 := by
      simp only [smul_smul,← Finset.sum_smul,← Complex.ofReal_mul,← Complex.ofReal_sum]
      congr 2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; dsimp only [c]; ring
    _ ≤ _ := by
      rw [Matrix.le_iff,← sub_smul,← Complex.ofReal_sub]
      exact (Matrix.PosSemidef.one).smul (show (0:ℂ) ≤ ((c*(1+((r:ℝ)-1)*τ)-c*∑ k,w i k*p (i,k):ℝ) : ℂ) by
        exact_mod_cast sub_nonneg.mpr (mul_le_mul_of_nonneg_left cost' c0))
/-- Concrete integer sample count; its dependence on the net size is logarithmic. -/
theorem packing_sample_budget {M ε : ℝ} (hM : 1≤M) {r : ℕ} (hr : 0<r) (he : 0<ε) :
    ∃ K : ℕ, 0<K ∧ (K:ℝ) < 1+6*(2+Real.logb 2 M)/(r*ε^2) ∧
      M*(2*(2:ℝ)^(-(K:ℝ)*r*ε^2/6)) < 1 := by
  let x := 6*(2+Real.logb 2 M)/(r*ε^2)
  let K := ⌈x⌉₊
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hM
  have hx : 0<x := by dsimp [x]; positivity
  have hk : x ≤ (K:ℝ) := Nat.le_ceil _
  refine ⟨K,by exact_mod_cast hx.trans_le hk,by linarith [Nat.ceil_lt_add_one hx.le],?_⟩
  have a := (div_le_iff₀ (by positivity : 0<(r:ℝ)*ε^2)).mp hk
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show -(K:ℝ)*r*ε^2/6 ≤ -(2+Real.logb 2 M) by linarith [a])
  rw [Real.rpow_neg (by norm_num),Real.rpow_add (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0<M)] at hpow
  norm_num at hpow
  have hh := mul_le_mul_of_nonneg_left hpow (show 0≤M*2 by linarith)
  have eq : M*2*(M⁻¹*(1/4)) = 1/2 := by field_simp [show M ≠ 0 by linarith]; ring
  rw [eq] at hh
  simp only [neg_mul,mul_assoc] at hh ⊢
  linarith
/-- Padding the prefix ranks costs at most η in trace. The dimension-to-rank
ratio in the sample count grows only as Dτ/η when this exceeds one. -/
theorem choose_packing_rank {D : ℕ} (hD : 0<D) {τ η : ℝ} (ht : 0<τ) (he : 0<η) :
    ∃ r : ℕ, 0<r ∧ r≤D ∧ ((r:ℝ)-1)*τ ≤ η ∧ (D:ℝ)/r ≤ max 1 (D*τ/η) := by
  let k := ⌊η/τ⌋₊
  let r := min D (k+1)
  have hr : 0<r := lt_min hD (Nat.zero_lt_succ _)
  have rd : r≤D := min_le_left .. 
  have rk : r≤k+1 := min_le_right ..
  have hlow : (k:ℝ) ≤ η/τ := Nat.floor_le (by positivity)
  have hhigh : η/τ < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have rle : (r:ℝ)≤k+1 := by exact_mod_cast rk
  refine ⟨r,hr,rd,?_,?_⟩
  · apply (le_div_iff₀ ht).mp; linarith
  · by_cases h : D ≤ k+1
    · simpa [r,min_eq_left h,div_self (show (D:ℝ) ≠ 0 by positivity)] using
        (le_max_left (1:ℝ) (D*τ/η))
    · have re : r=k+1 := min_eq_right (by omega)
      have hb : η ≤ (r:ℝ)*τ := by
        rw [re,Nat.cast_add,Nat.cast_one]; exact ((div_lt_iff₀ ht).mp hhigh).le
      apply le_trans _ (le_max_right 1 _)
      apply (div_le_div_iff₀ (by positivity : 0<(r:ℝ)) he).mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg D : (0:ℝ)≤D) (sub_nonneg.mpr hb)]
/-- Finite-block packing with an explicit message count and a freely chosen
trace slack η. The same decoder gates apply to all members of the family. -/
theorem finite_block_unitary_packing {D : ℕ} (hD : 0<D) {I : Type} [Fintype I] [Nonempty I]
    (A : I → Register D) {τ η α ε : ℝ} (ht : 0<τ) (hη : 0<η)
    (ha : 0<α) (ha' : α<1) (he : 0<ε) (he' : ε≤1)
    (pos : ∀ i,(A i).PosSemidef) (cap : ∀ i,A i ≤ (τ:ℂ) • 1) (tr : ∀ i,(A i).trace.re ≤ 1) :
    let M := (Fintype.card I : ℝ)*D*(1+2/α)^(2*D)
    ∃ r K : ℕ, 0<r ∧ r≤D ∧ (D:ℝ)/r ≤ max 1 (D*τ/η) ∧ 0<K ∧
      (K:ℝ) < 1+6*(2+Real.logb 2 M)/(r*ε^2) ∧ ∃ U : Fin K → Gates D, ∀ i,
      scrambled U (A i) ≤ (((1+ε)/D/(1-α)^2*(1+η):ℝ):ℂ) • 1 := by
  intro M
  obtain ⟨r,hr,hrD,slack,ratio⟩ := choose_packing_rank hD ht hη
  have hM : 1≤M := by
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · exact_mod_cast Fintype.card_pos (α:=I)
      · exact_mod_cast hD
    · apply one_le_pow₀; linarith [show 0≤2/α by positivity]
  obtain ⟨K,hK,bound,hbudget⟩ := packing_sample_budget hM hr he
  obtain ⟨U,hu⟩ := simultaneous_capped_packing hD hK hr hrD A pos cap tr ha ha' he he' hbudget
  refine ⟨r,K,hr,hrD,ratio,hK,bound,U,fun i => (hu i).trans ?_⟩
  rw [Matrix.le_iff,← sub_smul,← Complex.ofReal_sub]
  apply Matrix.PosSemidef.one.smul
  exact_mod_cast sub_nonneg.mpr (mul_le_mul_of_nonneg_left (add_le_add_right slack 1)
    (show 0≤(1+ε)/D/(1-α)^2 by positivity))




end EntangledPreparation
end
end

section

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakenext100.P54
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace EntangledPreparation
open Filter Topology
private lemma tilt {X : Type} [Fintype X] (p a : X → ℝ) (ht : ∑ i, p i = 1) {b : ℝ}
    (hb : ∑ i, p i * a i < b) :
    ∃ s : ℝ, 0 < s ∧ (∑ i, p i * Real.exp (s*(a i-b))) < 1 := by
  let F (s : ℝ) := ∑ i, p i * Real.exp (s*(a i-b))
  have hD : HasDerivAt F (∑ i, p i * (a i-b)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (a i-b)).exp).const_mul (p i))
  have hneg : ∑ i, p i * (a i-b) < 0 := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib,← Finset.sum_mul,ht,one_mul]; linarith
  obtain ⟨s,hs,h⟩ := (Filter.Eventually.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)
    (hD.tendsto_slope_zero_right.eventually_lt_const hneg)).exists
  have h0 : F 0 = 1 := by simp [F,ht]
  simp only [zero_add,smul_eq_mul,h0] at h
  exact ⟨s,hs,by change F s < 1; nlinarith [inv_pos.mpr hs]⟩


private theorem pure_marginal_density {I O : Type} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (x : RSPVector (I × O)) : IsDensityMatrix (traceLeft (pureDensity x.val)) := by
  let A := pureDensity x.val
  have hA : A.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have tr : A.trace = 1 := by
    have h : ‖x.val‖^2=1 := by rw [x.property,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h
    simp [A,pureDensity,Matrix.trace,Matrix.diag,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    exact_mod_cast h
  have eq : traceLeft (pureDensity x.val) = ∑ j : I,A.submatrix (Prod.mk j) (Prod.mk j) := by
    ext k l; simp [A,traceLeft,Matrix.sum_apply,submatrix_apply]
  constructor
  · rw [eq]; exact posSemidef_sum _ (fun j _ => hA.submatrix _)
  · change (∑ k, ∑ j, A (j,k) (j,k)) = 1
    rw [Finset.sum_comm,← Fintype.sum_prod_type (fun z : I × O => A z z)]
    exact tr

theorem bob_density {m a b : ℕ} (E : BipartiteEnsemble m a b) (i : Fin m) :
    IsDensityMatrix (bobStates E i) := pure_marginal_density (E.state i)

def bobMean {m a b : ℕ} (E : BipartiteEnsemble m a b) := ∑ i,(E.prob i : ℂ) • bobStates E i

theorem bobMean_density {m a b : ℕ} (E : BipartiteEnsemble m a b) : IsDensityMatrix (bobMean E) := by
  refine ⟨posSemidef_sum _ (fun i _ => (bob_density E i).1.smul (show 0 ≤ (E.prob i : ℂ) by exact_mod_cast E.nonneg i)),?_⟩
  simp [bobMean,trace_sum,trace_smul,(bob_density E _).2,← Complex.ofReal_sum,E.total]

private lemma spectrum_total {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : IsDensityMatrix A) :
    ∑ j,h.1.1.eigenvalues j = 1 := by
  simpa [Complex.re_sum] using congrArg Complex.re (h.1.1.trace_eq_sum_eigenvalues.symm.trans h.2)

private lemma spectral_entropy {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : IsDensityMatrix A) :
    vnEntropy A * Real.log 2 = -(∑ j,h.1.1.eigenvalues j * Real.log (h.1.1.eigenvalues j)) := by
  let e := h.1.1.eigenvalues
  rw [vnEntropy,h.1.1.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,trace_mul_cycle,
      Unitary.coe_star_mul_self,one_mul,trace_diagonal]
  change -(∑ i, ((e i * Real.logb 2 (e i) : ℝ) : ℂ)).re * _ = _
  simp only [Complex.re_sum,Complex.ofReal_re,Real.logb,← mul_div_assoc,← Finset.sum_div,
      neg_mul,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  rfl

def conditionalEigen {m a b : ℕ} (E : BipartiteEnsemble m a b) (i : Fin m) :=
  (bob_density E i).1.1.eigenvalues

def meanEigen {m a b : ℕ} (E : BipartiteEnsemble m a b) := (bobMean_density E).1.1.eigenvalues

/-- Conditional spectral truncation: the mean mass above the product eigenvalue cap
decays exponentially, allowing repeated and zero eigenvalues and zero-probability inputs. -/
theorem conditional_spectral_tail {m a d : ℕ} (E : BipartiteEnsemble m a d) {b : ℝ}
    (hb : b < (bobAverageEntropy E-bobHolevo E)*Real.log 2) :
    ∃ r : ℝ,0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ,
      (∑ x,wordProb E.prob n x * ∑ y : Fin n → Fin d,
        let v := ∏ t,conditionalEigen E (x t) (y t)
        if Real.exp (-(n*b)) < v then v else 0) ≤ r^n := by
  let e := conditionalEigen E
  let q (z : Fin m × Fin d) := E.prob z.1 * e z.1 z.2
  let u (z : Fin m × Fin d) := Real.log (e z.1 z.2)
  have en i j : 0 ≤ e i j := (bob_density E i).1.eigenvalues_nonneg j
  have et i : ∑ j,e i j = 1 := spectrum_total (bob_density E i)
  have total : ∑ z,q z = 1 := by simp [Fintype.sum_prod_type,q,← Finset.mul_sum,et,E.total]
  have mean : ∑ z,q z*u z < -b := by
    have entropy i : ∑ j,e i j * Real.log (e i j) = -(vnEntropy (bobStates E i)*Real.log 2) :=
      by simpa only [e,conditionalEigen,neg_neg] using congrArg Neg.neg (spectral_entropy (bob_density E i)).symm
    simp only [Fintype.sum_prod_type,q,u,mul_assoc,← Finset.mul_sum,entropy,mul_neg,Finset.sum_neg_distrib]
    simp only [← mul_assoc,← Finset.sum_mul]
    simp only [bobHolevo,sub_sub_cancel] at hb
    linarith
  obtain ⟨s,hs,hr⟩ := tilt q u total mean
  let f i j := q (i,j) * Real.exp (s*(u (i,j)- -b))
  have fn i j : 0 ≤ f i j := mul_nonneg (mul_nonneg (E.nonneg _) (en _ _)) (Real.exp_pos _).le
  refine ⟨∑ i,∑ j,f i j,Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => fn i j)),
    by simpa [Fintype.sum_prod_type,f] using hr,?_⟩
  intro n
  let C (x : Fin n → Fin m) (y : Fin n → Fin d) := ∏ t,e (x t) (y t)
  have point (x : Fin n → Fin m) (y : Fin n → Fin d) :
      wordProb E.prob n x * (if Real.exp (-(n*b)) < C x y then C x y else 0) ≤ ∏ t,f (x t) (y t) := by
    split
    · rename_i h
      have cy : 0 < C x y := (Real.exp_pos _).trans h
      have hi t : e (x t) (y t) ≠ 0 := Finset.prod_ne_zero_iff.mp cy.ne' t (Finset.mem_univ _)
      have hlog := (Real.lt_log_iff_exp_lt cy).mpr h
      have eq : (∏ t,f (x t) (y t)) = wordProb E.prob n x * C x y * Real.exp (s*(Real.log (C x y)+n*b)) := by
        simp [f,q,u,C,wordProb,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,
          Finset.sum_add_distrib,Real.log_prod (fun t _ => hi t)]
      rw [eq]
      exact le_mul_of_one_le_right (mul_nonneg (Finset.prod_nonneg (fun t _ => E.nonneg _)) cy.le)
        (Real.one_le_exp (mul_nonneg hs.le (by linarith)))
    · simpa using Finset.prod_nonneg (fun t _ => fn (x t) (y t))
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => Finset.sum_le_sum (s:=Finset.univ) (fun y _ => point x y))
  simp only [← Finset.mul_sum] at h
  have inner (x : Fin n → Fin m) : (∑ y : Fin n → Fin d,∏ t,f (x t) (y t)) = ∏ t,∑ j,f (x t) j := (Fintype.prod_sum _).symm
  simp_rw [inner] at h
  simpa [← Fintype.prod_sum (fun (_ : Fin n) i => ∑ j,f i j),C,e] using h
theorem mean_spectral_cutoff {k a m : ℕ} (E : BipartiteEnsemble k a m)
    {b : ℝ} (hb : bobAverageEntropy E * Real.log 2 < b) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ, ∃ T : Finset (Fin n → Fin m),
      (T.card : ℝ) ≤ Real.exp (n*b) ∧ 1-r^n ≤ ∑ w ∈ T, wordProb (meanEigen E) n w := by
  classical
  let p := meanEigen E
  have hp i : 0 ≤ p i := (bobMean_density E).1.eigenvalues_nonneg i
  have ht : ∑ i,p i = 1 := spectrum_total (bobMean_density E)
  let a i := -Real.log (p i)
  have ent : (∑ i,p i*a i) = bobAverageEntropy E * Real.log 2 := by
    simpa only [a,p,meanEigen,bobAverageEntropy,bobMean,mul_neg,Finset.sum_neg_distrib] using (spectral_entropy (bobMean_density E)).symm
  obtain ⟨s,hs,hr⟩ := tilt p a ht (ent.trans_lt hb)
  let f i := p i * Real.exp (s*(a i-b))
  refine ⟨∑ i, f i,Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le),hr,?_⟩
  intro n
  let P := wordProb p n
  let S (w : Fin n → Fin m) := ∑ j, a (w j)
  let T := Finset.univ.filter (fun w => 0 < P w ∧ S w ≤ n*b)
  have hn (w) : 0 ≤ P w := Finset.prod_nonneg (fun j _ => hp (w j))
  have total : ∑ w, P w = 1 := by simp [P,wordProb,← Fintype.prod_sum,ht]
  have exactP (w) (h : 0 < P w) : P w = Real.exp (-S w) := by
    have hi (j) : p (w j) ≠ 0 := (Finset.prod_ne_zero_iff.mp h.ne') j (Finset.mem_univ j)
    simp only [S,a,Finset.sum_neg_distrib,neg_neg,← Real.log_prod (fun j _ => hi j)]
    exact (Real.exp_log h).symm
  have lower (w) (hw : w ∈ T) : Real.exp (-(n*b)) ≤ P w := by
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hw).2
    rw [exactP w h1]; exact Real.exp_le_exp.mpr (neg_le_neg h2)
  have cap := (Finset.sum_le_sum lower).trans (Finset.sum_le_univ_sum_of_nonneg (fun w => hn w))
  rw [total,Finset.sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv] at cap
  refine ⟨T,(div_le_iff₀ (Real.exp_pos _)).mp cap |>.trans_eq (one_mul _),?_⟩
  have tilted (w) : ∏ j, f (w j) = P w * Real.exp (s*(S w-n*b)) := by
    simp [f,P,wordProb,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,
      Finset.sum_sub_distrib,S]
  have bad (w) (hw : w ∈ Tᶜ) : P w ≤ ∏ j, f (w j) := by
    rw [tilted]
    by_cases hz : P w = 0
    · simp [hz]
    have hnb : n*b < S w := by simpa [T,(hn w).lt_of_ne (Ne.symm hz)] using hw
    exact le_mul_of_one_le_right (hn w) (Real.one_le_exp (by positivity : 0 ≤ s*(S w-n*b)))
  have tail := (Finset.sum_le_sum bad).trans (Finset.sum_le_univ_sum_of_nonneg
    (fun w => Finset.prod_nonneg (fun j _ => mul_nonneg (hp (w j)) (Real.exp_pos _).le)))
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin m) => f i)] at tail
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at tail
  have h := T.sum_add_sum_compl P
  change 1 - _ ≤ ∑ w ∈ T, P w
  linarith


private def blockTensor {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := fun x y => ∏ j,A j (x j) (y j)

private lemma block_mul {n d : ℕ} (A B : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    blockTensor (fun j => A j*B j) = blockTensor A * blockTensor B := by
  ext x y
  change (∏ j, ∑ k, A j (x j) k * B j k (y j)) =
    ∑ z : Fin n → Fin d, (∏ j, A j (x j) (z j)) * ∏ j, B j (z j) (y j)
  rw [Fintype.prod_sum]; simp [Finset.prod_mul_distrib]

private lemma block_star {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    blockTensor (fun j => (A j)ᴴ) = (blockTensor A)ᴴ := by
  ext; simp [blockTensor,Matrix.conjTranspose_apply]

private lemma block_diag {n d : ℕ} (e : Fin n → Fin d → ℂ) :
    blockTensor (fun j => diagonal (e j)) = diagonal (fun w => ∏ i, e i (w i)) := by
  classical
  ext x y
  change (∏ i, diagonal (e i) (x i) (y i)) = _
  by_cases h : x = y
  · subst y; simp
  · simp [Matrix.diagonal_apply,h,Fintype.prod_ite_zero,← funext_iff]

private lemma block_spectral {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (H : ∀ t,(A t).IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin n → Fin d) ℂ, blockTensor A =
    Unitary.conjStarAlgAut ℂ _ U (diagonal (fun w => ((∏ j,(H j).eigenvalues (w j) : ℝ) : ℂ))) := by
  let V t := (H t).eigenvectorUnitary.val
  have eq : ∀ t, V t * (V t)ᴴ = 1 := fun t => Unitary.coe_mul_star_self (H t).eigenvectorUnitary
  have iden : blockTensor (fun _ : Fin n => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
    have h := block_diag (fun (_ : Fin n) (_ : Fin d) => (1:ℂ))
    simpa using h
  have hun : blockTensor V * (blockTensor V)ᴴ = 1 := by
    rw [← block_star,← block_mul]; simpa only [eq] using iden
  let U : Matrix.unitaryGroup (Fin n → Fin d) ℂ := ⟨_,Matrix.mem_unitaryGroup_iff.mpr hun⟩
  refine ⟨U,?_⟩
  let D t := diagonal (fun i => ((H t).eigenvalues i : ℂ))
  have e : A = fun t => V t * D t * (V t)ᴴ := funext (fun t => (H t).spectral_theorem)
  calc
    blockTensor A = blockTensor (fun t => V t * D t * (V t)ᴴ) := congrArg blockTensor e
    _ = _ := by
      rw [block_mul,block_mul,block_star]
      simp [D,block_diag,U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]

/-- The receiver marginal of the mission's chosen purification factors in the
original ordering of Alice's and Bob's registers. -/
private theorem marginal_tensor {m a b n : ℕ} (E : BipartiteEnsemble m a b) (w : Fin n → Fin m) :
    traceLeft (pureDensity (bipWord E n w)) = blockTensor (fun t => bobStates E (w t)) := by
  ext x y
  change (∑ z : Fin n → Fin a,(∏ t,(E.state (w t)).val (z t,x t)) *
    star (∏ t,(E.state (w t)).val (z t,y t))) =
    ∏ t,∑ k : Fin a,(E.state (w t)).val (k,x t) * star ((E.state (w t)).val (k,y t))
  simp only [star_prod, Fintype.prod_sum,Finset.prod_mul_distrib]

private theorem mean_marginal_tensor {m a b n : ℕ} (E : BipartiteEnsemble m a b) :
    (∑ w,(wordProb E.prob n w : ℂ) • traceLeft (pureDensity (bipWord E n w))) =
      blockTensor (fun _ : Fin n => bobMean E) := by
  ext x y
  simp only [marginal_tensor,blockTensor,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    wordProb,Complex.ofReal_prod,bobMean,Fintype.prod_sum,Finset.prod_mul_distrib]

private theorem cutoff {O : Type} [Fintype O] [DecidableEq O] (U : Matrix.unitaryGroup O ℂ)
    (e : O → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let M := Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i => (e i : ℂ)))
    ∃ Q Z : Matrix O O ℂ, Q.IsHermitian ∧ Q*Q=Q ∧ Q+Z=1 ∧ Q*M*Qᴴ ≤ (t:ℂ) • 1 ∧
      (Z*M*Zᴴ).trace.re = ∑ i, if t < e i then e i else 0 := by
  classical
  let F := Unitary.conjStarAlgAut ℂ _ U
  let q i : ℂ := if e i ≤ t then 1 else 0
  let z i : ℂ := if t < e i then 1 else 0
  let B := diagonal (fun i => (e i : ℂ))
  let Q := diagonal q
  let Z := diagonal z
  have hs : Q+Z=1 := by
    ext i j; by_cases hij : i=j
    · subst j; by_cases he : e i ≤ t <;> simp_all [Q,Z,q,z,not_lt]
    · simp [Q,Z,Matrix.diagonal_apply,Matrix.one_apply,hij]
  have hQ : Qᴴ=Q := by ext i j; by_cases hij : i=j <;> simp [Q,q,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hij,eq_comm,apply_ite]
  have hZ : Zᴴ=Z := by ext i j; by_cases hij : i=j <;> simp [Z,z,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hij,eq_comm,apply_ite]
  have cap : Q*B*Q ≤ (t:ℂ) • 1 := by
    apply Matrix.le_iff.mpr
    have eq : (t:ℂ) • 1 - Q*B*Q = diagonal (fun i => (t:ℂ) - q i*(e i:ℂ)*q i) := by
      ext i j; by_cases hij : i=j <;> simp [Q,B,Matrix.diagonal_apply,Matrix.one_apply,diagonal_mul_diagonal,hij]
    rw [eq,posSemidef_diagonal_iff]
    intro i
    by_cases he : e i ≤ t <;> simp [q,he,sub_nonneg,ht]
    all_goals exact_mod_cast ‹_›
  have pos := (Matrix.le_iff.mp cap).mul_mul_conjTranspose_same U.val
  have hqq : Q*Q=Q := by
    ext i j; by_cases h : i=j
    · subst j; by_cases h : e i ≤ t <;> simp [Q,q,h,diagonal_mul_diagonal]
    · simp [Q,diagonal_mul_diagonal,Matrix.diagonal_apply,h]
  refine ⟨F Q,F Z,?_,by rw [← map_mul,hqq],by rw [← map_add,hs,map_one],?_,?_⟩
  · change star (F Q) = F Q
    rw [← map_star,Matrix.star_eq_conjTranspose,hQ]
  · change F Q * F B * star (F Q) ≤ _
    rw [← map_star,← map_mul,← map_mul,Matrix.star_eq_conjTranspose,hQ,Matrix.le_iff]
    have hu : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
    simpa [F,Matrix.star_eq_conjTranspose,hu,Unitary.conjStarAlgAut_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Unitary.coe_mul_star_self] using pos
  · change (F Z * F B * star (F Z)).trace.re = _
    rw [← map_star,← map_mul,← map_mul,Matrix.star_eq_conjTranspose,hZ]
    simp only [F,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul,
      Z,B,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : t < e i <;> simp [z,h]


/-- Conditional spectral cutoff as orthogonal projections on the actual receiver
register. The compressed marginal obeys the cap for every input word. -/
theorem conditional_block_projections {m a d : ℕ} (E : BipartiteEnsemble m a d) {b : ℝ}
    (hb : b < (bobAverageEntropy E-bobHolevo E)*Real.log 2) :
    ∃ r : ℝ,0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ,
    ∃ Q : (Fin n → Fin m) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
      (∀ w,(Q w).IsHermitian ∧ Q w * Q w = Q w ∧
        Q w * traceLeft (pureDensity (bipWord E n w)) * (Q w)ᴴ ≤ (Real.exp (-(n*b)) : ℂ) • 1) ∧
      (∑ w,wordProb E.prob n w * (((1-Q w)*traceLeft (pureDensity (bipWord E n w))*(1-Q w)ᴴ).trace.re)) ≤ r^n := by
  classical
  obtain ⟨r,hr,hr',ht⟩ := conditional_spectral_tail E hb
  refine ⟨r,hr,hr',?_⟩
  intro n
  let M w := traceLeft (pureDensity (bipWord E n w))
  let e (w : Fin n → Fin m) (y : Fin n → Fin d) := ∏ t,conditionalEigen E (w t) (y t)
  have spec (w : Fin n → Fin m) : ∃ U : Matrix.unitaryGroup (Fin n → Fin d) ℂ,
      M w = Unitary.conjStarAlgAut ℂ _ U (diagonal (fun y => (e w y : ℂ))) := by
    rw [show M w = _ from marginal_tensor E w]
    exact block_spectral _ (fun t => (bob_density E (w t)).1.1)
  choose U hu using spec
  have cut w := cutoff (U w) (e w) (Real.exp_pos (-(n*b))).le
  simp only [← hu] at cut
  choose Q Z hherm hid hsum hcap htrace using cut
  refine ⟨Q,fun w => ⟨hherm w,hid w,hcap w⟩,?_⟩
  have comp w : 1-Q w=Z w := by rw [← hsum w]; abel
  change (∑ w,wordProb E.prob n w * (((1-Q w)*M w*(1-Q w)ᴴ).trace.re)) ≤ _
  simp only [comp,htrace]
  exact (show (∑ w,wordProb E.prob n w * ∑ y,if Real.exp (-(n*b)) < e w y then e w y else 0) ≤ _ from ht n)

private def coordinateInclusion {O A : Type} [DecidableEq O] (e : A ↪ O) : Matrix O A ℂ :=
  fun i j => if i = e j then 1 else 0

private theorem inclusion_gram {O A : Type} [Fintype O] [DecidableEq O] [DecidableEq A] (e : A ↪ O) :
    (coordinateInclusion e)ᴴ * coordinateInclusion e = 1 := by
  ext i j; simp [coordinateInclusion,Matrix.mul_apply,Matrix.conjTranspose_apply,apply_ite,Matrix.one_apply,eq_comm]

/-- One isometry shared by every input word captures the average receiver mass at
the entropy rate. Its domain is the mission's physical register of dimension S. -/
theorem mean_block_compression {m a d : ℕ} (E : BipartiteEnsemble m a d) {b : ℝ}
    (hb : bobAverageEntropy E * Real.log 2 < b) :
    ∃ r : ℝ,0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ, ∃ S : ℕ,
      ∃ V : Matrix (Fin n → Fin d) (Fin S) ℂ, Vᴴ*V=1 ∧ (0<n → 0<S) ∧ (S:ℝ) ≤ Real.exp (n*b) ∧
      1-r^n ≤ ∑ w,wordProb E.prob n w * (Vᴴ*traceLeft (pureDensity (bipWord E n w))*V).trace.re := by
  classical
  obtain ⟨r,hr,hr',typ⟩ := mean_spectral_cutoff E hb
  refine ⟨r,hr,hr',?_⟩
  intro n
  obtain ⟨T,hcard,hmass⟩ := typ n
  obtain ⟨U,hu⟩ := block_spectral (fun _ : Fin n => bobMean E) (fun _ => (bobMean_density E).1.1)
  let e := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let J := coordinateInclusion e
  let V := U.val * J
  have un : U.valᴴ*U.val=1 := Unitary.coe_star_mul_self U
  have gram : Vᴴ*V=1 := by simp [V,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,un,J,inclusion_gram]
  have positive (hn : 0<n) : 0<T.card := by
    by_contra! h
    have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have := pow_lt_one₀ hr hr' hn.ne'
    simp [empty] at hmass
    linarith
  refine ⟨T.card,V,gram,positive,hcard,hmass.trans_eq ?_⟩
  let q := wordProb (meanEigen E) n
  symm
  calc
    _ = (Vᴴ*blockTensor (fun _ : Fin n => bobMean E)*V).trace.re := by
      rw [← mean_marginal_tensor E]
      simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum]
    _ = _ := by
      rw [hu]
      change ((U.val*J)ᴴ*(U.val*diagonal (fun i => (q i : ℂ))*U.valᴴ)*(U.val*J)).trace.re = _
      simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,un,Matrix.one_mul]
      have diag j : (Jᴴ*(diagonal (fun i => (q i : ℂ))*J)) j j = (q (e j):ℂ) := by
        simp [J,coordinateInclusion,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply,apply_ite,ite_mul,mul_ite]
      simp only [Matrix.trace,Matrix.diag_apply,diag,Complex.re_sum,Complex.ofReal_re]
      exact (T.equivFin.symm.sum_comp (fun j : T => q j.val)).trans (Finset.sum_coe_sort T q)

/-- A second, possibly noncommuting, compression preserves the conditional cap. -/
theorem cap_after_compression {O I : Type} [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    (V : Matrix O I ℂ) (hV : Vᴴ*V=1) {M : Matrix O O ℂ} {t : ℝ} (cap : M ≤ (t:ℂ) • 1) :
    Vᴴ*M*V ≤ (t:ℂ) • 1 := by
  apply Matrix.le_iff.mpr
  have h := (Matrix.le_iff.mp cap).conjTranspose_mul_mul_same V
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hV] using h


/-- A finite-block overlap bound for sequential orthogonal projections, without
any commutation hypothesis. The trace is the amplitude in a purification. -/
theorem successive_projection_overlap {O : Type} [Fintype O] [DecidableEq O]
    {M P Q : Matrix O O ℂ} (hM : IsDensityMatrix M)
    (hp : P.IsHermitian) (pp : P*P=P) (hq : Q.IsHermitian) (qq : Q*Q=Q) :
    1-3*((1-(P*M).trace.re)+(((1-Q)*M*(1-Q)ᴴ).trace.re)) ≤ ‖(P*Q*M).trace‖^2 := by
  let W := 1+1-P-Q
  have ws : Wᴴ=W := by simp [W,hp.eq,hq.eq]
  have non := (Complex.nonneg_iff.mp (hM.1.mul_mul_conjTranspose_same W).trace_nonneg).1
  rw [trace_mul_cycle,ws] at non
  have expand : W*W = 1+1+1+1-P-P-P-Q-Q-Q+P*Q+Q*P := by
    dsimp [W]; noncomm_ring [pp,qq]
  rw [expand] at non
  have rev : (Q*P*M).trace.re = (P*Q*M).trace.re := by
    have h := congrArg (fun X : Matrix O O ℂ => X.trace.re)
      (show (P*Q*M)ᴴ=M*Q*P by simp [hp.eq,hq.eq,hM.1.1.eq,Matrix.mul_assoc])
    simpa only [Matrix.trace_conjTranspose,RCLike.star_def,Complex.conj_re,
      trace_mul_cycle M Q P,trace_mul_cycle P M Q] using h.symm
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,trace_add,trace_sub,
    Complex.add_re,Complex.sub_re,hM.2,Complex.one_re,rev] at non
  have comp : (((1-Q)*M*(1-Q)ᴴ).trace.re) = 1-(Q*M).trace.re := by
    rw [trace_mul_cycle,show (1-Q)ᴴ=1-Q by simp [hq.eq],
      show (1-Q)*(1-Q)=1-Q by noncomm_ring [qq]]
    simp [Matrix.sub_mul,hM.2]
  rw [comp,Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_nonneg ((P*Q*M).trace.re-1),sq_nonneg ((P*Q*M).trace.im)]


private theorem wordNorm {m a b : ℕ} (E : BipartiteEnsemble m a b) (n : ℕ) (w : Fin n → Fin m) :
    ‖bipWord E n w‖=1 := by
  have each (t : Fin n) : ∑ z,‖(E.state (w t)).val z‖^2=1 := by
    rw [← EuclideanSpace.norm_sq_eq,show ‖(E.state (w t)).val‖=1 from (E.state (w t)).property,one_pow]
  let e : ((Fin n → Fin a) × (Fin n → Fin b)) ≃ (Fin n → Fin a × Fin b) := Equiv.arrowProdEquivProdArrow _ _ _ |>.symm
  have h : ‖bipWord E n w‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ x : (Fin n → Fin a) × (Fin n → Fin b),‖∏ t,(E.state (w t)).val (x.1 t,x.2 t)‖^2)=1
    rw [← e.symm.sum_comp]
    change (∑ z : Fin n → Fin a × Fin b, ‖∏ t,(E.state (w t)).val (z t)‖^2) = 1
    simp_rw [norm_prod,← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun t z => ‖(E.state (w t)).val z‖^2)]
    simp [each]
  nlinarith [norm_nonneg (bipWord E n w)]

/-- The two truncations jointly yield a common compression space, a uniform
spectral cap, and exponentially small mean overlap loss. Rates b and c are in nats. -/
theorem simultaneous_spectral_compression {m a d : ℕ} (E : BipartiteEnsemble m a d) {b c : ℝ}
    (hb : bobAverageEntropy E * Real.log 2 < b)
    (hc : c < (bobAverageEntropy E-bobHolevo E)*Real.log 2) :
    ∃ r s : ℝ,0 ≤ r ∧ r < 1 ∧ 0 ≤ s ∧ s < 1 ∧ ∀ n : ℕ,
    ∃ (S : ℕ) (V : Matrix (Fin n → Fin d) (Fin S) ℂ)
      (Q : (Fin n → Fin m) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
      let M w := traceLeft (pureDensity (bipWord E n w))
      Vᴴ*V=1 ∧ (0<n → 0<S) ∧ (S:ℝ) ≤ Real.exp (n*b) ∧
      (∀ w,(Q w).IsHermitian ∧ Q w*Q w=Q w ∧
        Vᴴ*(Q w*M w*(Q w)ᴴ)*V ≤ (Real.exp (-(n*c)) : ℂ) • 1) ∧
      1-3*(r^n+s^n) ≤ ∑ w,wordProb E.prob n w * ‖(V*Vᴴ*Q w*M w).trace‖^2 := by
  obtain ⟨r,r0,r1,mean⟩ := mean_block_compression E hb
  obtain ⟨s,s0,s1,cond⟩ := conditional_block_projections E hc
  refine ⟨r,s,r0,r1,s0,s1,?_⟩
  intro n
  obtain ⟨S,V,hV,hpos,hS,hm⟩ := mean n
  obtain ⟨Q,hQ,hd⟩ := cond n
  refine ⟨S,V,Q,hV,hpos,hS,fun w => ⟨(hQ w).1,(hQ w).2.1,cap_after_compression V hV (hQ w).2.2⟩,?_⟩
  let M w := traceLeft (pureDensity (bipWord E n w))
  let P := V*Vᴴ
  let p := wordProb E.prob n
  have hn w : 0 ≤ p w := Finset.prod_nonneg (fun t _ => E.nonneg _)
  have ht : ∑ w,p w=1 := by simp [p,wordProb,← Fintype.prod_sum,E.total]
  have hp : P.IsHermitian := by change (V*Vᴴ)ᴴ=V*Vᴴ; simp
  have pp : P*P=P := by simp only [P,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hV,Matrix.one_mul]
  let v w := (Vᴴ*M w*V).trace.re
  let z w := (((1-Q w)*M w*(1-Q w)ᴴ).trace.re)
  have bound w : 1-3*((1-v w)+z w) ≤ ‖(P*Q w*M w).trace‖^2 := by
    have H := successive_projection_overlap (pure_marginal_density ⟨bipWord E n w,wordNorm E n w⟩) hp pp (hQ w).1 (hQ w).2.1
    simpa only [P,v,z,M,← trace_mul_cycle Vᴴ (M w) V] using H
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => mul_le_mul_of_nonneg_left (bound w) (hn w))
  have eq w : p w * (1-3*((1-v w)+z w)) = p w-3*(p w-p w*v w+p w*z w) := by ring
  simp only [eq,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,ht] at H
  change 1-r^n ≤ ∑ w,p w*v w at hm
  change (∑ w,p w*z w) ≤ s^n at hd
  change 1-3*(r^n+s^n) ≤ ∑ w,p w*‖(P*Q w*M w).trace‖^2
  linarith
private def amplitudes {A B : Type} [Fintype A] [Fintype B] (x : EuclideanSpace ℂ (A × B)) :
    Matrix B A ℂ := fun j i => x (i,j)

private theorem amplitude_marginal {A B : Type} [Fintype A] [Fintype B]
    (x : EuclideanSpace ℂ (A × B)) :
    traceLeft (pureDensity x) = amplitudes x * (amplitudes x)ᴴ := by
  ext i j
  rfl

private theorem pure_pair {O : Type} [Fintype O] (x y : EuclideanSpace ℂ O) :
    (pureDensity x*pureDensity y).trace.re = ‖∑ k,star (x k) * y k‖^2 := by
  let z := ∑ k,star (x k) * y k
  have h : (pureDensity x*pureDensity y).trace = star z * z := by
    simp only [pureDensity,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,
      z,star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change x j * star (x i) * (y i * star (y j)) = _
    ring
  rw [h,Complex.sq_norm]
  change (star z * z).re = Complex.normSq z
  change ((starRingEnd ℂ) z * z).re = _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]

private theorem trace_amplitude {A B : Type} [Fintype A] [Fintype B]
    (x : EuclideanSpace ℂ (A × B)) (L : Matrix B B ℂ) :
    let y : EuclideanSpace ℂ (A × B) := WithLp.toLp 2 (fun z => (L*amplitudes x) z.2 z.1)
    (pureDensity x*pureDensity y).trace.re = ‖(L*traceLeft (pureDensity x)).trace‖^2 := by
  intro y
  rw [pure_pair,amplitude_marginal,← Matrix.mul_assoc,trace_mul_cycle]
  congr 2
  change (∑ k : A × B,star (x k) * (L * amplitudes x) k.2 k.1) =
    ((amplitudes x)ᴴ * L * amplitudes x).trace
  rw [Matrix.mul_assoc]
  simp only [Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,amplitudes]

private theorem compressed_trace_le {O I : Type} [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I]
    {M : Matrix O O ℂ} (hM : M.PosSemidef) (V : Matrix O I ℂ) (hV : Vᴴ*V=1) :
    (Vᴴ*M*V).trace.re ≤ M.trace.re := by
  let P := V*Vᴴ
  have hp : Pᴴ=P := by simp [P]
  have pp : P*P=P := by simp only [P,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hV,Matrix.one_mul]
  have h := (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same (1-P)).trace_nonneg).1
  rw [trace_mul_cycle,show (1-P)ᴴ=1-P by simp [hp],show (1-P)*(1-P)=1-P by noncomm_ring [pp]] at h
  simpa only [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,P,← trace_mul_cycle Vᴴ M V,sub_nonneg] using h

private theorem projected_trace_le {O : Type} [Fintype O] [DecidableEq O]
    {M Q : Matrix O O ℂ} (hM : M.PosSemidef) (hq : Q.IsHermitian) (qq : Q*Q=Q) :
    (Q*M*Qᴴ).trace.re ≤ M.trace.re := by
  have h := (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same (1-Q)).trace_nonneg).1
  rw [trace_mul_cycle,show (1-Q)ᴴ=1-Q by simp [hq.eq],show (1-Q)*(1-Q)=1-Q by noncomm_ring [qq]] at h
  rw [trace_mul_cycle,hq.eq,qq]
  simpa only [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,sub_nonneg] using h

/-- Input for the random-unitary step, in exactly the amplitude and isometry
orientation used in the deterministic preparation certificate. -/
theorem typical_amplitude_matrices {m a d : ℕ} (E : BipartiteEnsemble m a d) {b c : ℝ}
    (hb : bobAverageEntropy E * Real.log 2 < b)
    (hc : c < (bobAverageEntropy E-bobHolevo E)*Real.log 2) :
    ∃ r s : ℝ,0 ≤ r ∧ r < 1 ∧ 0 ≤ s ∧ s < 1 ∧ ∀ n : ℕ,
    ∃ (S : ℕ) (V : Matrix (Fin n → Fin d) (Fin S) ℂ)
      (F : (Fin n → Fin m) → Matrix (Fin n → Fin a) (Fin S) ℂ),
      Vᴴ*V=1 ∧ (0<n → 0<S) ∧ (S:ℝ) ≤ Real.exp (n*b) ∧
      (∀ w,let σ := (F w).transpose * (F w).transposeᴴ
           σ.PosSemidef ∧ σ ≤ (Real.exp (-(n*c)) : ℂ) • 1 ∧ σ.trace.re ≤ 1) ∧
      1-3*(r^n+s^n) ≤ ∑ w,wordProb E.prob n w *
        (pureDensity (bipWord E n w) * pureDensity
          (WithLp.toLp 2 (fun z : (Fin n → Fin a) × (Fin n → Fin d) =>
            (F w*V.transpose) z.1 z.2) : EuclideanSpace ℂ _)).trace.re := by
  obtain ⟨r,s,r0,r1,s0,s1,h⟩ := simultaneous_spectral_compression E hb hc
  refine ⟨r,s,r0,r1,s0,s1,?_⟩
  intro n
  obtain ⟨S,V,Q,hV,hpos,hS,hQ,hfid⟩ := h n
  let x := bipWord E n
  let M w := traceLeft (pureDensity (x w))
  let F w := (Vᴴ*Q w*amplitudes (x w)).transpose
  refine ⟨S,V,F,hV,hpos,hS,?_,hfid.trans_eq ?_⟩
  · intro w
    have hM : IsDensityMatrix (M w) := pure_marginal_density ⟨x w,wordNorm E n w⟩
    have eq : (F w).transpose*(F w).transposeᴴ = Vᴴ*(Q w*M w*(Q w)ᴴ)*V := by
      simp [F,M,amplitude_marginal,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [eq]
    exact ⟨(hM.1.mul_mul_conjTranspose_same _).conjTranspose_mul_mul_same _,(hQ w).2.2,
      (compressed_trace_le (hM.1.mul_mul_conjTranspose_same _) V hV).trans
        ((projected_trace_le hM.1 (hQ w).1 (hQ w).2.1).trans_eq (by rw [hM.2]; rfl))⟩
  · apply Finset.sum_congr rfl; intro w _
    congr 1
    have eq : F w*V.transpose = ((V*Vᴴ*Q w)*amplitudes (x w)).transpose := by
      simp only [F,Matrix.transpose_mul,Matrix.mul_assoc]
    rw [eq]
    exact (trace_amplitude (x w) (V*Vᴴ*Q w)).symm



end EntangledPreparation
end
end

section
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakenext100.P54
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace EntangledPreparation
/-- Complete prescribed success operators on a maximally entangled resource to an
actual one-way code. Residual Kraus outcomes stay private to Alice. The number of
public messages is exactly K, and each isometry remains Bob's decoder. -/
theorem complete_success {I A B : Type} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B]
    {S K : ℕ} (hs : 0<S) (hk : 0<K)
    (M : I → Fin K → Matrix A (Fin S) ℂ) (U : Fin K → Matrix B (Fin S) ℂ)
    (pack : ∀ i, (∑ j,(M i j)ᴴ*M i j) ≤ 1) (iso : ∀ j,(U j)ᴴ*U j=1) :
    ∃ (L : ℕ) (l0 : Fin L) (V : I → Fin K → Fin L → Matrix A (Fin S) ℂ),
      (∀ i,∑ j,∑ l,(V i j l)ᴴ*V i j l=1) ∧ (∀ i j,V i j l0=M i j) ∧
      ∃ P : BipartiteCode I A B, P.S=S ∧ P.K=K ∧ P.L=L ∧
        HEq P.alice V ∧ HEq P.bob (fun j => conjSuperop (U j)) := by
  classical
  let a0 : A := Classical.choice inferInstance
  let j0 : Fin K := ⟨0,hk⟩
  let D (i : I) := 1-∑ j,(M i j)ᴴ*M i j
  choose T hT using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (show 0≤D i from sub_nonneg.mpr (pack i))
  let row (i : I) (t : Fin S) : Matrix A (Fin S) ℂ := fun a b => if a=a0 then T i t b else 0
  have rows (i : I) : ∑ t,(row i t)ᴴ*row i t=D i := by
    rw [hT]
    ext u v
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    simp [row,apply_ite,ite_mul,mul_ite]
  let V (i : I) (j : Fin K) : Fin (S+1) → Matrix A (Fin S) ℂ :=
    Fin.cases (M i j) (fun t => if j=j0 then row i t else 0)
  have comp (i : I) : ∑ j,∑ l,(V i j l)ᴴ*V i j l=1 := by
    have inner (j : Fin K) : ∑ l,(V i j l)ᴴ*V i j l =
        (M i j)ᴴ*M i j + if j=j0 then D i else 0 := by
      rw [Fin.sum_univ_succ]; by_cases he : j=j0 <;> simp [V,he,rows]
    simp_rw [inner]; rw [Finset.sum_add_distrib]; simp [D]
  let P : BipartiteCode I A B :=
    { S:=S, Spos:=hs, K:=K, Kpos:=hk, L:=S+1, alice:=V, complete:=comp,
      bob:=fun j => conjSuperop (U j)
      channel:=fun j => ⟨1,fun _ => U j,by simpa [IsKrausFamily] using iso j,
        fun X => by simp [conjSuperop,krausApply]⟩ }
  exact ⟨S+1,0,V,comp,fun _ _ => rfl,P,rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩
open scoped Kronecker
/-- Amplitude after local rectangular Kraus operators act on the shared maximally
entangled vector. The transpose on Bob's coefficient matrix is essential. -/
theorem bell_amplitude {A B : Type} [Fintype A] [Fintype B] {S : ℕ} [Nonempty (Fin S)]
    (M : Matrix A (Fin S) ℂ) (U : Matrix B (Fin S) ℂ) :
    (M ⊗ₖ U) *ᵥ (finiteMaxEntangled (Fin S)).ofLp =
    fun z : A × B => ((Real.sqrt S:ℂ)⁻¹) * (M*U.transpose) z.1 z.2 := by
  funext z
  simp [Matrix.mulVec,dotProduct,finiteMaxEntangled,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.mul_apply,mul_ite,← Finset.sum_mul,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm]

/-- Conjugating a pure-density input by the product of local Kraus matrices gives
its exact subnormalized joint state (including Alice's output). -/
theorem bell_kraus {A B : Type} [Fintype A] [Fintype B] {S : ℕ} [Nonempty (Fin S)]
    (M : Matrix A (Fin S) ℂ) (U : Matrix B (Fin S) ℂ) :
    let ψ : EuclideanSpace ℂ (A × B) :=
      WithLp.toLp 2 (fun z => ((Real.sqrt S:ℂ)⁻¹) * (M*U.transpose) z.1 z.2)
    (M ⊗ₖ U)*pureDensity (finiteMaxEntangled (Fin S))*(M ⊗ₖ U)ᴴ = pureDensity ψ := by
  intro ψ
  let w := (finiteMaxEntangled (Fin S)).ofLp
  let T := M ⊗ₖ U
  change T * vecMulVec w (star w) * Tᴴ = vecMulVec ψ.ofLp (star ψ.ofLp)
  rw [mul_vecMulVec,vecMulVec_mul,← star_mulVec]
  rw [show T *ᵥ w=ψ.ofLp from bell_amplitude M U]

/-- Scrambling shared entanglement by a unitary and its entrywise conjugate
cancels on the successful vector, including a rectangular compression isometry J. -/
theorem unscramble {A B : Type} {S : ℕ} [Fintype B]
    (F : Matrix A (Fin S) ℂ) (J : Matrix B (Fin S) ℂ) (U : Matrix.unitaryGroup (Fin S) ℂ)
    (c : ℂ) :
    (c • (F * (U.valᴴ).transpose)) * (J*U.val).transpose = c • (F*J.transpose) := by
  rw [Matrix.smul_mul,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (U.valᴴ).transpose,
    ← transpose_mul,show U.val*U.valᴴ=1 from Unitary.coe_mul_star_self U,transpose_one,Matrix.one_mul]
private theorem tensor_kraus {S A B : Type} [Fintype S] [Fintype A] [Fintype B] [DecidableEq S]
    (X : Matrix (S × S) (S × S) ℂ) (M : Matrix A S ℂ) (N : Matrix B S ℂ)
    (u v : A × B) :
    ((M ⊗ₖ N)*X*(M ⊗ₖ N)ᴴ) u v =
    ∑ x, ∑ y, X x y * (M u.1 x.1 * star (M v.1 y.1)) * (N u.2 x.2 * star (N v.2 y.2)) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,Finset.sum_mul,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [star_mul]; ring
private theorem unit_entry {S A : Type} [Fintype S] [DecidableEq S]
    (M : Matrix A S ℂ) (a b : A) (x y : S) :
    (M * single x y (1:ℂ) * Mᴴ) a b = M a x * star (M b y) := by
  simp [Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply,ite_and,ite_mul,mul_ite]
def decodedVector {A B : Type} {S : ℕ} (M : Matrix A (Fin S) ℂ) (U : Matrix B (Fin S) ℂ) :
    EuclideanSpace ℂ (A × B) :=
  WithLp.toLp 2 fun z => ((Real.sqrt S:ℂ)⁻¹) * (M*U.transpose) z.1 z.2

/-- For isometric message decoders the joint output contains the pure contributions
of all chosen success Kraus operators. All private failure outcomes contribute PSD matrices. -/
theorem branch_lower {I A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (P : BipartiteCode I A B) (U : Fin P.K → Matrix B (Fin P.S) ℂ)
    (decoder : ∀ j,P.bob j=conjSuperop (U j)) (i : I) (good : Fin P.L) :
    ∑ j,pureDensity (decodedVector (P.alice i j good) (U j)) ≤ P.output i := by
  classical
  letI : Nonempty (Fin P.S) := ⟨⟨0,P.Spos⟩⟩
  let X := pureDensity (finiteMaxEntangled (Fin P.S))
  let D j l := pureDensity (decodedVector (P.alice i j l) (U j))
  have eq : P.output i = ∑ j,∑ l,D j l := by
    unfold BipartiteCode.output
    apply Finset.sum_congr rfl; intro j _
    ext u v
    change (∑ x : Fin P.S × Fin P.S, ∑ y : Fin P.S × Fin P.S, X x y *
      krausApply (P.alice i j) (single x.1 y.1 1) u.1 v.1 *
      P.bob j (single x.2 y.2 1) u.2 v.2) = _
    have term (l : Fin P.L) : D j l =
        ((P.alice i j l) ⊗ₖ (U j))*X*((P.alice i j l) ⊗ₖ (U j))ᴴ :=
      (bell_kraus _ _).symm
    simp only [decoder,conjSuperop,krausApply,Matrix.sum_apply,unit_entry,term,tensor_kraus,
      Finset.mul_sum,Finset.sum_mul]
    let f (z : (Fin P.S × Fin P.S) × (Fin P.S × Fin P.S)) (l : Fin P.L) :=
      X z.1 z.2 * ((P.alice i j l) u.1 z.1.1 * star ((P.alice i j l) v.1 z.2.1)) *
        (U j u.2 z.1.2 * star (U j v.2 z.2.2))
    exact (by simpa only [Fintype.sum_prod_type,f] using
      (Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=f)))
  rw [eq]
  apply Finset.sum_le_sum; intro j _
  exact Finset.single_le_sum (fun l _ => (Matrix.posSemidef_vecMulVec_self_star
    (decodedVector (P.alice i j l) (U j)).ofLp).nonneg) (Finset.mem_univ good)

/-- One-shot entangled preparation from a common list of scrambling unitaries.
The hypothesis is an operator packing on the compressed coefficient matrices.
The conclusion controls the full joint output and its exact resource counts. -/
theorem packed_preparation {I A B : Type} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B]
    {S K : ℕ} (hs : 0<S) (hk : 0<K) (F : I → Matrix A (Fin S) ℂ)
    (J : Matrix B (Fin S) ℂ) (hj : Jᴴ*J=1)
    (U : Fin K → Matrix.unitaryGroup (Fin S) ℂ) (c : ℂ)
    (pack : ∀ i, ∑ j,(c • (F i*((U j).valᴴ).transpose))ᴴ *
      (c • (F i*((U j).valᴴ).transpose)) ≤ 1) :
    ∃ P : BipartiteCode I A B, P.S=S ∧ P.K=K ∧
      ∀ i,K • pureDensity (WithLp.toLp 2 (fun z : A × B =>
        ((Real.sqrt S:ℂ)⁻¹) * (c • (F i*J.transpose)) z.1 z.2) : EuclideanSpace ℂ (A × B)) ≤ P.output i := by
  let M (i : I) (j : Fin K) := c • (F i*((U j).valᴴ).transpose)
  let W (j : Fin K) := J*(U j).val
  have iso (j : Fin K) : (W j)ᴴ*W j=1 := by
    rw [show W j=J*(U j).val from rfl,conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Jᴴ J,hj,Matrix.one_mul]
    exact Unitary.coe_star_mul_self (U j)
  obtain ⟨L,l,V,comp,success,_⟩ := complete_success hs hk M W pack iso
  let P : BipartiteCode I A B :=
    { S:=S, Spos:=hs, K:=K, Kpos:=hk, L:=L, alice:=V, complete:=comp,
      bob:=fun j => conjSuperop (W j)
      channel:=fun j => ⟨1,fun _ => W j,by simpa [IsKrausFamily] using iso j,
        fun X => by simp [conjSuperop,krausApply]⟩ }
  refine ⟨P,rfl,rfl,?_⟩
  intro i
  have low := branch_lower P W (fun _ => rfl) i l
  change ∑ j,pureDensity (decodedVector (V i j l) (W j)) ≤ P.output i at low
  simpa only [success,decodedVector,M,W,unscramble,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin] using low
end EntangledPreparation
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakenext100.P54
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace EntangledPreparation
/-- A deterministic packing certificate. Its data are amplitude matrices, one common
compressed subspace, and one common list of unitaries; there is no code or decoder
variable in the hypothesis. -/
def PackingAt {m a b : ℕ} (E : BipartiteEnsemble m a b) (n : ℕ) (eps δ : ℝ) : Prop :=
  ∃ (S K : ℕ) (_hs : 0<S) (_hk : 0<K)
    (F : (Fin n → Fin m) → Matrix (Fin n → Fin a) (Fin S) ℂ)
    (J : Matrix (Fin n → Fin b) (Fin S) ℂ) (U : Fin K → Matrix.unitaryGroup (Fin S) ℂ) (c : ℂ),
    Jᴴ*J=1 ∧
    (∀ w,∑ j,(c • (F w*((U j).valᴴ).transpose))ᴴ*(c • (F w*((U j).valᴴ).transpose)) ≤ 1) ∧
    (1-eps ≤ ∑ w,wordProb E.prob n w *
      (pureDensity (bipWord E n w) * (K • pureDensity
        (WithLp.toLp 2 (fun z : (Fin n → Fin a) × (Fin n → Fin b) =>
           ((Real.sqrt S:ℂ)⁻¹) * (c • (F w*J.transpose)) z.1 z.2) : EuclideanSpace ℂ _))).trace.re) ∧
    Real.logb 2 K/n ≤ bobHolevo E + δ ∧ Real.logb 2 S/n ≤ bobAverageEntropy E + δ

private theorem trace_pair_pos {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A*B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same X).trace_nonneg).1

private theorem trace_pair_mono {O : Type} [Fintype O] [DecidableEq O] {A B C : Matrix O O ℂ}
    (hA : A.PosSemidef) (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have hn := trace_pair_pos hA (Matrix.le_iff.mp h)
  simpa [Matrix.mul_sub,trace_sub] using hn

theorem optimal_cbit_of_packing {m a b : ℕ} (ha : 0<a) (_hb : 0<b) (E : BipartiteEnsemble m a b)
    (pack : ∀ eps : ℝ,0<eps → ∀ δ : ℝ,0<δ →
      ∃ n0 : ℕ,0<n0 ∧ ∀ n≥n0,PackingAt E n eps δ) :
    BipartiteAchievable E (bobHolevo E) (bobAverageEntropy E) := by
  letI : NeZero a := ⟨ha.ne'⟩
  have rates (δ : ℝ) (hd : 0<δ) : 0 ≤ bobHolevo E+δ ∧ 0 ≤ bobAverageEntropy E+δ := by
    obtain ⟨n,_,h⟩ := pack 1 zero_lt_one δ hd
    obtain ⟨S,K,hs,hk,_,_,_,_,_,_,_,hr,he⟩ := h n le_rfl
    have nn (k : ℕ) (h : 0<k) : 0 ≤ Real.logb 2 k/n :=
      div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast h)) (by positivity)
    exact ⟨(nn K hk).trans hr,(nn S hs).trans he⟩
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    have := (rates (-bobHolevo E/2) (by linarith)).1
    linarith
  · by_contra! bad
    have := (rates (-bobAverageEntropy E/2) (by linarith)).2
    linarith
  · intro eps he δ hd
    obtain ⟨n0,hn0,h⟩ := pack eps he δ hd
    refine ⟨n0,hn0,?_⟩
    intro n hn
    obtain ⟨S,K,hs,hk,F,J,U,c,hj,hp,overlap,hr,ht⟩ := h n hn
    obtain ⟨P,ps,pk,good⟩ := packed_preparation hs hk F J hj U c hp
    refine ⟨P,overlap.trans ?_,by rwa [pk],by rwa [ps]⟩
    apply Finset.sum_le_sum; intro w _
    exact mul_le_mul_of_nonneg_left
      (trace_pair_mono (Matrix.posSemidef_vecMulVec_self_star (bipWord E n w).ofLp) (good w))
      (Finset.prod_nonneg (fun t _ => E.nonneg (w t)))
end EntangledPreparation
end
end

section
noncomputable section
namespace EntangledPreparation
private lemma absorb_linear (C v : ℝ) (hC : 0≤C) (hv : 0 < v) :
    ∃ N : ℕ,∀ n≥N,C*((n:ℝ)+1) ≤ Real.exp (n*v) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (4*C/v^2)
  refine ⟨max k 1,?_⟩
  intro n hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (le_trans (le_max_right k 1) hn)
  have hn2 : 4*C/v^2 ≤ (n:ℝ) := hk.trans (by exact_mod_cast (le_trans (le_max_left k 1) hn))
  have a := (div_le_iff₀ (sq_pos_of_pos hv)).mp hn2
  have b := Real.quadratic_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hv.le)
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (Nat.cast_nonneg n),mul_nonneg hC (sub_nonneg.mpr hn1),
    mul_nonneg (Nat.cast_nonneg n) hv.le]

theorem eventual_message_exponent (m : ℕ) (hm : 0 < m) (b c t v : ℝ) (ht : 0 < t) (hv : 0 < v) (hu : 0≤b-c) :
    ∃ N : ℕ, ∀ n≥N,∀ S r K : ℕ, 0<S → 0<r →
      (S:ℝ)≤Real.exp (n*b) →
      (S:ℝ)/r ≤ max 1 (S*Real.exp (-(n*c))/t) →
      (K:ℝ)<1+6*(2+Real.logb 2 ((m:ℝ)^n*S*(1+2/t)^(2*S)))/(r*t^2) →
      (K:ℝ)≤Real.exp (n*(b-c+v)) := by
  let l := Real.logb 2 (1+2/t)
  have l0 : 0≤l := Real.logb_nonneg (by norm_num) (by linarith [show 0≤2/t by positivity])
  let a := Real.logb 2 m+|b/Real.log 2|
  have a0 : 0≤a := add_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)) (abs_nonneg _)
  let C := 1+(6/t^2)*(2+a+2*l*(1+1/t))
  obtain ⟨N,hN⟩ := absorb_linear C v (by dsimp [C]; positivity) hv
  refine ⟨N,?_⟩
  intro n hn S r K hs hr hS ratio hK
  let X := Real.exp (n*(b-c))
  let Y := ((n:ℝ)+1)*X
  have x1 : 1≤X := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hu)
  have yx : X≤Y := by dsimp [Y]; nlinarith [mul_nonneg (Nat.cast_nonneg n) (by linarith : 0≤X)]
  have y1 := x1.trans yx
  have yn : (n:ℝ)≤Y := by dsimp [Y]; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr x1)]
  have joint : (S:ℝ)*Real.exp (-(n*c)) ≤ X := by
    apply (mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]; congr 1; ring
  have rat : (S:ℝ)/r ≤ (1+1/t)*Y := by
    apply ratio.trans; apply max_le
    · nlinarith [mul_nonneg (by positivity : 0≤1/t) (by linarith : 0≤Y)]
    · rw [div_eq_inv_mul,one_div]
      nlinarith [mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr (joint.trans yx)), show 0≤Y by linarith]
  have ls : Real.logb 2 S ≤ n*(b/Real.log 2) := by
    have h := Real.log_le_log (by positivity : 0<(S:ℝ)) hS
    rw [Real.log_exp] at h
    simpa [Real.logb,mul_div_assoc] using div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have base : 0 < 1+2/t := by positivity
  have eq : Real.logb 2 ((m:ℝ)^n*S*(1+2/t)^(2*S)) = n*Real.logb 2 m+Real.logb 2 S+2*S*l := by
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow,Real.logb_pow]; push_cast; rfl
  rw [eq] at hK
  have rr : (1:ℝ)≤r := by exact_mod_cast hr
  have part : (2+n*Real.logb 2 m+Real.logb 2 S)/(r:ℝ) ≤ (2+a)*Y := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h0 : 0≤(2+a)*Y := mul_nonneg (by linarith) (by linarith)
    apply le_trans _ (le_mul_of_one_le_right h0 rr)
    have hna := mul_le_mul_of_nonneg_left (le_abs_self (b/Real.log 2)) (Nat.cast_nonneg n)
    have hya := mul_le_mul_of_nonneg_right yn a0
    dsimp [a] at hya ⊢
    linarith
  have eq2 : 1+6*(2+(n*Real.logb 2 m+Real.logb 2 S+2*S*l))/(r*t^2) =
      1+(6/t^2)*((2+n*Real.logb 2 m+Real.logb 2 S)/r+2*l*(S/r)) := by ring
  rw [eq2] at hK
  have kc : (K:ℝ) ≤ C*Y := by
    have h := add_le_add part (mul_le_mul_of_nonneg_left rat (by positivity : 0≤2*l))
    have g := mul_le_mul_of_nonneg_left h (by positivity : 0≤6/t^2)
    dsimp [C]; linarith
  apply kc.trans
  change C*(((n:ℝ)+1)*X) ≤ _
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (hN n hn) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]; congr 1; ring
end EntangledPreparation
end
end

section
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakenext100.P54
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace EntangledPreparation

theorem bobHolevo_nonneg {m a d : ℕ} (E : BipartiteEnsemble m a d) : 0 ≤ bobHolevo E := by
  let M := bobMean E
  let A := bobStates E
  have pm : M.PosSemidef := (bobMean_density E).1
  have tm : M.trace=1 := (bobMean_density E).2
  have ta i : (A i).trace=1 := (bob_density E i).2
  by_contra! bad
  let gap := -bobHolevo E * Real.log 2
  have gp : 0<gap := mul_pos (neg_pos.mpr bad) (Real.log_pos (by norm_num))
  let δ := gap/(d+1)
  have dp : 0<δ := by dsimp [δ]; positivity
  let T := M+δ • 1
  have pt : IsStrictlyPositive T :=
    (IsStrictlyPositive.smul dp (isStrictlyPositive_one (A:=Register d))).nonneg_add pm.nonneg
  have tt : T.trace.re = 1+δ*d := by simp [T,trace_add,trace_smul,tm,mul_comm]
  have kl i := DecoderReference.klein (bob_density E i).1 pt
  have point i : (A i*CFC.log T).trace.re ≤ -vnEntropy (A i)*Real.log 2+δ*d := by
    have h := kl i
    change (A i).trace.re - T.trace.re ≤ -vnEntropy (A i)*_ - _ at h
    rw [ta,tt] at h; simp only [Complex.one_re] at h; linarith
  have avg := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (point i) (E.nonneg i))
  have eq : (M*CFC.log T).trace.re = ∑ i,E.prob i*(A i*CFC.log T).trace.re := by
    simp [M,bobMean,A,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum]
  rw [← eq] at avg
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,mul_neg,neg_mul,Finset.sum_neg_distrib,
    ← Finset.sum_mul,E.total,one_mul] at avg
  have ref := DecoderReference.entropy_log_reference pm pm (r:=1) zero_lt_one dp (by simp)
  change -vnEntropy M * Real.log 2 ≤ _ + (M*CFC.log T).trace.re at ref
  simp only [Real.log_one,mul_zero,zero_add] at ref
  have val : δ*(d+1)=gap := div_mul_cancel₀ _ (by positivity)
  change δ*(d+1) = -(vnEntropy M-∑ i,E.prob i*vnEntropy (A i))*Real.log 2 at val
  linarith

private theorem scaled_effects {A : Type} [Fintype A] {S K : ℕ} (hs : 0<S) (hk : 0<K)
    (F : Matrix A (Fin S) ℂ) (U : Fin K → Gates S) {q t : ℝ}
    (ht : 0<t) (hq : q^2*t=1) (h : scrambled U (F.transpose * F.transposeᴴ) ≤ ((t/S:ℝ):ℂ) • 1) :
    let c : ℝ := Real.sqrt S*q/Real.sqrt K
    ∑ j,((c:ℂ) • (F*((U j).valᴴ).transpose))ᴴ*((c:ℂ) • (F*((U j).valᴴ).transpose)) ≤ 1 := by
  intro c
  let Z j := (U j).valᴴ*(F.transpose*F.transposeᴴ)*(U j).val
  have each j : ((c:ℂ) • (F*((U j).valᴴ).transpose))ᴴ*((c:ℂ) • (F*((U j).valᴴ).transpose)) =
      (c^2:ℝ) • (Z j).transpose := by
    simp [Z,Matrix.transpose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc,pow_two,Complex.real_smul]
    all_goals congr 2 <;> ext i k <;> simp [Matrix.conjTranspose_apply,Matrix.transpose_apply]
  have tr := (Matrix.le_iff.mp h).transpose
  have h' : (K:ℝ)⁻¹ • ∑ j,(Z j).transpose ≤ (t/S:ℝ) • (1:Register S) := by
    apply Matrix.le_iff.mpr
    have sm (u : ℝ) : (u:ℂ) • (1:Register S) = u • 1 := by ext i j; simp [Matrix.smul_apply,Complex.real_smul]
    simpa only [sm,scrambled,transpose_sub,transpose_smul,transpose_sum,transpose_one,Z,sm] using tr
  have scaled := smul_le_smul_of_nonneg_left h' (show 0≤(S:ℝ)*q^2 by positivity)
  have coeff : c^2 = (S:ℝ)*q^2*(K:ℝ)⁻¹ := by
    dsimp [c]; rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),div_eq_mul_inv]
  have one : ((S:ℝ)*q^2)*(t/S)=1 := by field_simp; nlinarith
  simpa only [each,← Finset.smul_sum,coeff,smul_smul,one,one_smul] using scaled

private theorem scaled_density {A B : Type} [Fintype A] [Fintype B] {S K : ℕ} (hs : 0<S) (hk : 0<K)
    (G : Matrix A B ℂ) (q : ℝ) :
    let c : ℝ := Real.sqrt S*q/Real.sqrt K
    K • pureDensity (WithLp.toLp 2 (fun z : A×B => ((Real.sqrt S:ℂ)⁻¹)*((c:ℂ) • G) z.1 z.2))
      = (q^2:ℝ) • pureDensity (WithLp.toLp 2 (fun z : A×B => G z.1 z.2)) := by
  intro c
  have sc : ((Real.sqrt S:ℂ)⁻¹)*(c:ℂ) = (q/Real.sqrt K:ℝ) := by
    dsimp [c]; push_cast; field_simp [show (Real.sqrt (S:ℝ):ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<(S:ℝ))).ne']
  have coef : (K:ℝ)*(q/Real.sqrt K)^2=q^2 := by
    rw [div_pow,Real.sq_sqrt (by positivity)]; field_simp
  ext x y
  simp only [pureDensity,Matrix.of_apply,WithLp.ofLp_toLp,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,← mul_assoc,sc,map_mul,Complex.conj_ofReal,nsmul_eq_mul,Complex.real_smul]
  push_cast
  have hh := congrArg Complex.ofReal coef
  push_cast at hh
  linear_combination (G x.1 x.2 * (starRingEnd ℂ) (G y.1 y.2)) * hh


private theorem log_rate {n k : ℕ} (hn : 0<n) (hk : 0<k) {b R : ℝ}
    (bound : (k:ℝ)≤Real.exp (n*b)) (slack : b ≤ R*Real.log 2) : Real.logb 2 k/n ≤ R := by
  have h := Real.log_le_log (by positivity : 0<(k:ℝ)) bound
  rw [Real.log_exp] at h
  apply (div_le_iff₀ (by positivity)).mpr
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  linarith [mul_le_mul_of_nonneg_left slack (Nat.cast_nonneg n)]

theorem entangled_preparation_corner {m a d : ℕ} (ha : 0<a) (hd : 0<d) (E : BipartiteEnsemble m a d) :
    BipartiteAchievable E (bobHolevo E) (bobAverageEntropy E) := by
  classical
  apply optimal_cbit_of_packing ha hd E
  intro eps he δ hδ
  have hm : 0 < m := by
    by_contra! h
    have hm0 := Nat.eq_zero_of_le_zero h
    subst m
    simpa using E.total
  letI : NeZero m := ⟨hm.ne'⟩
  let g := δ*Real.log 2/4
  let b := bobAverageEntropy E*Real.log 2+g
  let c := (bobAverageEntropy E-bobHolevo E)*Real.log 2-g
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have gp : 0<g := by dsimp [g]; positivity
  obtain ⟨r,s,r0,r1,s0,s1,typ⟩ := typical_amplitude_matrices E
    (show bobAverageEntropy E * Real.log 2 < b by dsimp [b]; linarith)
    (show c < (bobAverageEntropy E-bobHolevo E)*Real.log 2 by dsimp [c]; linarith)
  let t := min (1/2:ℝ) (eps/16)
  have tp : 0<t := lt_min (by norm_num) (by positivity)
  have th : t≤1/2 := min_le_left .. 
  have te : t≤eps/16 := min_le_right ..
  have t1 : t<1 := by linarith
  let q := (1-t)/(1+t)
  let B := (1+t)^2/(1-t)^2
  have bp : 0<B := by dsimp [B]; positivity
  have q0 : 0≤q := div_nonneg (by linarith) (by linarith)
  have q1 : q≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have qsq : q^2*B=1 := by dsimp [q,B]; field_simp [show 1-t≠0 by linarith,show 1+t≠0 by linarith]
  have qloss : 1-q^2 ≤ 4*t := by
    have eq : q*(1+t)=1-t := div_mul_cancel₀ _ (by linarith)
    have hqt := mul_le_mul_of_nonneg_right q1 tp.le
    nlinarith [mul_nonneg (sub_nonneg.mpr q1) (sub_nonneg.mpr q1)]
  have χ := bobHolevo_nonneg E
  obtain ⟨N,rate⟩ := eventual_message_exponent m hm b c t g tp gp (by dsimp [b,c]; nlinarith [mul_nonneg χ hlog.le])
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).add (tendsto_pow_atTop_nhds_zero_of_lt_one s0 s1)
  obtain ⟨n0,small⟩ := Filter.eventually_atTop.mp (lim.eventually_lt_const (show (0:ℝ)+0<eps/6 by linarith))
  refine ⟨max 1 (max N n0),by omega,?_⟩
  intro n hn
  have hn1 : 0<n := by omega
  obtain ⟨S,J,F,hJ,hpos,hS,hF,hfid⟩ := typ n
  have hs := hpos hn1
  let A w := (F w).transpose*(F w).transposeᴴ
  obtain ⟨k,K,hk,_,ratio,hK,budget,U,pack⟩ := finite_block_unitary_packing hs A
    (Real.exp_pos (-(n*c))) tp tp t1 tp t1.le (fun w => (hF w).1) (fun w => (hF w).2.1) (fun w => (hF w).2.2)
  have kbound := rate n (by omega) S k K hs hk hS ratio (by simpa using budget)
  let coeff := Real.sqrt S*q/Real.sqrt K
  refine ⟨S,K,hs,hK,F,J,U,(coeff:ℂ),hJ,?_,?_,?_,?_⟩
  · intro w
    apply scaled_effects hs hK (F w) U bp qsq
    have eq : (1+t)/S/(1-t)^2*(1+t) = B/S := by dsimp [B]; ring
    simpa [eq,A] using pack w
  · have eq (w : Fin n → Fin m) := scaled_density hs hK (F w*J.transpose) q
    dsimp only at eq
    dsimp only [coeff]
    simp only [eq]
    simp only [Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
    have low := mul_le_mul_of_nonneg_left hfid (sq_nonneg q)
    rw [Finset.mul_sum] at low
    have err := small n (by omega)
    change r^n+s^n<eps/6 at err
    have loss : 1-eps ≤ q^2*(1-3*(r^n+s^n)) := by
      have hq2 : q^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr q1) (show 0≤1+q by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (add_nonneg (pow_nonneg r0 n) (pow_nonneg s0 n))]
    exact loss.trans (low.trans_eq (Finset.sum_congr rfl (fun w _ => by ring)))
  · apply log_rate hn1 hK kbound
    dsimp [b,c,g]; nlinarith [mul_nonneg hδ.le hlog.le]
  · apply log_rate hn1 hs hS
    dsimp [b,g]; nlinarith [mul_nonneg hδ.le hlog.le]

end EntangledPreparation
end
end

open QAlgorithms.Papers.Independent.Intakenext100.P54

theorem completedCorner {m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (E : BipartiteEnsemble m a b) :
    BipartiteAchievable E (bobHolevo E) (bobAverageEntropy E) := EntangledPreparation.entangled_preparation_corner ha hb E
end

section
noncomputable section
open QAlgorithms Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace PartialTraceFidelity
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
private theorem proj_le {P : Matrix I I ℂ} (hp : Pᴴ=P) (pp : P*P=P) : P≤1 := by
  apply Matrix.le_iff.mpr
  have pos := posSemidef_conjTranspose_mul_self (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,hp,show (1-P)*(1-P)=1-P by noncomm_ring [pp]] at pos

/-- Left polar factor for a rectangular matrix, including singular Gram matrices. -/
theorem left_factor (X : Matrix I J ℂ) :
    let R := CFC.sqrt (X*Xᴴ)
    ∃ W : Matrix I J ℂ, R*W=X ∧ X*Wᴴ=R ∧ W*Wᴴ≤1 ∧ Wᴴ*W≤1 := by
  intro R
  have rr : R*R=X*Xᴴ := CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg
  have H : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let U := H.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ _ U
  let d := H.eigenvalues
  let diag (f : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (f i:ℂ))
  let j i := (d i)⁻¹
  let p i : ℝ := if d i=0 then 0 else 1
  let L := T (diag j)
  let P := T (diag p)
  have spec : R=T (diag d) := H.spectral_theorem
  have mult (f g : I → ℝ) : T (diag f)*T (diag g)=T (diag (fun i => f i*g i)) := by
    rw [← map_mul]; simp [diag,diagonal_mul_diagonal]
  have herm (f : I → ℝ) : (T (diag f))ᴴ=T (diag f) := by
    change star (T (diag f))=_
    rw [← map_star]; simp [diag,Matrix.star_eq_conjTranspose]
  have rl : R*L=P := by
    rw [spec]; dsimp only [L,P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,j,h]
  have hl : Lᴴ=L := herm j
  have hp : Pᴴ=P := herm p
  have lr : L*R=P := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose rl
  have act (f : I → ℝ) (hf : ∀ i,d i=0 → f i=0) : P*T (diag f)=T (diag f) := by
    dsimp only [P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,h,hf]
  have pr : P*R=R := by rw [spec]; exact act d (fun _ h => h)
  have pl : P*L=L := act j (fun i hi => by simp [j,hi])
  have pp : P*P=P := act p (fun i hi => by simp [p,hi])
  let W := L*X
  have gram : W*Wᴴ=P := by
    dsimp [W]; rw [conjTranspose_mul,show Lᴴ=L from herm j]
    calc
      _ = L*(X*Xᴴ)*L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← rr,← Matrix.mul_assoc,lr,pr,rl]
  have px : P*X=X := by
    have h : (1-P)*(X*Xᴴ)=0 := by rw [← rr,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,pr,sub_self,Matrix.zero_mul]
    have h' := (mul_self_mul_conjTranspose_eq_zero X (1-P)).mp h
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at h'
  have rwx : R*W=X := by change R*(L*X)=_; rw [← Matrix.mul_assoc,rl,px]
  have pw : P*W=W := by change P*(L*X)=_; rw [← Matrix.mul_assoc,pl]
  have rp : R*P=R := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose pr
  refine ⟨W,rwx,?_,by rw [gram]; exact proj_le hp pp,proj_le (by simp) ?_⟩
  · calc
      X*Wᴴ = R*(W*Wᴴ) := by rw [← Matrix.mul_assoc,rwx]
      _ = _ := by rw [gram,rp]
  · calc
      _ = Wᴴ*((W*Wᴴ)*W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram,pw]
private lemma trace_positive {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0≤(A*B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same X).trace_nonneg).1

private lemma trace_bounded {A Z : Matrix I I ℂ} (h : A≤1) (hz : Z.PosSemidef) :
    (A*Z).trace.re ≤ Z.trace.re := by
  have hp := trace_positive (Matrix.le_iff.mp h) hz
  simpa [Matrix.sub_mul] using hp

private lemma trace_cross (W V : Matrix I J ℂ) (hw : W*Wᴴ≤1) (hv : V*Vᴴ≤1)
    {Z : Matrix I I ℂ} (hz : Z.PosSemidef) : (W*Vᴴ*Z).trace.re ≤ Z.trace.re := by
  have pos := trace_positive (posSemidef_self_mul_conjTranspose (W-V)) hz
  have eq : (V*Wᴴ*Z).trace.re = (W*Vᴴ*Z).trace.re := by
    have h := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (W*Vᴴ*Z)ᴴ = Z*V*Wᴴ by simp [hz.1.eq,Matrix.mul_assoc])
    simpa only [Matrix.trace_conjTranspose,RCLike.star_def,Complex.conj_re,
      trace_mul_comm Z (V*Wᴴ),Matrix.mul_assoc] using h.symm
  simp only [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,eq] at pos
  linarith [trace_bounded hw hz,trace_bounded hv hz]

private lemma root_eq {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    rootFidelity A B = (CFC.sqrt (CFC.sqrt A*B*CFC.sqrt A)).trace.re := by
  have h : (CFC.sqrt A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have pos := hb.mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [h.eq] at pos
  unfold rootFidelity
  have hA : cfc Real.sqrt A = CFC.sqrt A := by rw [CFC.sqrt_eq_real_sqrt A ha.nonneg,cfcₙ_eq_cfc]
  rw [hA,CFC.sqrt_eq_real_sqrt _ pos.nonneg,cfcₙ_eq_cfc]

/-- Any common purification amplitudes give a lower bound on root fidelity. -/
theorem overlap_le_root (X Y : Matrix I J ℂ) :
    (X*Yᴴ).trace.re ≤ rootFidelity (X*Xᴴ) (Y*Yᴴ) := by
  let R := CFC.sqrt (X*Xᴴ)
  have hR : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let B := R*Y
  have gram : B*Bᴴ = R*(Y*Yᴴ)*R := by simp [B,conjTranspose_mul,hR.eq,Matrix.mul_assoc]
  obtain ⟨W,hX,_,hW,_⟩ := left_factor X
  obtain ⟨V,hY,_,hV,_⟩ := left_factor B
  let Z := CFC.sqrt (B*Bᴴ)
  have hZ : Z.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have adj : Bᴴ=Vᴴ*Z := by simpa only [conjTranspose_mul,show (CFC.sqrt (B*Bᴴ))ᴴ=Z from hZ.1.eq] using (congrArg Matrix.conjTranspose hY).symm
  have eq : (X*Yᴴ).trace=(W*Vᴴ*Z).trace := by
    calc
      _ = (R*W*Yᴴ).trace := by rw [show R*W=X from hX]
      _ = (W*(Yᴴ*R)).trace := by rw [Matrix.mul_assoc,trace_mul_comm]; simp [Matrix.mul_assoc]
      _ = _ := by rw [show Yᴴ*R=Bᴴ by simp [B,hR.eq],adj,Matrix.mul_assoc]
  rw [root_eq (posSemidef_self_mul_conjTranspose X) (posSemidef_self_mul_conjTranspose Y),eq]
  change _ ≤ (CFC.sqrt (R*(Y*Yᴴ)*R)).trace.re
  rw [← gram]
  exact trace_cross W V hW hV hZ

private lemma root_mono_right {A B C : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (h : B≤C) : rootFidelity A B ≤ rootFidelity A C := by
  let R := CFC.sqrt A
  have hh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hz := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same R
  have order : R*B*R ≤ R*C*R := Matrix.le_iff.mpr (by simpa [hh.eq,Matrix.mul_sub,Matrix.sub_mul] using hz)
  have tr := (Complex.nonneg_iff.mp (Matrix.le_iff.mp (CFC.sqrt_le_sqrt _ _ order)).trace_nonneg).1
  simpa only [root_eq ha hb,root_eq ha hc,trace_sub,Complex.sub_re,sub_nonneg,R] using tr

/-- A pair of subnormalized amplitudes attains the fidelity, with the second
Gram matrix dominated by the specified second argument. -/
theorem overlap_witness {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ X Y : Matrix I I ℂ,X*Xᴴ=A ∧ Y*Yᴴ≤B ∧ (X*Yᴴ).trace.re=rootFidelity A B := by
  let X := CFC.sqrt A
  let S := CFC.sqrt B
  have hx : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have xx : X*X=A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have ss : S*S=B := CFC.sqrt_mul_sqrt_self _ hb.nonneg
  let F := X*S
  obtain ⟨W,_,eq,_,bound⟩ := left_factor F
  refine ⟨X,S*Wᴴ,by rw [hx.eq,xx],?_,?_⟩
  · have h := (Matrix.le_iff.mp bound).mul_mul_conjTranspose_same S
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hs.eq,ss,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc] using h
  · have gg : F*Fᴴ=X*B*X := by simp only [F,conjTranspose_mul,hs.eq,hx.eq,Matrix.mul_assoc,← Matrix.mul_assoc S S,ss]
    have tr := congrArg (fun M : Matrix I I ℂ => M.trace.re) eq
    rw [root_eq ha hb]
    rw [gg] at tr
    have cc := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (F*Wᴴ)ᴴ=W*S*X by simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,hs.eq,Matrix.mul_assoc])
    simp only [trace_conjTranspose,RCLike.star_def,Complex.conj_re] at cc
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hs.eq]
    rw [trace_mul_comm X (W*S),← cc]
    exact tr

private def flatten {D E C : Type*} (X : Matrix (D×E) C ℂ) : Matrix D (E×C) ℂ :=
  fun i j => X (i,j.1) j.2

private theorem flatten_gram {D E C : Type*} [Fintype E] [Fintype C] (X Y : Matrix (D×E) C ℂ) :
    traceRight (X*Yᴴ) = flatten X*(flatten Y)ᴴ := by
  ext i j
  simp [traceRight,flatten,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]

private theorem tr_partial {D E : Type*} [Fintype D] [Fintype E] (A : Matrix (D×E) (D×E) ℂ) :
    (traceRight A).trace=A.trace := by simp [traceRight,trace,diag,Fintype.sum_prod_type]

private theorem partial_pos {D E : Type*} [Fintype D] [Fintype E] {A : Matrix (D×E) (D×E) ℂ}
    (h : A.PosSemidef) : (traceRight A).PosSemidef := by
  have eq : traceRight A = ∑ j : E,A.submatrix (fun i => (i,j)) (fun i => (i,j)) := by
    ext i k; simp [traceRight,Matrix.sum_apply]
  exact eq ▸ posSemidef_sum _ (fun j _ => h.submatrix _)

/-- Data processing of root fidelity under a partial trace, for arbitrary
finite-dimensional positive semidefinite matrices, including singular inputs. -/
theorem root_fidelity_partial_trace {D E : Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (A B : Matrix (D×E) (D×E) ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    rootFidelity A B ≤ rootFidelity (traceRight A) (traceRight B) := by
  obtain ⟨X,Y,hx,hy,he⟩ := overlap_witness ha hb
  have h := overlap_le_root (flatten X) (flatten Y)
  rw [← flatten_gram,← flatten_gram,← flatten_gram,tr_partial,he,hx] at h
  apply h.trans (root_mono_right (partial_pos ha) (partial_pos (posSemidef_self_mul_conjTranspose Y)) (partial_pos hb) ?_)
  apply Matrix.le_iff.mpr
  have p := partial_pos (Matrix.le_iff.mp hy)
  have sub (C F : Matrix (D×E) (D×E) ℂ) : traceRight (C-F)=traceRight C-traceRight F := by
    ext i j; simp [traceRight,Finset.sum_sub_distrib]
  rwa [sub] at p

end PartialTraceFidelity
end
end

section
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakenext100.P54
open QAlgorithms.Papers.Independent.Claimed50.P38 (tensorSuperop)
open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
namespace CQPreparation
private def column {O : Type} [Fintype O] [DecidableEq O] (x : EuclideanSpace ℂ O) : Matrix O (Fin 1) ℂ :=
  fun i _ => x i

private lemma pure_column {O : Type} [Fintype O] [DecidableEq O] (x : EuclideanSpace ℂ O) :
    pureDensity x = column x * (column x)ᴴ := by
  ext i j
  simp [pureDensity, column, Matrix.mul_apply, Fin.sum_univ_one]

private lemma pureTrace {O : Type} [Fintype O] [DecidableEq O] (x : RSPVector O) :
    (pureDensity x.val).trace = 1 := by
  have h : ‖x.val‖^2=1 := by rw [x.property,one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h
  simp [pureDensity,Matrix.trace,Matrix.diag,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact_mod_cast h

private lemma sandwich {O : Type} [Fintype O] [DecidableEq O] (x : EuclideanSpace ℂ O)
    (T : Matrix O O ℂ) :
    pureDensity x*T*pureDensity x = (pureDensity x*T).trace • pureDensity x := by
  let V := column x
  have eq : pureDensity x=V*Vᴴ := pure_column x
  have hh : Vᴴ*T*V = (V*Vᴴ*T).trace • 1 := by
    rw [← Matrix.trace_mul_cycle Vᴴ T V]
    ext i j
    simp [Matrix.trace,Matrix.diag,Fin.sum_univ_one,Subsingleton.elim i 0,Subsingleton.elim j 0]
  rw [eq]
  calc
    _ = V*(Vᴴ*T*V)*Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hh,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]


private lemma sqrt_real {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (ha : 0 ≤ A) :
    cfc Real.sqrt A = CFC.sqrt A := by rw [CFC.sqrt_eq_real_sqrt A ha, cfcₙ_eq_cfc]
theorem pure_fidelity {O : Type} [Fintype O] [DecidableEq O] (x : RSPVector O)
    (T : Matrix O O ℂ) (hT : T.PosSemidef) :
    fidelity (pureDensity x.val) T = (pureDensity x.val*T).trace.re := by
  let P := pureDensity x.val
  let t := (P*T).trace.re
  have hp : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have tp : P.trace=1 := pureTrace x
  have pp : P*P=P := by simpa [P,pureTrace x] using sandwich x.val (1 : Matrix O O ℂ)
  have ht : 0 ≤ (P*T).trace := by
    rw [show P=column x.val*(column x.val)ᴴ from pure_column _,trace_mul_cycle,trace_mul_comm]
    simpa only [← Matrix.mul_assoc] using (hT.conjTranspose_mul_mul_same (column x.val)).trace_nonneg
  have t0 : 0 ≤ t := (Complex.nonneg_iff.mp ht).1
  have tim : (t:ℂ)=(P*T).trace := Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp ht).2)
  have eq : P*T*P = t • P := by change P*T*P=(t:ℂ) • P; rw [tim]; exact sandwich _ _
  have hroot : CFC.sqrt (t • P) = Real.sqrt t • P := by
    apply CFC.sqrt_unique _ (smul_nonneg (Real.sqrt_nonneg _) hp.nonneg)
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,Real.mul_self_sqrt t0,pp]
  change (cfc Real.sqrt (cfc Real.sqrt P*T*cfc Real.sqrt P)).trace.re^2=t
  rw [sqrt_real P hp.nonneg,CFC.sqrt_unique pp hp.nonneg,eq,sqrt_real _ (smul_nonneg t0 hp.nonneg),hroot]
  simp [trace_smul,tp,Real.sq_sqrt t0]

private theorem wordNorm {m a b : ℕ} (E : BipartiteEnsemble m a b) (n : ℕ) (w : Fin n → Fin m) :
    ‖bipWord E n w‖=1 := by
  have each (t : Fin n) : ∑ z,‖(E.state (w t)).val z‖^2=1 := by
    rw [← EuclideanSpace.norm_sq_eq,show ‖(E.state (w t)).val‖=1 from (E.state (w t)).property,one_pow]
  let e : ((Fin n → Fin a) × (Fin n → Fin b)) ≃ (Fin n → Fin a × Fin b) := Equiv.arrowProdEquivProdArrow _ _ _ |>.symm
  have h : ‖bipWord E n w‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ x : (Fin n → Fin a) × (Fin n → Fin b),‖∏ t,(E.state (w t)).val (x.1 t,x.2 t)‖^2)=1
    rw [← e.symm.sum_comp]
    change (∑ z : Fin n → Fin a × Fin b, ‖∏ t,(E.state (w t)).val (z t)‖^2) = 1
    simp_rw [norm_prod,← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun t z => ‖(E.state (w t)).val z‖^2)]
    simp [each]
  nlinarith [norm_nonneg (bipWord E n w)]

private theorem tensor_kraus {S A B : Type} [Fintype S] [Fintype A] [Fintype B] [DecidableEq S]
    (X : Matrix (S × S) (S × S) ℂ) (M : Matrix A S ℂ) (N : Matrix B S ℂ)
    (u v : A × B) :
    ((M ⊗ₖ N)*X*(M ⊗ₖ N)ᴴ) u v =
    ∑ x, ∑ y, X x y * (M u.1 x.1 * star (M v.1 y.1)) * (N u.2 x.2 * star (N v.2 y.2)) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,Finset.sum_mul,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [star_mul]; ring
private theorem unit_entry {S A : Type} [Fintype S] [DecidableEq S]
    (M : Matrix A S ℂ) (a b : A) (x y : S) :
    (M * single x y (1:ℂ) * Mᴴ) a b = M a x * star (M b y) := by
  simp [Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply,ite_and,ite_mul,mul_ite]
private theorem reorder {U V L K : Type} [Fintype U] [Fintype V] [Fintype L] [Fintype K]
    (f : U → V → L → K → ℂ) :
    (∑ u,∑ v,∑ k,∑ l,f u v l k) = ∑ l,∑ k,∑ u,∑ v,f u v l k := by
  calc
    _ = ∑ z : U × V,∑ j : L × K,f z.1 z.2 j.1 j.2 := by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => Finset.sum_comm))
    _ = ∑ j : L × K,∑ z : U × V,f z.1 z.2 j.1 j.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]
theorem output_pos {I A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (P : BipartiteCode I A B) (i : I) : (P.output i).PosSemidef := by
  classical
  letI : Nonempty (Fin P.S) := ⟨⟨0,P.Spos⟩⟩
  let X := pureDensity (finiteMaxEntangled (Fin P.S))
  have xp : X.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  apply posSemidef_sum
  intro j _
  obtain ⟨k,N,_,hn⟩ := P.channel j
  let M := P.alice i j
  have hp : (∑ l, ∑ q, (M l ⊗ₖ N q)*X*(M l ⊗ₖ N q)ᴴ).PosSemidef :=
    posSemidef_sum _ (fun l _ => posSemidef_sum _ (fun q _ => xp.mul_mul_conjTranspose_same _))
  apply (show _ = (∑ l, ∑ q, (M l ⊗ₖ N q)*X*(M l ⊗ₖ N q)ᴴ) from ?_) ▸ hp
  ext u v
  change (∑ x : Fin P.S × Fin P.S, ∑ y : Fin P.S × Fin P.S, X x y *
    krausApply M (single x.1 y.1 1) u.1 v.1 * P.bob j (single x.2 y.2 1) u.2 v.2) = _
  simp only [hn,krausApply,Matrix.sum_apply,unit_entry,tensor_kraus,Finset.mul_sum,Finset.sum_mul]
  -- Collect the four finite sums in matrix-unit order.
  exact reorder (fun x y l q => X x y * (M l u.1 x.1 * star (M l v.1 y.1)) * (N q u.2 x.2 * star (N q v.2 y.2)))
/-- The partial-trace inequality of QAlgorithms.Papers.Independent.Claimed50.P12.lemmaB_4. -/
def FidelityDPI : Prop := ∀ {D E : Type} [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E] [Nonempty D] [Nonempty E]
    (rho sigma : Matrix (D × E) (D × E) ℂ), rho.PosSemidef → sigma.PosSemidef →
    rootFidelity rho sigma ≤ rootFidelity (traceRight rho) (traceRight sigma)

theorem overlap_le_marginal {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (dpi : FidelityDPI) (psi : RSPVector (A × B))
    (T : Matrix (A × B) (A × B) ℂ) (ht : T.PosSemidef) :
    (pureDensity psi.val*T).trace.re ≤ fidelity (traceLeft (pureDensity psi.val)) (traceLeft T) := by
  let e := Equiv.prodComm B A
  let y : EuclideanSpace ℂ (B × A) := WithLp.toLp 2 (fun z => psi.val (e z))
  have yn : ‖y‖=1 := by
    have q : ‖y‖^2=‖psi.val‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact e.sum_comp (fun z => ‖psi.val z‖^2)
    rw [psi.property,one_pow] at q
    nlinarith [norm_nonneg y]
  let Y := pureDensity y
  let Z := T.submatrix e e
  have yp : Y.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have zp : Z.PosSemidef := ht.submatrix e
  have h := dpi Y Z yp zp
  have low : 0 ≤ rootFidelity Y Z := by
    let U := cfc Real.sqrt Y
    have hu : 0 ≤ U := by rw [show U=cfc Real.sqrt Y from rfl,sqrt_real Y yp.nonneg]; exact CFC.sqrt_nonneg _
    have hp : (U*Z*U).PosSemidef := by
      simpa [(Matrix.nonneg_iff_posSemidef.mp hu).1.eq] using zp.mul_mul_conjTranspose_same U
    change 0 ≤ (cfc Real.sqrt (U*Z*U)).trace.re
    rw [sqrt_real _ hp.nonneg]
    exact (Complex.nonneg_iff.mp ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).trace_nonneg)).1
  have f := pow_le_pow_left₀ low h 2
  change fidelity Y Z ≤ fidelity (traceLeft (pureDensity psi.val)) (traceLeft T) at f
  rw [show fidelity Y Z=(Y*Z).trace.re from pure_fidelity (⟨y,yn⟩ : RSPVector _) Z zp] at f
  apply le_trans (le_of_eq ?_) f
  apply congrArg Complex.re
  change (pureDensity psi.val*T).trace =
    ((pureDensity psi.val).submatrix e e * T.submatrix e e).trace
  rw [submatrix_mul_equiv]
  exact (e.sum_comp (fun z => (pureDensity psi.val*T) z z)).symm

theorem global_le_marginal {m a b : ℕ} (ha : 0<a) (hb : 0<b) (E : BipartiteEnsemble m a b)
    (dpi : FidelityDPI) (n : ℕ) (P : BipartiteCode (Fin n → Fin m) (Fin n → Fin a) (Fin n → Fin b)) :
    bipAverage E n P ≤ marginalAverageFidelity E n P := by
  letI : NeZero a := ⟨ha.ne'⟩
  letI : NeZero b := ⟨hb.ne'⟩
  apply Finset.sum_le_sum; intro w _
  apply mul_le_mul_of_nonneg_left (overlap_le_marginal dpi
    (⟨bipWord E n w,wordNorm E n w⟩ : RSPVector _) (P.output w) (output_pos P w))
  exact Finset.prod_nonneg (fun t _ => E.nonneg (w t))
end CQPreparation
end

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder NNReal ENNReal

open MeasureTheory ProbabilityTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P54

open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

open QAlgorithms.Papers.Independent.Claimed50.P38 (tensorSuperop)

/-- Section VI.C, PDF p.13: the preparation scheme simultaneously approximates the chosen
purifications and the receiver's mixed-state ensemble at Holevo cbit rate. This is a fixed-law
average-fidelity assertion, not a diamond-norm simulation claim. -/
theorem cq_reverse_shannon_of_corner {m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (E : BipartiteEnsemble m a b) (dpi : CQPreparation.FidelityDPI)
    (corner : BipartiteAchievable E (bobHolevo E) (bobAverageEntropy E)) :
    ∀ eps : ℝ, 0 < eps → ∀ delta : ℝ, 0 < delta →
      ∃ nzero : ℕ, 0 < nzero ∧ ∀ n ≥ nzero,
        ∃ P : BipartiteCode (Fin n → Fin m) (Fin n → Fin a) (Fin n → Fin b),
          1 - eps ≤ bipAverage E n P ∧ 1 - eps ≤ marginalAverageFidelity E n P ∧
          Real.logb 2 P.K / n ≤ bobHolevo E + delta ∧
          Real.logb 2 P.S / n ≤ bobAverageEntropy E + delta := by
  intro eps he delta hd
  obtain ⟨n0,hn0,h⟩ := corner.2.2 eps he delta hd
  refine ⟨n0,hn0,?_⟩; intro n hn
  obtain ⟨P,hg,hk,hs⟩ := h n hn
  exact ⟨P,hg,hg.trans (CQPreparation.global_le_marginal ha hb E dpi n P),hk,hs⟩

end QAlgorithms.Papers.Independent.Intakenext100.P54

end

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder NNReal ENNReal

open MeasureTheory ProbabilityTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P54

open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

open QAlgorithms.Papers.Independent.Claimed50.P38 (tensorSuperop)

/-- At fixed source law the simultaneous global/marginal coding assertion is
equivalent to achievability at the advertised Holevo/entropy corner. -/
theorem cq_reverse_shannon_iff_corner {m a b : ℕ} (ha : 0<a) (hb : 0<b)
    (E : BipartiteEnsemble m a b) (dpi : CQPreparation.FidelityDPI) :
    (∀ eps : ℝ, 0 < eps → ∀ delta : ℝ, 0 < delta →
      ∃ nzero : ℕ, 0 < nzero ∧ ∀ n ≥ nzero,
        ∃ P : BipartiteCode (Fin n → Fin m) (Fin n → Fin a) (Fin n → Fin b),
          1 - eps ≤ bipAverage E n P ∧ 1 - eps ≤ marginalAverageFidelity E n P ∧
          Real.logb 2 P.K / n ≤ bobHolevo E + delta ∧
          Real.logb 2 P.S / n ≤ bobAverageEntropy E + delta) ↔ BipartiteAchievable E (bobHolevo E) (bobAverageEntropy E) := by
  constructor
  · intro codes
    have rates (δ : ℝ) (hδ : 0<δ) : 0 ≤ bobHolevo E + δ ∧ 0 ≤ bobAverageEntropy E + δ := by
      obtain ⟨n,hn,h⟩ := codes 1 zero_lt_one δ hδ
      obtain ⟨P,_,_,hr,he⟩ := h n le_rfl
      have nn (k : ℕ) (hk : 0<k) : 0 ≤ Real.logb 2 k / n :=
        div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)) (by positivity)
      exact ⟨(nn P.K P.Kpos).trans hr,(nn P.S P.Spos).trans he⟩
    have r : 0 ≤ bobHolevo E := by
      by_contra! bad
      have := (rates (-bobHolevo E/2) (by linarith)).1
      linarith
    have e : 0 ≤ bobAverageEntropy E := by
      by_contra! bad
      have := (rates (-bobAverageEntropy E/2) (by linarith)).2
      linarith
    refine ⟨r,e,?_⟩
    intro eps he δ hd
    obtain ⟨n,hn,h⟩ := codes eps he δ hd
    refine ⟨n,hn,?_⟩; intro k hk
    obtain ⟨P,hg,_,hr,ht⟩ := h k hk
    exact ⟨P,hg,hr,ht⟩
  · exact cq_reverse_shannon_of_corner ha hb E dpi
end QAlgorithms.Papers.Independent.Intakenext100.P54
end
end

open QAlgorithms.Papers.Independent.Intakenext100.P54

theorem solution {m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (E : BipartiteEnsemble m a b) :
    ∀ eps : ℝ, 0 < eps → ∀ delta : ℝ, 0 < delta →
      ∃ nzero : ℕ, 0 < nzero ∧ ∀ n ≥ nzero,
        ∃ P : BipartiteCode (Fin n → Fin m) (Fin n → Fin a) (Fin n → Fin b),
          1 - eps ≤ bipAverage E n P ∧ 1 - eps ≤ marginalAverageFidelity E n P ∧
          Real.logb 2 P.K / n ≤ bobHolevo E + delta ∧
          Real.logb 2 P.S / n ≤ bobAverageEntropy E + delta := by
  apply cq_reverse_shannon_of_corner ha hb E _ (completedCorner ha hb E)
  intro D T _ _ _ _ _ _ rho sigma hr hs
  exact PartialTraceFidelity.root_fidelity_partial_trace rho sigma hr hs
