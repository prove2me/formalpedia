-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P40.economic_phase_cloner
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-17T00:39:12.001572+00:00
-- url     : https://prove2.me/submissions/6552eb64-8aec-47f7-8927-73af8b3b8c38

import Definitions.hex_71.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P40
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
namespace EconomicProof
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
abbrev BMat := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev KMat := Matrix (Fin 2 × Fin 2) (Fin 2) ℂ

def cdot (z w : ℂ) : ℝ := z.re*w.re+z.im*w.im
def energy (K : KMat) : ℝ := ∑ p, ∑ r, ((K p r).re^2+(K p r).im^2)
def corrA (K : KMat) : ℝ := cdot (K (0,0) 0) (K (1,0) 1)+cdot (K (1,1) 1) (K (0,1) 0)
def corrB (K : KMat) : ℝ := cdot (K (0,0) 0) (K (0,1) 1)+cdot (K (1,1) 1) (K (1,0) 0)
def angles : Fin 4 → ℝ := ![0,Real.pi,Real.pi/2,3*Real.pi/2]
def test : Fin 4 → QMat := ![
  !![(1/2:ℂ),1/2;1/2,1/2], !![(1/2:ℂ),-1/2;-1/2,1/2],
  !![(1/2:ℂ),-Complex.I/2;Complex.I/2,1/2],
  !![(1/2:ℂ),Complex.I/2;-Complex.I/2,1/2]]

def rightLinear : BMat →ₗ[ℂ] QMat where
  toFun := traceRight
  map_add' := by intros; ext i j; simp [traceRight, Finset.sum_add_distrib]
  map_smul' := by intros; ext i j; simp [traceRight]; ring

def leftLinear : BMat →ₗ[ℂ] QMat where
  toFun := traceLeft
  map_add' := by intros; ext i j; simp [traceLeft, Finset.sum_add_distrib]
  map_smul' := by intros; ext i j; simp [traceLeft]; ring

theorem energy_trace (K : KMat) : energy K=(Kᴴ*K).trace.re := by
  norm_num [energy, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
  ring

theorem four_tests (K : KMat) :
    (∑ k : Fin 4, effectProb (test k) (traceRight (K * test k * Kᴴ))) = energy K+2*corrA K ∧
    (∑ k : Fin 4, effectProb (test k) (traceLeft (K * test k * Kᴴ))) = energy K+2*corrB K := by
  constructor <;>
    norm_num [effectProb, test, traceRight, traceLeft, energy, corrA, corrB, cdot,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, map_ofNat] <;> ring

def rho (theta : ℝ) : QMat :=
  !![(1/2:ℂ), (Real.cos theta : ℂ)/2 - (Real.sin theta : ℂ)*Complex.I/2;
     (Real.cos theta : ℂ)/2 + (Real.sin theta : ℂ)*Complex.I/2, (1/2:ℂ)]

theorem equator_density (theta : ℝ) : pureDensity (equator theta)=rho theta := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹)^2=(1/2:ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have he : Complex.exp (Complex.I*(theta:ℂ))=(Real.cos theta:ℂ)+(Real.sin theta:ℂ)*Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hn : (Real.cos theta:ℂ)^2+(Real.sin theta:ℂ)^2=1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq theta
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [equator, pureDensity, rho, he, div_eq_mul_inv,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  all_goals ring_nf
  all_goals simp only [hs, Complex.I_sq]
  all_goals ring_nf
  all_goals linear_combination (1/2:ℂ)*hn


theorem test_eq (k : Fin 4) : pureDensity (equator (angles k))=test k := by
  rw [equator_density]
  have hp : 3*Real.pi/2=Real.pi+Real.pi/2 := by ring
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rho, angles, test, hp, Real.cos_add, Real.sin_add,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

theorem kraus_energy {m : ℕ} (K : Fin m → KMat) (hK : IsKrausFamily K) :
    (∑ k, energy (K k))=2 := by
  calc
    _ = (∑ k, (K k)ᴴ*K k).trace.re := by
      simp only [Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl (fun k _ => energy_trace (K k))
    _ = 2 := by rw [hK]; norm_num [Matrix.trace, Fin.sum_univ_two]

theorem correlations (T : QMat → BMat) (fA fB : ℝ) {m : ℕ} (K : Fin m → KMat)
    (hK : IsKrausFamily K) (hTK : ∀ A, T A=krausApply K A)
    (hf : ∀ a : ℝ, pureFidelity (equator a) (traceRight (T (pureDensity (equator a))))=fA ∧
      pureFidelity (equator a) (traceLeft (T (pureDensity (equator a))))=fB) :
    (∑ k, corrA (K k))=2*fA-1 ∧ (∑ k, corrB (K k))=2*fB-1 := by
  have he := kraus_energy K hK
  have htest (k : Fin 4) :
      effectProb (test k) (traceRight (T (test k)))=fA ∧
      effectProb (test k) (traceLeft (T (test k)))=fB := by
    have hh := hf (angles k)
    simpa only [pureFidelity, test_eq] using hh
  have hr (k : Fin 4) :
      effectProb (test k) (traceRight (T (test k))) =
      ∑ j, effectProb (test k) (traceRight (K j*test k*(K j)ᴴ)) := by
    rw [hTK]
    change effectProb (test k) (rightLinear (∑ j, K j*test k*(K j)ᴴ))=_
    rw [map_sum]
    simp only [effectProb, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rfl
  have hl (k : Fin 4) :
      effectProb (test k) (traceLeft (T (test k))) =
      ∑ j, effectProb (test k) (traceLeft (K j*test k*(K j)ᴴ)) := by
    rw [hTK]
    change effectProb (test k) (leftLinear (∑ j, K j*test k*(K j)ᴴ))=_
    rw [map_sum]
    simp only [effectProb, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rfl
  have ha : 4*fA = ∑ j, (energy (K j)+2*corrA (K j)) := by
    calc
      _ = ∑ k : Fin 4, effectProb (test k) (traceRight (T (test k))) := by simp [fun k => (htest k).1]
      _ = ∑ j, ∑ k : Fin 4, effectProb (test k) (traceRight (K j*test k*(K j)ᴴ)) := by
        simp_rw [hr]; rw [Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl (fun j _ => (four_tests (K j)).1)
  have hb : 4*fB = ∑ j, (energy (K j)+2*corrB (K j)) := by
    calc
      _ = ∑ k : Fin 4, effectProb (test k) (traceLeft (T (test k))) := by simp [fun k => (htest k).2]
      _ = ∑ j, ∑ k : Fin 4, effectProb (test k) (traceLeft (K j*test k*(K j)ᴴ)) := by
        simp_rw [hl]; rw [Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl (fun j _ => (four_tests (K j)).2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at ha hb
  rw [he] at ha hb
  constructor <;> linarith

/-- Real and imaginary coordinates of the three disjoint Kraus coefficient families. -/
def part (z : ℂ) (b : Fin 2) : ℝ := if b=0 then z.re else z.im

theorem kraus_circle {m : ℕ} (K : Fin m → KMat) (hK : IsKrausFamily K) :
    (∑ k, corrA (K k))^2+(∑ k, corrB (K k))^2 ≤ 1 := by
  let C : Fin m × (Fin 2 × Fin 2) → ℝ := fun p =>
    part (if p.2.1=0 then K p.1 (0,0) 0 else K p.1 (1,1) 1) p.2.2
  let A : Fin m × (Fin 2 × Fin 2) → ℝ := fun p =>
    part (if p.2.1=0 then K p.1 (1,0) 1 else K p.1 (0,1) 0) p.2.2
  let B : Fin m × (Fin 2 × Fin 2) → ℝ := fun p =>
    part (if p.2.1=0 then K p.1 (0,1) 1 else K p.1 (1,0) 0) p.2.2
  let SC := ∑ p, C p^2
  let SA := ∑ p, A p^2
  let SB := ∑ p, B p^2
  let SD := ∑ k, ((K k (1,1) 0).re^2+(K k (1,1) 0).im^2+
    (K k (0,0) 1).re^2+(K k (0,0) 1).im^2)
  have hc : 0≤SC := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ha : 0≤SA := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : 0≤SB := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hd : 0≤SD := by dsimp [SD]; positivity
  have he : SC+SA+SB+SD=2 := by
    rw [← kraus_energy K hK]
    dsimp [SC,SA,SB,SD]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, C,A,B,part]
    simp only [show (1:Fin 2)≠0 by decide, if_false]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [energy, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hea : (∑ p, C p*A p) = ∑ k, corrA (K k) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, C,A,part]
    apply Finset.sum_congr rfl
    intro k _
    simp [corrA,cdot]
  have heb : (∑ p, C p*B p) = ∑ k, corrB (K k) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, C,B,part]
    apply Finset.sum_congr rfl
    intro k _
    simp [corrB,cdot]
  have hca := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ C A
  have hcb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ C B
  change (∑ p, C p*A p)^2 ≤ SC*SA at hca
  change (∑ p, C p*B p)^2 ≤ SC*SB at hcb
  rw [hea] at hca
  rw [heb] at hcb
  have hmass : SC+SA+SB≤2 := by linarith
  have hplus : 0≤2+(SC+SA+SB) := by positivity
  have hsq : (SC+SA+SB)^2≤4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hmass) hplus]
  have hprod : SC*(SA+SB)≤1 := by nlinarith [sq_nonneg (SC-(SA+SB))]
  nlinarith

theorem fidelity_circle (T : QMat → BMat) (fA fB : ℝ) (hT : IsChannel T)
    (hf : ∀ a : ℝ, pureFidelity (equator a) (traceRight (T (pureDensity (equator a))))=fA ∧
      pureFidelity (equator a) (traceLeft (T (pureDensity (equator a))))=fB) :
    (2*fA-1)^2+(2*fB-1)^2≤1 := by
  obtain ⟨m,K,hK,hTK⟩ := hT
  obtain ⟨ha,hb⟩ := correlations T fA fB K hK hTK hf
  simpa only [ha,hb] using kraus_circle K hK

theorem upper (theta : ℝ) (h0 : 0≤theta) (h1 : theta≤Real.pi/2)
    (T : QMat → BMat) (fA fB : ℝ) (hT : IsChannel T)
    (hf : ∀ a : ℝ, pureFidelity (equator a) (traceRight (T (pureDensity (equator a))))=fA ∧
      pureFidelity (equator a) (traceLeft (T (pureDensity (equator a))))=fB)
    (hfa : (1+Real.cos theta)/2≤fA) : fB≤(1+Real.sin theta)/2 := by
  have hh := fidelity_circle T fA fB hT hf
  have hc : 0≤Real.cos theta := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],h1⟩
  have hs : 0≤Real.sin theta := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  by_contra hfb
  have hp : 0 < (2*fB-1-Real.sin theta)*(2*fB-1+Real.sin theta) :=
    mul_pos (by linarith) (by linarith)
  have hn : 0 ≤ (2*fA-1-Real.cos theta)*(2*fA-1+Real.cos theta) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [Real.cos_sq_add_sin_sq theta]

end EconomicProof
end QAlgorithms.Papers.Independent.Extend50.P40


namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
namespace EconomicProof
namespace Construction

theorem isometry (theta : ℝ) : (economicMatrix theta)ᴴ*economicMatrix theta=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  all_goals norm_num [economicMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
      -Complex.ofReal_cos,-Complex.ofReal_sin]
  all_goals nlinarith [Real.cos_sq_add_sin_sq theta]

theorem output_marginals (theta : ℝ) (psi : EuclideanSpace ℂ (Fin 2)) :
    traceRight (pureDensity (economicOutput theta psi)) =
      !![psi 0*conj (psi 0)+(Real.sin theta:ℂ)^2*(psi 1*conj (psi 1)),
         (Real.cos theta:ℂ)*(psi 0*conj (psi 1));
         (Real.cos theta:ℂ)*(psi 1*conj (psi 0)),
         (Real.cos theta:ℂ)^2*(psi 1*conj (psi 1))] ∧
    traceLeft (pureDensity (economicOutput theta psi)) =
      !![psi 0*conj (psi 0)+(Real.cos theta:ℂ)^2*(psi 1*conj (psi 1)),
         (Real.sin theta:ℂ)*(psi 0*conj (psi 1));
         (Real.sin theta:ℂ)*(psi 1*conj (psi 0)),
         (Real.sin theta:ℂ)^2*(psi 1*conj (psi 1))] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [traceRight,traceLeft,pureDensity,economicOutput,economicMatrix,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.ext_iff,-Fin.val_eq_zero_iff,
      -Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

theorem bloch_entries (m : Fin 3 → ℝ) : finBlochDensity m =
    !![(((1+m 2)/2:ℝ):ℂ), (m 0:ℂ)/2-(m 1:ℂ)*Complex.I/2;
       (m 0:ℂ)/2+(m 1:ℂ)*Complex.I/2, (((1-m 2)/2:ℝ):ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finBlochDensity,QAlgorithms.Papers.Independent.Renew46.P24.blochDensity,
      QAlgorithms.Papers.Independent.Information100.P10.pauli,pauliX,pauliY,pauliZ,
      Fin.sum_univ_succ,Matrix.one_apply,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> ring

theorem marginal_bloch (theta a : ℝ) :
    traceRight (pureDensity (economicOutput theta (equator a))) =
      finBlochDensity ![Real.cos theta*Real.cos a,Real.cos theta*Real.sin a,Real.sin theta^2] ∧
    traceLeft (pureDensity (economicOutput theta (equator a))) =
      finBlochDensity ![Real.sin theta*Real.cos a,Real.sin theta*Real.sin a,Real.cos theta^2] := by
  have hp (i j : Fin 2) : (equator a) i*conj ((equator a) j)=rho a i j :=
    congrFun (congrFun (equator_density a) i) j
  rw [(output_marginals theta (equator a)).1,(output_marginals theta (equator a)).2,
    bloch_entries,bloch_entries]
  simp_rw [hp]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [rho,pow_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Fin.reduceFinMk,
      Complex.mul_re,Complex.mul_im,-Complex.ofReal_cos,-Complex.ofReal_sin]
    <;> nlinarith [Real.cos_sq_add_sin_sq theta]

theorem fidelity_bloch (eta z a : ℝ) :
    pureFidelity (equator a) (finBlochDensity ![eta*Real.cos a,eta*Real.sin a,z])=(1+eta)/2 := by
  unfold pureFidelity effectProb
  rw [equator_density,bloch_entries]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
  simp [rho,Complex.mul_re,Complex.mul_im,-Complex.ofReal_cos,-Complex.ofReal_sin]
  linear_combination (eta/2)*(Real.cos_sq_add_sin_sq a)

theorem attainment (theta : ℝ) :
    (economicMatrix theta)ᴴ*economicMatrix theta=1 ∧
    ∀ a : ℝ, let psi := equator a
      traceRight (pureDensity (economicOutput theta psi)) =
        finBlochDensity ![Real.cos theta*Real.cos a,Real.cos theta*Real.sin a,Real.sin theta^2] ∧
      traceLeft (pureDensity (economicOutput theta psi)) =
        finBlochDensity ![Real.sin theta*Real.cos a,Real.sin theta*Real.sin a,Real.cos theta^2] ∧
      pureFidelity psi (traceRight (pureDensity (economicOutput theta psi)))=(1+Real.cos theta)/2 ∧
      pureFidelity psi (traceLeft (pureDensity (economicOutput theta psi)))=(1+Real.sin theta)/2 := by
  refine ⟨isometry theta, ?_⟩
  intro a
  dsimp only
  refine ⟨(marginal_bloch theta a).1,(marginal_bloch theta a).2,?_,?_⟩
  · rw [(marginal_bloch theta a).1,fidelity_bloch]
  · rw [(marginal_bloch theta a).2,fidelity_bloch]

end Construction
end EconomicProof
end QAlgorithms.Papers.Independent.Extend50.P40

noncomputable section

open QAlgorithms.Papers.Independent.Extend50.P40

open QAlgorithms

open scoped Matrix ComplexOrder ComplexConjugate BigOperators Topology

open MeasureTheory Filter

open scoped Matrix.Norms.Frobenius

open QAlgorithms.Papers.Independent.Dependency50.P12 (sigma)

open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Support21.P16
  (CloneMap IsBoseInputChannel coherentTensor tensorWithIdentity canonicalCloner
   HasBoseOutput HasBlackCowCoefficient canonicalCoefficient oneMixed)

open QAlgorithms.Papers.Independent.Renew46.P45
  (TensorMat boseProjector siteObservable)

open QAlgorithms.Papers.Independent.Information100.P58 (Word)

/-- II.D.3, PDF p.12 Eqs.(39)–(40): economical optimum; z-bias is retained.
The comparison ranges over all phase-covariant-fidelity quantum channels. -/
theorem solution (theta : ℝ) (h0 : 0 ≤ theta) (h1 : theta ≤ Real.pi / 2) :
    (economicMatrix theta)ᴴ * economicMatrix theta = 1 ∧
    (∀ a : ℝ, let psi := equator a
      traceRight (pureDensity (economicOutput theta psi)) =
        finBlochDensity ![Real.cos theta * Real.cos a, Real.cos theta * Real.sin a, Real.sin theta ^ 2] ∧
      traceLeft (pureDensity (economicOutput theta psi)) =
        finBlochDensity ![Real.sin theta * Real.cos a, Real.sin theta * Real.sin a, Real.cos theta ^ 2] ∧
      pureFidelity psi (traceRight (pureDensity (economicOutput theta psi))) = (1 + Real.cos theta) / 2 ∧
      pureFidelity psi (traceLeft (pureDensity (economicOutput theta psi))) = (1 + Real.sin theta) / 2) ∧
    (∀ (T : Superop (Fin 2) (Fin 2 × Fin 2)) (fA fB : ℝ), IsChannel T →
      (∀ a : ℝ, pureFidelity (equator a) (traceRight (T (pureDensity (equator a)))) = fA ∧
        pureFidelity (equator a) (traceLeft (T (pureDensity (equator a)))) = fB) →
      (1 + Real.cos theta) / 2 ≤ fA → fB ≤ (1 + Real.sin theta) / 2)  := by
  have hc := EconomicProof.Construction.attainment theta
  exact ⟨hc.1,hc.2,EconomicProof.upper theta h0 h1⟩



end

