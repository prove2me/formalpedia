-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P63.approximateMajorization
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T04:38:24.660407+00:00
-- url     : https://prove2.me/submissions/5cbf516d-dd92-4c90-a992-7160b2cc97fe

import Theorems.hex_65.hex_5d.Thm_QAlgorithms_Papers_Independent_Information100_P63_iidReference
import Theorems.hex_41.hex_37.Thm_QAlgorithms_Papers_Independent_Information100_P63_logDeterminantOrdering
import Definitions.hex_25.hex_7e.Def_QAlgorithms_Papers_Independent_Information100_P63
noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open Filter MeasureTheory

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63

attribute [local instance] Classical.propDecidable Classical.decEq

open Matrix
namespace Depol
variable {d n : ℕ} {p : ℝ}
set_option maxHeartbeats 1200000

lemma params (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    0 < beta d p ∧ 0 ≤ beta d p + (1-p)*d ∧ 0 < alpha d p := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  have h2 : (0:ℝ) < (d:ℝ)^2 - 1 := by nlinarith
  have b := (le_div_iff₀ h2).mp hm
  have hc : 0 ≤ beta d p + (1-p)*d := by
    unfold beta
    field_simp
    nlinarith
  refine ⟨div_pos hp hd',hc,?_⟩
  unfold alpha
  field_simp
  nlinarith [mul_pos hp (show (0:ℝ) < (d:ℝ)-1 by linarith)]

def choi (hd : 0 < d) (p : ℝ) : Mat (Fin d × Fin d) :=
  fun a b => QuditFidelity.depolarizingMap d hd p (single a.1 b.1 1) a.2 b.2

lemma tr (i j : Fin d) : (single i j (1:ℂ)).trace = if i = j then 1 else 0 := by
  simp [trace,single_apply,ite_and,eq_comm]

lemma cp (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    (choi (by omega : 0 < d) p).PosSemidef := by
  let v : Fin d × Fin d → ℂ := fun a => if a.1 = a.2 then 1 else 0
  let W := vecMulVec v (star v)
  have hw : W.PosSemidef := posSemidef_vecMulVec_self_star v
  have ww : W * W = (d:ℂ) • W := by
    have hv : star v ⬝ᵥ v = (d:ℂ) := by
      simp [dotProduct,Fintype.sum_prod_type,v]
    unfold W
    rw [vecMulVec_mul_vecMulVec,hv]
    ext i j
    simp [mul_left_comm]
  let P := (d:ℂ)⁻¹ • W
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have pp : P * P = P := by
    unfold P
    rw [smul_mul_assoc,mul_smul_comm,ww,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ dn,mul_one]
  have ph : P.PosSemidef := hw.smul (by simpa using Complex.zero_le_real.mpr (inv_nonneg.mpr dp.le) : (0:ℂ) ≤ (d:ℂ)⁻¹)
  have qh : (1-P).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (1-P)
    rwa [conjTranspose_sub,conjTranspose_one,ph.isHermitian.eq,sub_mul,one_mul,mul_sub,mul_one,pp,sub_self,sub_zero] at h
  obtain ⟨hb,hc,_⟩ := params hd hp hm
  have ident : choi (by omega : 0 < d) p =
      (beta d p : ℂ) • (1-P) + ((beta d p + (1-p)*d : ℝ):ℂ) • P := by
    have e : choi (by omega : 0 < d) p = (beta d p : ℂ) • (1 : Mat (Fin d × Fin d)) +
        ((1-p:ℝ):ℂ) • W := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [choi,QuditFidelity.depolarizingMap,tr,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply,single_apply,W,vecMulVec_apply,Pi.star_apply,v,beta,Prod.mk.injEq]
      split_ifs <;> simp <;> grind
    rw [e,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,smul_sub,add_smul,
      show ((↑(1-p:ℝ):ℂ) * d) • P = ((1-p:ℝ):ℂ) • W by
        unfold P; rw [smul_smul,mul_assoc,mul_inv_cancel₀ dn,mul_one]]
    abel
  rw [ident]
  exact (qh.smul (Complex.zero_le_real.mpr hb.le)).add (ph.smul (Complex.zero_le_real.mpr hc))

abbrev Reg (d n : ℕ) := Fin n → Fin d

lemma outPSD (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d)
    (X : Mat (Reg d n)) (hX : X.PosSemidef) : (depolarizingN d n p X).PosSemidef := by
  have hd' : 0 < d := by omega
  let L := Reg d n × Reg d n
  let J (s : Finset (Fin n)) : Mat L := Matrix.of fun a b => X a.1 b.1 *
    ∏ i ∈ s, choi hd' p (a.1 i,a.2 i) (b.1 i,b.2 i)
  have hj (s : Finset (Fin n)) : (J s).PosSemidef := by
    induction s using Finset.induction_on with
    | empty =>
      have ez : J ∅ = X.submatrix Prod.fst Prod.fst := by ext; simp [J]
      rw [ez]; exact hX.submatrix _
    | @insert i s hi ih =>
      have he : J (insert i s) = J s ⊙ (choi hd' p).submatrix
          (fun a : L => (a.1 i,a.2 i)) (fun a : L => (a.1 i,a.2 i)) := by
        ext a b
        rw [hadamard_apply,submatrix_apply]
        simp only [J,of_apply,Finset.prod_insert hi]
        ring
      rw [he]
      exact ih.hadamard ((cp hd hp hm).submatrix _)
  let B : Matrix L (Reg d n) ℂ := Matrix.of fun a b => if a.2 = b then 1 else 0
  have eq : depolarizingN d n p X = Bᴴ * J Finset.univ * B := by
    ext i j
    simp only [Matrix.mul_apply,conjTranspose_apply]
    simp [depolarizingN,hd',piSuperop,B,J,L,
      Fintype.sum_prod_type,choi]
    exact Finset.sum_comm
  rw [eq]
  exact (hj _).conjTranspose_mul_mul_same B

lemma outTrace (hd : 0 < d) (X : Mat (Reg d n)) (hX : X.trace = 1) :
    (depolarizingN d n p X).trace = 1 := by
  have e (i j : Fin d) : ∑ y, choi hd p (i,y) (j,y) = if i = j then 1 else 0 := by
    change (QuditFidelity.depolarizingMap d hd p (single i j 1)).trace = _
    rw [QuditFidelity.depolarizingMap,trace_add,trace_smul,trace_smul,trace_one,tr,Fintype.card_fin]
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    split <;> push_cast <;> simp [smul_eq_mul,hd']
  have g (x y : Reg d n) : ∑ z : Reg d n, ∏ i, choi hd p (x i,z i) (y i,z i) =
      if x = y then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i j => choi hd p (x i,j) (y i,j))]
    simp_rw [e]
    split_ifs with h
    · simp [h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [depolarizingN,dif_pos hd]
  change (∑ z : Reg d n, ∑ x, ∑ y, X x y * ∏ i, choi hd p (x i,z i) (y i,z i)) = 1
  rw [Finset.sum_comm,← hX]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,g]
  simp

def wt (d : ℕ) (p : ℝ) (j : Fin d) := if j.val = 0 then alpha d p else beta d p
def base (d : ℕ) (p : ℝ) : Mat (Fin d) := diagonal fun j => (wt d p j : ℂ)

lemma baseState (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    IsDensityMatrix (base d p) := by
  obtain ⟨hb,_,ha⟩ := params hd hp hm
  have hd' : 0 < d := by omega
  haveI : NeZero d := ⟨hd'.ne'⟩
  refine ⟨PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr ?_),?_⟩
  · unfold wt; split <;> positivity
  have e (j : Fin d) : wt d p j = beta d p + if j = 0 then 1-p else 0 := by
    by_cases hj : j = 0
    · subst j; simp [wt,alpha,beta]; ring
    · have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
      simp [wt,h,hj]
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  simp [base,trace,e,Finset.sum_add_distrib,beta, apply_ite Complex.ofReal]
  field_simp
  ring

lemma rangeEig (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    Set.range (eigen (base d p)) = Set.range (wt d p) := by
  have h := (baseState hd hp hm).1.isHermitian
  have he : eigen (base d p) = h.eigenvalues₀ := by
    funext j
    simp [eigen,ascEigenvalues,h]
  rw [he,← show Set.range h.eigenvalues = Set.range h.eigenvalues₀ from
    EquivLike.range_comp _ _ ,← h.spectrum_real_eq_range_eigenvalues]
  ext x
  rw [← spectrum.algebraMap_mem_iff ℂ,base,spectrum_diagonal]
  simp [Set.mem_range]

lemma varPos (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) (hne : p ≠ 1) :
    0 < informationVariance (base d p) := by
  obtain ⟨hb,_,ha⟩ := params hd hp hm
  have he := rangeEig hd hp hm
  have pos (j) : 0 < eigen (base d p) j := by
    obtain ⟨k,hk⟩ : eigen (base d p) j ∈ Set.range (wt d p) := by rw [← he]; exact Set.mem_range_self j
    rw [← hk,wt]; split <;> positivity
  have ex : ∃ j, -logTwo (eigen (base d p) j) - vnEntropy (base d p) ≠ 0 := by
    by_contra! hc
    have all (i : Fin d) : -logTwo (wt d p i) - vnEntropy (base d p) = 0 := by
      obtain ⟨j,ej⟩ : wt d p i ∈ Set.range (eigen (base d p)) := by rw [he]; exact Set.mem_range_self i
      rw [← ej,hc]
    have a := all ⟨0,by omega⟩
    have b := all ⟨1,by omega⟩
    simp [wt] at a b
    have eq : logTwo (alpha d p) = logTwo (beta d p) := by linarith
    have eq' := Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) ((div_left_inj' (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mp eq)
    unfold alpha beta at eq'
    exact hne (by linarith)
  obtain ⟨j,hj⟩ := ex
  exact Finset.sum_pos' (fun i _ => mul_nonneg (pos i).le (sq_nonneg _))
    ⟨j,Finset.mem_univ _,mul_pos (pos j) (sq_pos_of_ne_zero hj)⟩
end Depol

theorem solution (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp : 0 < p) (hpmax : p ≤ pMax d) (hpone : p ≠ 1) :
    ∃ k : ℝ, 0 < k ∧ ∃ n0 : ℕ, 4 ≤ n0 ∧ ∀ n ≥ n0,
      ∀ X : Mat (Fin n → Fin d), IsDensityMatrix X →
        defect (depolarizingN d n p X) (reference d n p) ≤ defectRate k n := by
  obtain ⟨k,hk,n0,h0,h⟩ := iidReference d (by omega) (Depol.base d p)
    (Depol.baseState hd hp hpmax) (Depol.varPos hd hp hpmax hpone)
  refine ⟨k,hk,n0,h0,?_⟩
  intro n hn X hX
  exact h n hn _ ⟨Depol.outPSD hd hp hpmax X hX.1, Depol.outTrace (by omega) X hX.2⟩
    (fun t ht => logDeterminantOrdering d n hd (by omega) p t hp hpmax ht X hX)

end
