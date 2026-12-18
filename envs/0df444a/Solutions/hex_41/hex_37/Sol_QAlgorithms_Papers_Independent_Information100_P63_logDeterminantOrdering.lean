-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P63.logDeterminantOrdering
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T08:30:12.630188+00:00
-- url     : https://prove2.me/submissions/02a96131-921b-442d-aab3-25f85ac79eaa

import Theorems.hex_b0.hex_6d.Thm_QAlgorithms_Papers_Independent_Information100_P63_blockDeterminant
import Definitions.hex_25.hex_7e.Def_QAlgorithms_Papers_Independent_Information100_P63
noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open Filter MeasureTheory

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63

attribute [local instance] Classical.propDecidable Classical.decEq

open Matrix Finset
namespace Twirl
set_option maxHeartbeats 2000000

variable {d : ℕ}
abbrev Mask (d : ℕ) := Fin d → Fin 4
def avg {K : Type} [Fintype K] (f : K → ℂ) := (∑ i, f i) / (Fintype.card K : ℂ)

lemma constant {K : Type} [Fintype K] [Nonempty K] (z : ℂ) : avg (fun _ : K => z) = z := by
  have n : (Fintype.card K:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := K)).ne'
  simp [avg]

lemma lin {K L : Type} [Fintype K] [Fintype L] (g : K → L → ℂ) :
    avg (fun k => ∑ l, g k l) = ∑ l, avg (fun k => g k l) := by
  unfold avg
  rw [sum_comm,Finset.sum_div]

def z : Fin 4 → ℂ := ![1,Complex.I,-1,-Complex.I]
lemma normZ (i : Fin 4) : z i * conj (z i) = 1 := by
  fin_cases i <;> simp [z]
lemma nextZ (i : Fin 4) : z (i+1) = Complex.I * z i := by
  fin_cases i <;> norm_num [z, Fin.add_def]

def term (a b x y : Fin d) (r : Mask d) :=
  z (r a) * conj (z (r b)) * conj (z (r x)) * z (r y)

lemma shift (a b x y j : Fin d) :
    avg (term a b x y) = ((if a=j then Complex.I else 1) *
      (if b=j then -Complex.I else 1) * (if x=j then -Complex.I else 1) *
      (if y=j then Complex.I else 1)) * avg (term a b x y) := by
  let e : Mask d ≃ Mask d := Equiv.addRight (fun i => if i=j then 1 else 0)
  have h (r : Mask d) (i) : z (e r i) = (if i=j then Complex.I else 1) * z (r i) := by
    change z (r i + if i = j then 1 else 0) = _
    split <;> simp [nextZ]
  unfold avg
  rw [← mul_div_assoc,mul_sum]
  congr 1
  conv_lhs => rw [← e.sum_comp (term a b x y)]
  refine sum_congr rfl fun r _ => ?_
  unfold term
  simp only [h,map_mul,apply_ite (starRingEnd ℂ),map_one,Complex.conj_I]
  ring

lemma van (a b x y : Fin d) (hab : ¬(a=b ∧ x=y)) (hax : ¬(a=x ∧ b=y)) :
    avg (term a b x y) = 0 := by
  have cancel (u : ℂ) (hu : u ≠ 1) (e : avg (term a b x y) = u * avg (term a b x y)) :
      avg (term a b x y) = 0 :=
    (mul_eq_zero.mp (show (u-1)*avg (term a b x y) = 0 by rw [sub_mul,one_mul,← e,sub_self])).resolve_left
      (sub_ne_zero.mpr hu)
  by_cases h : a = b
  · subst b
    have g : y ≠ x := by grind
    apply cancel _ _ (shift a a x y x)
    by_cases v : a=x <;> simp [v,g] <;> norm_num [Complex.ext_iff]
  by_cases f : a = x
  · subst x
    have g : y ≠ b := by grind
    apply cancel _ _ (shift a b a y b)
    simp [h,g]; norm_num [Complex.ext_iff]
  apply cancel _ _ (shift a b x y a)
  by_cases v : y=a <;> simp [v,Ne.symm h,Ne.symm f] <;> norm_num [Complex.ext_iff]

variable {m : ℕ}
def masked (U : Mat (Fin d)) (r : Mask d) : Mat (Fin d) :=
  fun a i => z (r a) * U a i

lemma coeff (hd : 0 < d) (U : Mat (Fin d))
    (flat : ∀ a i, U a i * conj (U a i) = (d:ℂ)⁻¹)
    (a b x y : Fin d) (c : ℂ) :
    (∑ i, avg (fun r => masked U r a i *
      (conj (masked U r x i) * c * masked U r y i) * conj (masked U r b i))) =
    if a=b then (if x=y then c / d else 0)
    else (if x=a ∧ y=b then c / d else 0) := by
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let q := fun i => U a i * conj (U x i) * c * U y i * conj (U b i)
  have e (i) : avg (fun r => masked U r a i *
      (conj (masked U r x i) * c * masked U r y i) * conj (masked U r b i)) =
      avg (term a b x y) * q i := by
    have g (r) : masked U r a i * (conj (masked U r x i) * c * masked U r y i) *
        conj (masked U r b i) = term a b x y r * q i := by
      simp only [masked,term,q,map_mul]; ring
    simp_rw [g]
    unfold avg
    rw [← sum_mul]
    ring
  simp_rw [e]
  have eval (u v : Fin d) : (∑ i : Fin d,
      U u i * conj (U u i) * c * U v i * conj (U v i)) = c/d := by
    simp_rw [mul_assoc (U u _ * _ * c),flat]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  by_cases ab : a=b
  · subst b
    by_cases xy : x=y
    · subst y
      have g : term a a x x = fun _ => 1 := by
        funext r
        unfold term
        rw [normZ,one_mul,mul_comm,normZ]
      simp only [if_true,g,constant,one_mul]
      refine Eq.trans ?_ (eval a x)
      exact sum_congr rfl fun i _ => by unfold q; ring
    · simp [xy,van a a x y (by grind) (by grind)]
  by_cases hh : x=a ∧ y=b
  · obtain ⟨rfl,rfl⟩ := hh
    have g : term x y x y = fun _ => 1 := by
      funext r
      unfold term
      calc
        _ = (z (r x) * conj (z (r x))) * (z (r y) * conj (z (r y))) := by ring
        _ = 1 := by rw [normZ,normZ,one_mul]
    simpa only [if_neg ab,if_true,g,constant,one_mul,and_self,q] using eval x y
  · simp [ab,hh,van a b x y (by grind) (by grind)]

lemma twirl (hd : 0 < d) (U : Mat (Fin d))
    (flat : ∀ a i, U a i * conj (U a i) = (d:ℂ)⁻¹)
    (R : Mat (Fin d × Fin m)) (a b : Fin d) (s t : Fin m) :
    avg (fun r => ∑ i, masked U r a i *
      block (masked U r) R i i s t * conj (masked U r b i)) =
    if a=b then (∑ x, R (x,s) (x,t)) / d else R (a,s) (b,t) / d := by
  simp only [block,mul_sum,sum_mul]
  rw [lin]
  simp_rw [lin]
  rw [sum_comm]
  conv_lhs => arg 2; ext; rw [sum_comm]
  simp_rw [coeff hd U flat]
  split <;> simp [*,ite_and,Finset.sum_div]

lemma rangeCoeff (hd : 2 ≤ d) (p : ℝ) (hp : 0 < p) (hm : p ≤ pMax d) :
    0 < alpha d p ∧ 0 ≤ 1 + ((d:ℝ)-1) * ((1-p)/alpha d p) ∧
    (1-p)/alpha d p ≤ 1 := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have ha : 0 < (d:ℝ)^2-1 := by nlinarith
  have k := (le_div_iff₀ ha).mp hm
  have e : (d:ℝ) * (alpha d p + (d-1 : ℝ)*(1-p)) = d^2 - p*((d:ℝ)^2-1) := by
    unfold alpha
    field_simp
    ring
  have w : 0 ≤ alpha d p + (d-1 : ℝ)*(1-p) :=
    nonneg_of_mul_nonneg_right (by rw [e]; linarith) hd0
  have z : 0 < (d-1 : ℝ) * (p / d) := mul_pos (by linarith) (div_pos hp hd0)
  have pos : 0 < alpha d p := by
    apply pos_of_mul_pos_right _ hd0.le
    unfold alpha at *
    linarith
  refine ⟨pos, ?_, (div_le_iff₀ pos).mpr ?_⟩
  · field_simp
    linarith
  · unfold alpha
    linarith [div_pos hp hd0]

lemma phaseMean (hd : 0 < d) (U : Mat (Fin d))
    (flat : ∀ a i, U a i * conj (U a i) = (d:ℂ)⁻¹)
    (R : Mat (Fin d × Fin m)) (p : ℝ) (a b : Fin d) (s t : Fin m) :
    avg (fun r => phaseDamping p (masked U r) R (a,s) (b,t)) =
      if a=b then ((1-p : ℝ):ℂ)*R (a,s) (b,t) + (beta d p:ℂ)*(∑ x, R (x,s) (x,t))
      else (alpha d p:ℂ)*R (a,s) (b,t) := by
  have h (A B : ℂ) (f : Mask d → ℂ) :
      avg (fun r => A+B*f r) = A+B*avg f := by
    have e := constant (K := Mask d) A
    unfold avg at *
    rw [sum_add_distrib,add_div,e,← mul_sum,mul_div_assoc]
  simp only [phaseDamping, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change avg (fun r => ((1-p : ℝ):ℂ)*R (a,s) (b,t) + (p:ℂ)*(∑ i, masked U r a i * block (masked U r) R i i s t * conj (masked U r b i))) = _
  rw [h,twirl hd U flat]
  unfold beta alpha
  push_cast
  split <;> ring

def weight (q : ℝ) (j k : Fin d) : ℝ :=
  (1-q)/d + if k=j then q else 0

lemma distribution (hd : 2 ≤ d) (p : ℝ) (hp : 0 < p) (hm : p ≤ pMax d) (j : Fin d) :
    (∀ k, 0 ≤ weight ((1-p)/alpha d p) j k) ∧
    ∑ k, weight ((1-p)/alpha d p) j k = 1 := by
  obtain ⟨_,lo,hi⟩ := rangeCoeff hd p hp hm
  have h : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  generalize (1-p)/alpha d p = q at *
  constructor
  · intro k
    unfold weight
    split
    · field_simp
      linarith
    · simp only [add_zero]
      exact div_nonneg (by linarith) h.le
  · simp [weight,sum_add_distrib]
    field_simp
    ring

lemma action (hd : 0 < d) (j : Fin d) (q : ℝ) (v : Mat (Fin d))
    (one : ∀ a, v a j = 1)
    (orth : ∀ a b, ∑ k, v a k * conj (v b k) = if a=b then (d:ℂ) else 0)
    (a b : Fin d) (c : ℂ) :
    (∑ k, (weight q j k : ℂ) * (v a k * c * conj (v b k))) =
      if a=b then c else (q:ℂ)*c := by
  have h : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e (k : Fin d) : (weight q j k : ℂ) * (v a k * c * conj (v b k)) =
      ((1-(q:ℂ))/d*c)*(v a k * conj (v b k)) + if k=j then (q:ℂ)*c else 0 := by
    unfold weight
    by_cases t : k=j
    · subst k
      simp [one]
      ring
    · simp [t]
      ring
  simp_rw [e]
  rw [sum_add_distrib,← mul_sum,orth]
  simp only [sum_ite_eq',mem_univ,if_true]
  split <;> field_simp <;> ring

lemma recover (hd : 2 ≤ d) (p : ℝ) (hp : 0 < p) (hm : p ≤ pMax d)
    (U : Mat (Fin d)) (flat : ∀ a i, U a i * conj (U a i) = (d:ℂ)⁻¹)
    (j : Fin d) (v : Mat (Fin d)) (one : ∀ a, v a j = 1)
    (orth : ∀ a b, ∑ k, v a k * conj (v b k) = if a=b then (d:ℂ) else 0)
    (R : Mat (Fin d × Fin m)) (a b : Fin d) (s t : Fin m) :
    (∑ k, (weight ((1-p)/alpha d p) j k : ℂ) *
      (v a k * avg (fun r => phaseDamping p (masked U r) R (a,s) (b,t)) * conj (v b k))) =
    ((1-p : ℝ):ℂ)*R (a,s) (b,t) +
      if a=b then (beta d p:ℂ)*(∑ x, R (x,s) (x,t)) else 0 := by
  have h : 0 < d := by omega
  rw [action h j _ v one orth,phaseMean h U flat]
  have hne : (alpha d p:ℂ) ≠ 0 := by exact_mod_cast (rangeCoeff hd p hp hm).1.ne'
  by_cases e : a=b
  · simp [e]
  · simp only [if_neg e,add_zero,Complex.ofReal_div]
    field_simp

end Twirl
namespace ShiftDet
open Matrix Finset Real
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] {t : ℝ} {X : Mat I}

lemma scalar (ht : 0 < t) (w x : K → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, w i * log (t + x i) ≤ log (t + ∑ i, w i * x i) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ)
    (fun i _ => hw i) hs (fun i _ => show t + x i ∈ Set.Ioi (0:ℝ) from
      add_pos_of_pos_of_nonneg ht (hx i))
  simpa only [smul_eq_mul,mul_add,sum_add_distrib,← sum_mul,hs,one_mul] using h

lemma spectrum (ht : 0 < t) (h : X.PosSemidef) :
    logDet t X = ∑ i, log (t + h.isHermitian.eigenvalues i) := by
  let u : Mat I := h.isHermitian.eigenvectorUnitary
  have hu : u * uᴴ = 1 := h.isHermitian.eigenvectorUnitary.property.2
  have sp : X = u * diagonal (fun i => (h.isHermitian.eigenvalues i:ℂ)) * uᴴ := by
    have s := h.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at s
    exact s
  have eq : (t:ℂ) • (1 : Mat I) + X = u *
      diagonal (fun i => ((t + h.isHermitian.eigenvalues i : ℝ):ℂ)) * uᴴ := by
    have e : diagonal (fun i => ((t + h.isHermitian.eigenvalues i : ℝ):ℂ)) =
        (t:ℂ) • (1 : Mat I) + diagonal (fun i => (h.isHermitian.eigenvalues i:ℂ)) := by
      ext i j
      simp [diagonal_apply,Matrix.one_apply]
      split <;> simp
    rw [e,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul,hu,← sp]
  have e : u.det * uᴴ.det = 1 := by rw [← det_mul,hu,det_one]
  rw [logDet,eq,det_mul,det_mul,mul_right_comm,e,one_mul,det_diagonal,
    ← Complex.ofReal_prod,Complex.ofReal_re,log_prod]
  exact fun i _ => (add_pos_of_pos_of_nonneg ht (h.eigenvalues_nonneg i)).ne'

def diagAt (u X : Mat I) (i : I) := ((uᴴ * X * u) i i).re

lemma row (u : Mat I) (h : u * uᴴ = 1) (i : I) : ∑ j, Complex.normSq (u i j) = 1 := by
  apply Complex.ofReal_injective
  have e := congrArg (fun A : Mat I => A i i) h
  simpa [Matrix.mul_apply,Complex.ofReal_sum,Complex.mul_conj] using e

lemma column (u : Mat I) (h : uᴴ * u = 1) (j : I) : ∑ i, Complex.normSq (u i j) = 1 := by
  simpa using row uᴴ (by rw [conjTranspose_conjTranspose,h]) j

lemma hadamard (ht : 0 < t) (h : X.PosSemidef)
    (u : Mat I) (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) :
    logDet t X ≤ ∑ i, log (t + diagAt u X i) := by
  let v : Mat I := h.isHermitian.eigenvectorUnitary
  let w := uᴴ * v
  have hv : vᴴ * v = 1 := h.isHermitian.eigenvectorUnitary.property.1
  have hv' : v * vᴴ = 1 := h.isHermitian.eigenvectorUnitary.property.2
  have hw : w * wᴴ = 1 := by
    unfold w
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc v,hv',Matrix.one_mul,hu]
  have hw' : wᴴ * w = 1 := by
    unfold w
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc u,hu',Matrix.one_mul,hv]
  let x := h.isHermitian.eigenvalues
  have sp : X = v * diagonal (fun i => (x i:ℂ)) * vᴴ := by
    have s := h.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at s
    exact s
  have ev (i) : diagAt u X i = ∑ j, Complex.normSq (w i j) * x j := by
    have eq : uᴴ * X * u = w * diagonal (fun j => (x j:ℂ)) * wᴴ := by
      unfold w
      conv_lhs => rw [sp]
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [diagAt,eq,Matrix.mul_apply,Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal,conjTranspose_apply,mul_right_comm]
    simp only [Complex.star_def,Complex.mul_conj,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  calc
    _ = ∑ i, ∑ j, Complex.normSq (w i j) * log (t + x j) := by
      rw [spectrum ht h,sum_comm]
      simp only [← sum_mul,column w hw',one_mul,x]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [ev]
      exact scalar ht _ x (fun _ => Complex.normSq_nonneg _) (row w hw i) h.eigenvalues_nonneg

lemma jensen (ht : 0 < t) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (B : K → Mat I) (hb : ∀ k, (B k).PosSemidef)
    (hx : X.PosSemidef) (eq : X = ∑ k, (w k:ℂ) • B k) :
    ∑ k, w k * logDet t (B k) ≤ logDet t X := by
  let u : Mat I := hx.isHermitian.eigenvectorUnitary
  have l : uᴴ * u = 1 := hx.isHermitian.eigenvectorUnitary.property.1
  have r : u * uᴴ = 1 := hx.isHermitian.eigenvectorUnitary.property.2
  have sp : X = u * diagonal (fun i => (hx.isHermitian.eigenvalues i:ℂ)) * uᴴ := by
    have s := hx.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at s
    exact s
  have lin (i) : ∑ k, w k * diagAt u (B k) i = hx.isHermitian.eigenvalues i := by
    have e : uᴴ * X * u = diagonal (fun j => (hx.isHermitian.eigenvalues j:ℂ)) := by
      conv_lhs => rw [sp]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.one_mul,Matrix.mul_assoc,l,Matrix.mul_one]
    have g := congrArg (fun A : Mat I => (A i i).re) e
    conv at g => lhs; rw [eq]
    simpa [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,
      Complex.re_sum,diagAt] using g
  calc
    _ ≤ ∑ k, w k * ∑ i, log (t + diagAt u (B k) i) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hadamard ht (hb k) u l r) (hw k)
    _ = ∑ i, ∑ k, w k * log (t + diagAt u (B k) i) := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ _ := by
      rw [spectrum ht hx]
      refine sum_le_sum fun i _ => ?_
      rw [← lin]
      apply scalar ht w (fun k => diagAt u (B k) i) hw hs
      intro k
      exact Complex.re_le_re (((hb k).conjTranspose_mul_mul_same u).diag_nonneg (i := i))
end ShiftDet

namespace ShiftDet
open Matrix Finset Twirl
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] {t c : ℝ}

lemma lower (ht : 0 < t) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (B : K → Mat I) (hb : ∀ k, (B k).PosSemidef)
    (hl : ∀ k, c ≤ logDet t (B k)) (X : Mat I) (eq : X = ∑ k, (w k:ℂ) • B k) :
    X.PosSemidef ∧ c ≤ logDet t X := by
  have hx : X.PosSemidef := by
    rw [eq]
    exact posSemidef_sum _ fun k _ => (hb k).smul (by exact_mod_cast hw k : (0:ℂ) ≤ (w k:ℂ))
  refine ⟨hx,le_trans ?_ (jensen ht w hw hs B hb hx eq)⟩
  calc
    _ = ∑ k, w k * c := by rw [← sum_mul,hs,one_mul]
    _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hl k) (hw k)

lemma mean {K : Type} [Fintype K] [Nonempty K] (ht : 0 < t)
    (B : K → Mat I) (hb : ∀ k, (B k).PosSemidef)
    (hl : ∀ k, c ≤ logDet t (B k)) :
    let M : Mat I := of (fun i j => avg (fun k => B k i j))
    M.PosSemidef ∧ c ≤ logDet t M := by
  have h : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  apply lower ht (fun _ : K => (Fintype.card K:ℝ)⁻¹) (fun _ => by positivity)
    (by simp [h.ne']) B hb hl
  ext i j
  simp [avg,Matrix.sum_apply,← mul_sum,div_eq_inv_mul]

lemma invariant (X u : Mat I) (hu : u * uᴴ = 1) :
    logDet t (u * X * uᴴ) = logDet t X := by
  have eq : (t:ℂ) • (1:Mat I) + u * X * uᴴ = u * ((t:ℂ) • (1:Mat I) + X) * uᴴ := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu]
  have e : u.det * uᴴ.det = 1 := by rw [← det_mul,hu,det_one]
  rw [logDet,eq,det_mul,det_mul,mul_right_comm,e,one_mul,logDet]

variable {d m : ℕ}
def localDep (p : ℝ) (R : Mat (Fin d × Fin m)) : Mat (Fin d × Fin m) :=
  of fun a b => ((1-p : ℝ):ℂ)*R a b +
      if a.1=b.1 then (beta d p:ℂ)*(∑ x, R (x,a.2) (x,b.2)) else 0

lemma transfer (hd : 2 ≤ d) (p : ℝ) (hp : 0 < p) (hm : p ≤ pMax d) (ht : 0 < t)
    (U : Mat (Fin d)) (flat : ∀ a i, U a i * conj (U a i) = (d:ℂ)⁻¹)
    (j : Fin d) (v : Mat (Fin d)) (one : ∀ a, v a j = 1)
    (unit : ∀ a k, v a k * conj (v a k) = 1)
    (orth : ∀ a b, ∑ k, v a k * conj (v b k) = if a=b then (d:ℂ) else 0)
    (R : Mat (Fin d × Fin m))
    (pos : ∀ r, (phaseDamping p (masked U r) R).PosSemidef)
    (bound : ∀ r, c ≤ logDet t (phaseDamping p (masked U r) R)) :
    (localDep p R).PosSemidef ∧ c ≤ logDet t (localDep p R) := by
  let B := fun r => phaseDamping p (masked U r) R
  let M : Mat (Fin d × Fin m) := of (fun a b => avg (fun r => B r a b))
  have hM : M.PosSemidef ∧ c ≤ logDet t M := mean ht B pos bound
  let V := fun k => diagonal (fun a : Fin d × Fin m => v a.1 k)
  have hu (k) : V k * (V k)ᴴ = 1 := by
    ext a b
    unfold V
    rw [Matrix.diagonal_mul,conjTranspose_apply]
    by_cases h : a=b
    · subst b; simp [unit]
    · simp [h,Ne.symm h]
  obtain ⟨hw,hs⟩ := distribution hd p hp hm j
  apply lower ht _ hw hs (fun k => V k * M * (V k)ᴴ)
    (fun k => hM.1.mul_mul_conjTranspose_same _) (fun k => by rw [invariant M _ (hu k)]; exact hM.2)
  ext ⟨a,s⟩ ⟨b,l⟩
  simp only [localDep,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Eq.trans (recover hd p hp hm U flat j v one orth R a b s l).symm ?_
  refine sum_congr rfl fun k _ => ?_
  unfold V
  rw [diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rfl
end ShiftDet

namespace ShiftDet
open Matrix Finset Twirl
variable {d m : ℕ}
set_option maxHeartbeats 1200000

def proj (U : Mat (Fin d)) (i : Fin d) : Mat (Fin d × Fin m) :=
  of fun a b => if a.2=b.2 then U a.1 i * conj (U b.1 i) else 0

lemma total (U : Mat (Fin d)) (hu : U * Uᴴ = 1) :
    ∑ i, proj (m:=m) U i = 1 := by
  ext ⟨a,s⟩ ⟨b,t⟩
  have e := congrArg (fun A : Mat (Fin d) => A a b) hu
  by_cases h : s=t
  · simpa [Matrix.sum_apply,proj,Matrix.mul_apply,Matrix.one_apply,h] using e
  · simp [Matrix.sum_apply,proj,h]

lemma entry (U : Mat (Fin d)) (R : Mat (Fin d × Fin m)) (i : Fin d)
    (a b : Fin d × Fin m) :
    (proj (m:=m) U i * R * (proj (m:=m) U i)ᴴ) a b =
    U a.1 i * block U R i i a.2 b.2 * conj (U b.1 i) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,proj,of_apply,Fintype.sum_prod_type,
    apply_ite star,star_zero,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  simp only [block,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp [mul_comm,mul_left_comm]

lemma ident (p : ℝ) (U : Mat (Fin d)) (R : Mat (Fin d × Fin m)) :
    phaseDamping p U R = ((1-p:ℝ):ℂ) • R +
      (p:ℂ) • (∑ i, proj (m:=m) U i * R * (proj (m:=m) U i)ᴴ) := by
  unfold phaseDamping
  congr 2
  ext a b
  simp only [Matrix.sum_apply,entry]

lemma variance {I : Type} [Fintype I] [DecidableEq I] (hd : 0 < d)
    (P : Fin d → Mat I) (hs : ∑ i, P i = 1) (R : Mat I) (hR : R.PosSemidef) :
    ((∑ i, P i * R * (P i)ᴴ) - (d:ℂ)⁻¹ • R).PosSemidef := by
  let A := (d:ℂ)⁻¹ • (1:Mat I)
  have eq : ∑ i, (P i - A) * R * (P i - A)ᴴ =
      (∑ i, P i * R * (P i)ᴴ) - (d:ℂ)⁻¹ • R := by
    have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,sum_sub_distrib,
      ← Matrix.sum_mul,← Matrix.mul_sum,← conjTranspose_sum,hs,conjTranspose_one,Matrix.one_mul,
      Matrix.mul_one,sum_const,card_univ,Fintype.card_fin]
    have hA : Aᴴ = A := by simp [A]
    have e : d • (A * R * A) = (d:ℂ)⁻¹ • R := by
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      unfold A
      rw [Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,
        smul_smul,mul_inv_cancel₀ hn,one_mul]
    rw [hA,e]
    simp [A]
  rw [← eq]
  exact posSemidef_sum _ fun i _ => hR.mul_mul_conjTranspose_same _

lemma dampPSD (hd : 2 ≤ d) (p : ℝ) (hp : 0 < p) (hm : p ≤ pMax d)
    (U : Mat (Fin d)) (hu : U * Uᴴ = 1)
    (R : Mat (Fin d × Fin m)) (hR : R.PosSemidef) :
    (phaseDamping p U R).PosSemidef := by
  have a := (rangeCoeff hd p hp hm).1
  have h := variance (by omega : 0 < d) (fun i => proj U i) (total U hu) R hR
  have eq : phaseDamping p U R = (alpha d p:ℂ) • R +
      (p:ℂ) • ((∑ i, proj U i * R * (proj U i)ᴴ) - (d:ℂ)⁻¹ • R) := by
    rw [ident,alpha,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_natCast,
      div_eq_mul_inv,add_smul,smul_sub,smul_smul]
    abel
  rw [eq]
  exact (hR.smul (Complex.zero_le_real.mpr a.le)).add (h.smul (Complex.zero_le_real.mpr hp.le))

lemma maskUnit (U : Mat (Fin d)) (hu : U * Uᴴ = 1) (r : Mask d) :
    masked U r * (masked U r)ᴴ = 1 := by
  ext a b
  have h := congrArg (fun A : Mat (Fin d) => A a b) hu
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def] at h ⊢
  have e (i) : masked U r a i * conj (masked U r b i) =
      z (r a) * conj (z (r b)) * (U a i * conj (U b i)) := by
    simp only [masked,map_mul]; ring
  simp_rw [e]
  rw [← Finset.mul_sum,h]
  by_cases g : a=b
  · subst b; rw [normZ,one_mul]
  · simp [g]

end ShiftDet

namespace ShiftDet
open Matrix Finset Twirl
variable {d m : ℕ}

lemma clocks (hd : 0 < d) :
    ∃ (j : Fin d) (v : Mat (Fin d)), (∀ a, v a j = 1) ∧
      (∀ a k, v a k * conj (v a k) = 1) ∧
      (∀ a b, ∑ k, v a k * conj (v b k) = if a=b then (d:ℂ) else 0) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hn := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hd.ne'
  have unit (a : ℕ) : ζ^a * conj (ζ^a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hn]
    simp
  let v : Mat (Fin d) := of fun a k => (ζ^a.val)^k.val
  have hv (a k) : v a k * conj (v a k) = 1 := by
    simp only [v,of_apply,← pow_mul,unit]
  refine ⟨⟨0,hd⟩,v,by simp [v],hv,?_⟩
  intro a b
  by_cases h : a=b
  · subst b; simp [hv]
  rw [if_neg h]
  let q := ζ^a.val * conj (ζ^b.val)
  have eq : q^d = 1 := by
    unfold q
    rw [mul_pow,← map_pow,pow_right_comm ζ a.val d,pow_right_comm ζ b.val d,hz.pow_eq_one]
    simp
  have ne : q ≠ 1 := by
    intro e
    apply h
    apply Fin.ext
    apply hz.pow_inj a.isLt b.isLt
    calc
      _ = q * ζ^b.val := by unfold q; rw [mul_assoc,mul_comm (conj _),unit,mul_one]
      _ = _ := by rw [e,one_mul]
  have g : (∑ k ∈ range d, q^k) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr ne)
    rw [geom_sum_mul,eq,sub_self]
  rw [← Fin.sum_univ_eq_sum_range] at g
  simpa only [v,of_apply,q,mul_pow,map_pow] using g

lemma fourier (hd : 0 < d) :
    ∃ U : Mat (Fin d), U * Uᴴ = 1 ∧ ∀ a i, U a i * conj (U a i) = (d:ℂ)⁻¹ := by
  obtain ⟨_,v,_,h,g⟩ := clocks hd
  let c : ℂ := ((Real.sqrt d : ℝ):ℂ)⁻¹
  have sc : c * conj c = (d:ℂ)⁻¹ := by
    unfold c
    rw [map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
  let U : Mat (Fin d) := of fun a k => c * v a k
  have e (a b k) : U a k * conj (U b k) = (d:ℂ)⁻¹ * (v a k * conj (v b k)) := by
    simp only [U,of_apply,map_mul,← sc]; ring
  refine ⟨U,?_,fun a k => by rw [e,h,mul_one]⟩
  ext a b
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,e,← Finset.mul_sum,g,Matrix.one_apply]
  split
  · exact inv_mul_cancel₀ (by exact_mod_cast hd.ne')
  · simp

def BlockBound : Prop := ∀ (d m : ℕ) (_hd : 2 ≤ d) (_hm : 0 < m)
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (_hu : ∀ i j, Complex.normSq ((U : Mat (Fin d)) j i) = 1 / (d : ℝ))
    (R : Mat (Fin d × Fin m)) (_hR : R.PosSemidef) (p t : ℝ)
    (_hp : 0 ≤ p) (_hpmax : p ≤ pMax d) (_ht : 0 < t),
    (1 / (d : ℝ)) * ∑ i : Fin d,
      (logDet t (((d : ℝ) * alpha d p : ℂ) • block (U : Mat (Fin d)) R i i) +
      (d-1 : ℝ) * logDet t (((d : ℝ) * beta d p : ℂ) • block (U : Mat (Fin d)) R i i)) ≤
      logDet t (phaseDamping p (U : Mat (Fin d)) R)

theorem blockStep (detBound : BlockBound) (hd : 2 ≤ d) (hm : 0 < m)
    (p t c : ℝ) (hp : 0 < p) (hpmax : p ≤ pMax d) (ht : 0 < t)
    (R : Mat (Fin d × Fin m)) (hR : R.PosSemidef)
    (ih : ∀ U : Mat (Fin d), U * Uᴴ = 1 →
      (∀ i j, Complex.normSq (U j i) = 1 / (d:ℝ)) → ∀ i,
      c ≤ logDet t (((d : ℝ) * alpha d p : ℂ) • block U R i i) +
      (d-1 : ℝ) * logDet t (((d : ℝ) * beta d p : ℂ) • block U R i i)) :
    (localDep p R).PosSemidef ∧ c ≤ logDet t (localDep p R) := by
  have hd0 : 0 < d := by omega
  obtain ⟨j,v,one,unit,orth⟩ := clocks hd0
  obtain ⟨U,hu,flat⟩ := fourier hd0
  apply transfer hd p hp hpmax ht U flat j v one unit orth R
    (fun r => dampPSD hd p hp hpmax _ (maskUnit U hu r) R hR)
  intro r
  have hg := maskUnit U hu r
  let W : Matrix.unitaryGroup (Fin d) ℂ := ⟨masked U r, mul_eq_one_comm.mp hg, hg⟩
  have hf (i a) : Complex.normSq (masked U r a i) = 1 / (d:ℝ) := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,one_div]
    simp only [masked,map_mul]
    rw [mul_mul_mul_comm,normZ,one_mul,flat]
  refine le_trans ?_ (detBound d m hd hm W hf R hR p t hp.le hpmax ht)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have e : c = (1 / (d:ℝ)) * ∑ _i : Fin d, c := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  conv_lhs => rw [e]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ih _ hg hf i) (by positivity)
end ShiftDet
namespace ShiftDet
open Matrix Finset Real
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] {t : ℝ} {X : Mat I}

lemma detPos (ht : 0 < t) (h : X.PosSemidef) :
    0 < (det ((t:ℂ) • (1:Mat I) + X)).re := by
  let u : Mat I := h.isHermitian.eigenvectorUnitary
  have hu : u * uᴴ = 1 := h.isHermitian.eigenvectorUnitary.property.2
  have sp : X = u * diagonal (fun i => (h.isHermitian.eigenvalues i:ℂ)) * uᴴ := by
    have s := h.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at s
    exact s
  have eq : (t:ℂ) • (1 : Mat I) + X = u *
      diagonal (fun i => ((t + h.isHermitian.eigenvalues i : ℝ):ℂ)) * uᴴ := by
    have e : diagonal (fun i => ((t + h.isHermitian.eigenvalues i : ℝ):ℂ)) =
        (t:ℂ) • (1 : Mat I) + diagonal (fun i => (h.isHermitian.eigenvalues i:ℂ)) := by
      ext i j
      simp [diagonal_apply,Matrix.one_apply]
      split <;> simp
    rw [e,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul,hu,← sp]
  have e : u.det * uᴴ.det = 1 := by rw [← det_mul,hu,det_one]
  rw [eq,det_mul,det_mul,mul_right_comm,e,one_mul,det_diagonal,
    ← Complex.ofReal_prod,Complex.ofReal_re]
  apply prod_pos
  exact fun i _ => (add_pos_of_pos_of_nonneg ht (h.eigenvalues_nonneg i))

lemma scale (ht : 0 < t) (h : X.PosSemidef) (a : ℝ) (ha : 0 < a) :
    logDet t ((a:ℂ) • X) = Fintype.card I * log a + logDet (t/a) X := by
  have e : (t:ℂ) • (1:Mat I) + (a:ℂ) • X = (a:ℂ) • (((t/a:ℝ):ℂ) • (1:Mat I) + X) := by
    rw [smul_add,smul_smul,Complex.ofReal_div,mul_div_cancel₀ _ (by exact_mod_cast ha.ne' : (a:ℂ) ≠ 0)]
  rw [logDet,e,det_smul,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    log_mul (by positivity) (detPos (div_pos ht ha) h).ne',log_pow,logDet]

variable {d m : ℕ}
theorem stepScaled (detBound : BlockBound) (hd : 2 ≤ d) (hm : 0 < m)
    (p t : ℝ) (hp : 0 < p) (hpmax : p ≤ pMax d) (ht : 0 < t)
    (R : Mat (Fin d × Fin m)) (hR : R.PosSemidef)
    (Y : Mat (Fin m)) (hY : Y.PosSemidef)
    (ih : ∀ U : Mat (Fin d), U * Uᴴ = 1 →
      (∀ i j, Complex.normSq (U j i) = 1 / (d:ℝ)) → ∀ i,
      let X := (d:ℂ) • block U R i i
      X.PosSemidef ∧ ∀ s : ℝ, 0 < s → logDet s Y ≤ logDet s X) :
    (localDep p R).PosSemidef ∧
    logDet t ((alpha d p:ℂ) • Y) + (d-1:ℝ) * logDet t ((beta d p:ℂ) • Y)
      ≤ logDet t (localDep p R) := by
  apply blockStep detBound hd hm p t _ hp hpmax ht R hR
  intro U hu hf i
  obtain ⟨hx,hl⟩ := ih U hu hf i
  have h (a : ℝ) (ha : 0 < a) :
      logDet t ((a:ℂ) • Y) ≤ logDet t (((d:ℝ) * a : ℂ) • block U R i i) := by
    rw [Complex.ofReal_natCast,mul_comm (d:ℂ),← smul_smul,scale ht hY a ha,scale ht hx a ha]
    exact add_le_add le_rfl (hl _ (div_pos ht ha))
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact add_le_add (h _ (Twirl.rangeCoeff hd p hp hpmax).1)
    (mul_le_mul_of_nonneg_left (h _ (div_pos hp (by linarith : (0:ℝ) < d))) (by linarith))
end ShiftDet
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
    simp
  let P := (d:ℂ)⁻¹ • W
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have pp : P * P = P := by
    unfold P
    rw [smul_mul_assoc,mul_smul_comm,ww,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ dn,mul_one]
  have ph : P.PosSemidef := hw.smul (by simp : (0:ℂ) ≤ (d:ℂ)⁻¹)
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

def wt (d : ℕ) (p : ℝ) (j : Fin d) := if j.val = 0 then alpha d p else beta d p
def base (d : ℕ) (p : ℝ) : Mat (Fin d) := diagonal fun j => (wt d p j : ℂ)


open Finset ShiftDet
abbrev M (d m : ℕ) := Mat (Fin d × Fin m)
variable {m : ℕ}
def sl (X : M d m) (s t : Fin m) : Mat (Fin d) := of fun a b => X (a,s) (b,t)
def rot (V : Mat (Fin d)) (X : M d m) : M d m :=
  of fun a b => (Vᴴ * sl X a.2 b.2 * V) a.1 b.1
def liftV (V : Mat (Fin d)) : M d m :=
  of fun a b => if a.2=b.2 then V a.1 b.1 else 0

lemma rotate (V : Mat (Fin d)) (X : M d m) :
    rot V X = (liftV V)ᴴ * X * liftV V := by
  ext ⟨a,s⟩ ⟨b,t⟩
  simp only [rot,of_apply,Matrix.mul_apply,conjTranspose_apply,sl,liftV,Fintype.sum_prod_type,
    apply_ite star,star_zero,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,if_true]

lemma lifted (V : Mat (Fin d)) (h : Vᴴ * V = 1) :
    (liftV (m:=m) V)ᴴ * liftV V = 1 := by
  ext ⟨a,s⟩ ⟨b,t⟩
  have g := congrArg (fun A : Mat (Fin d) => A a b) h
  by_cases e : s=t
  · subst t
    simpa [liftV, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using g
  · simp [liftV,Matrix.mul_apply,Fintype.sum_prod_type,e,Ne.symm e]

lemma cov (V : Mat (Fin d)) (h : Vᴴ * V = 1) (X : M d m) (p : ℝ) :
    localDep p (rot V X) = rot V (localDep p X) := by
  have g : V * Vᴴ = 1 := mul_eq_one_comm.mp h
  ext ⟨a,s⟩ ⟨b,t⟩
  have e : sl (localDep p X) s t = ((1-p:ℝ):ℂ) • sl X s t +
      ((beta d p:ℂ)*(sl X s t).trace) • (1 : Mat (Fin d)) := by
    ext i j; simp [sl,localDep,trace,Matrix.one_apply]
  have z : (Vᴴ * sl X s t * V).trace = (sl X s t).trace := by
    rw [trace_mul_cycle,g,Matrix.one_mul]
  change ((1-p:ℝ):ℂ)*(Vᴴ * sl X s t * V) a b +
      (if a=b then (beta d p:ℂ)*(Vᴴ * sl X s t * V).trace else 0) =
      (Vᴴ * sl (localDep p X) s t * V) a b
  rw [e,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,h,z]
  simp [Matrix.one_apply]

def marg (X : M d m) := ∑ s, sl X s s
lemma margPSD (X : M d m) (h : X.PosSemidef) : (marg X).PosSemidef :=
  posSemidef_sum _ fun s _ => h.submatrix (fun i => (i,s))

lemma margTr (X : M d m) : (marg X).trace = X.trace := by
  simp [marg,trace,sl,Matrix.sum_apply,Fintype.sum_prod_type]

lemma normal (X : M d m) (h : IsDensityMatrix X) :
    ∃ V : Mat (Fin d), Vᴴ * V = 1 ∧ ∃ w : Fin d → ℂ,
      marg (rot V X) = diagonal w ∧ ∑ i, w i = 1 := by
  let H := (margPSD X h.1).isHermitian
  let V : Mat (Fin d) := H.eigenvectorUnitary
  have hl : Vᴴ * V = 1 := H.eigenvectorUnitary.property.1
  let w := fun i => (H.eigenvalues i:ℂ)
  have hs : marg X = V * diagonal w * Vᴴ := by
    have z := H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at z
    exact z
  refine ⟨V,hl,w,?_,?_⟩
  · have e : marg (rot V X) = Vᴴ * marg X * V := by
      unfold marg
      rw [Matrix.mul_sum,Matrix.sum_mul]
      rfl
    rw [e,hs,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.one_mul,
      Matrix.mul_assoc,hl,Matrix.mul_one]
  · have e := (margTr X).trans h.2
    rw [hs,trace_mul_cycle,hl,Matrix.one_mul,trace_diagonal] at e
    exact e

def compress (U : Mat (Fin d)) (X : M d m) (i : Fin d) :=
  (d:ℂ) • block U X i i

lemma blk (U : Mat (Fin d)) (X : M d m) (i : Fin d) (s t : Fin m) :
    block U X i i s t = (Uᴴ * sl X s t * U) i i := by
  simp only [block,Matrix.mul_apply,conjTranspose_apply,sl,of_apply,Complex.star_def,Finset.sum_mul]
  exact Finset.sum_comm

lemma blockPos (U : Mat (Fin d)) (i : Fin d) (X : M d m) (h : X.PosSemidef) :
    (compress U X i).PosSemidef := by
  have e : block U X i i = (rot U X).submatrix (fun s => (i,s)) (fun s => (i,s)) := by
    ext s t
    exact blk U X i s t
  unfold compress
  rw [e,rotate]
  exact ((h.conjTranspose_mul_mul_same _).submatrix _).smul
    (by exact_mod_cast (Complex.zero_le_real.mpr (Nat.cast_nonneg (α:=ℝ) d)))

lemma compressState (hd : 0 < d) (X : M d m) (h : X.PosSemidef)
    (w : Fin d → ℂ) (hw : marg X = diagonal w) (hs : ∑ i, w i = 1)
    (U : Mat (Fin d)) (hf : ∀ i j, Complex.normSq (U j i) = 1/(d:ℝ)) (i : Fin d) :
    IsDensityMatrix (compress U X i) := by
  refine ⟨blockPos U i X h,?_⟩
  have e : (block U X i i).trace = (Uᴴ * marg X * U) i i := by
    simp only [trace,diag_apply,blk,marg,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  rw [compress,trace_smul,e,hw,Matrix.mul_apply,smul_eq_mul]
  have a (j) : (Uᴴ * diagonal w) i j * U j i = (d:ℂ)⁻¹ * w j := by
    rw [Matrix.mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,
      mul_comm (conj _),Complex.mul_conj,hf,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast,one_div]
  simp_rw [a]
  rw [← Finset.mul_sum,hs,mul_one,mul_inv_cancel₀ (by exact_mod_cast hd.ne')]

def G (e : Fin m ≃ Reg d n) (hd : 0 < d) (p : ℝ) (x y s t : Fin m) :=
  ∏ i, choi hd p (e x i,e s i) (e y i,e t i)
def part (e : Fin m ≃ Reg d n) (hd : 0 < d) (p : ℝ) (X : M d m) : M d m :=
  of fun a b => ∑ x, ∑ y, X (a.1,x) (b.1,y) * G e hd p x y a.2 b.2
def tailMap (e : Fin m ≃ Reg d n) (hd : 0 < d) (p : ℝ) (X : Mat (Fin m)) : Mat (Fin m) :=
  of fun s t => ∑ x, ∑ y, X x y * G e hd p x y s t

lemma slpart (e : Fin m ≃ Reg d n) (hd : 0 < d) (p : ℝ) (X : M d m) (s t) :
    sl (part e hd p X) s t = ∑ x, ∑ y, G e hd p x y s t • sl X x y := by
  ext a b
  simp [sl,part,Matrix.sum_apply,mul_comm]

lemma partRot (e : Fin m ≃ Reg d n) (hd : 0 < d) (p : ℝ) (X : M d m) (V : Mat (Fin d)) :
    rot V (part e hd p X) = part e hd p (rot V X) := by
  ext ⟨a,s⟩ ⟨b,t⟩
  simp only [rot,of_apply,slpart,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simp [part,sl,mul_comm]

lemma partComp (e : Fin m ≃ Reg d n) (hd : 0 < d) (p : ℝ) (X : M d m)
    (U : Mat (Fin d)) (i : Fin d) :
    compress U (part e hd p X) i = tailMap e hd p (compress U X i) := by
  ext s t
  simp only [compress,tailMap,of_apply,Matrix.smul_apply,smul_eq_mul,blk,slpart,
    Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,Finset.mul_sum]
  simp [mul_comm,mul_assoc]

lemma partPSD (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d)
    (e : Fin m ≃ Reg d n) (X : M d m) (hX : X.PosSemidef) :
    (part e (by omega) p X).PosSemidef := by
  have hd' : 0 < d := by omega
  let L := (Fin d × Fin m) × Fin m
  let J (s : Finset (Fin n)) : Mat L := Matrix.of fun a b => X a.1 b.1 *
    ∏ i ∈ s, choi hd' p (e a.1.2 i,e a.2 i) (e b.1.2 i,e b.2 i)
  have hj (s : Finset (Fin n)) : (J s).PosSemidef := by
    induction s using Finset.induction_on with
    | empty =>
      have ez : J ∅ = X.submatrix Prod.fst Prod.fst := by ext; simp [J]
      rw [ez]; exact hX.submatrix _
    | @insert i s hi ih =>
      have he : J (insert i s) = J s ⊙ (choi hd' p).submatrix
          (fun a : L => (e a.1.2 i,e a.2 i)) (fun a : L => (e a.1.2 i,e a.2 i)) := by
        ext a b
        rw [hadamard_apply,submatrix_apply]
        simp only [J,of_apply,Finset.prod_insert hi]
        ring
      rw [he]
      exact ih.hadamard ((cp hd hp hm).submatrix _)
  let B : Matrix L (Fin d × Fin m) ℂ := of fun a b => if (a.1.1,a.2) = b then 1 else 0
  have eq : part e hd' p X = Bᴴ * J univ * B := by
    ext ⟨a,s⟩ ⟨b,t⟩
    simp only [Matrix.mul_apply,conjTranspose_apply]
    simp [part,B,J,L,Fintype.sum_prod_type,G,ite_and]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single a (s := univ) (f := fun i => ∑ x, ∑ j, conj (if i = a then if j = s then (1:ℂ) else 0 else 0) * (X (i,x) (b,y) * ∏ k, choi hd' p (e x k,e j k) (e y k,e t k)))]
    · simp [apply_ite (starRingEnd ℂ)]
    · intro i _ hi; simp [hi]
    · simp
  rw [eq]
  exact (hj _).conjTranspose_mul_mul_same B

def join (e : Fin m ≃ Reg d n) : (Fin d × Fin m) ≃ Reg d (n+1) :=
  (Equiv.prodCongr (Equiv.refl _) e).trans (Fin.consEquiv (fun _ => Fin d))

lemma kernel (e : Fin m ≃ Reg d n) (hd : 0 < d) (p : ℝ)
    (a b x y : Fin d × Fin m) :
    (∏ i, choi hd p (join e x i,join e a i) (join e y i,join e b i)) =
      choi hd p (x.1,a.1) (y.1,b.1) * G e hd p x.2 y.2 a.2 b.2 := by
  rw [Fin.prod_univ_succ]
  simp [join,Fin.consEquiv,G]

lemma splitDep (e : Fin m ≃ Reg d n) (hd : 0 < d) (p : ℝ) (X : Mat (Reg d (n+1))) :
    (depolarizingN d (n+1) p X).submatrix (join e) (join e) =
      localDep p (part e hd p (X.submatrix (join e) (join e))) := by
  ext ⟨a,s⟩ ⟨b,t⟩
  let T := X.submatrix (join e) (join e)
  let R := part e hd p T
  rw [submatrix_apply,depolarizingN,dif_pos hd]
  change (∑ x, ∑ y, X x y *
    ∏ i, choi hd p (x i,join e (a,s) i) (y i,join e (b,t) i)) = localDep p R (a,s) (b,t)
  rw [← (join e).sum_comp]
  conv_lhs => arg 2; ext x; rw [← (join e).sum_comp]
  simp_rw [kernel e hd p]
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; arg 2; ext; rw [Fintype.sum_prod_type]
  have merge (i j : Fin d) :
      (∑ x, ∑ y, X (join e (i,x)) (join e (j,y)) *
        (choi hd p (i,a) (j,b) * G e hd p x y s t)) =
        choi hd p (i,a) (j,b) * R (i,s) (j,t) := by
    simp only [R,part,T,of_apply,submatrix_apply,Finset.mul_sum]
    simp [mul_left_comm]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  simp_rw [merge]
  have coef (i j : Fin d) : choi hd p (i,a) (j,b) =
      (if a=b then (if i=j then (beta d p:ℂ) else 0) else 0) +
      (if i=a then (if j=b then ((1-p:ℝ):ℂ) else 0) else 0) := by
    simp only [choi,QuditFidelity.depolarizingMap,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,single_apply,smul_eq_mul,tr,beta]
    split_ifs <;> simp <;> grind
  simp_rw [coef]
  by_cases h : a=b
  · subst b
    simp [add_mul,sum_add_distrib,localDep,← Finset.mul_sum,add_comm]
  · simp [localDep,h]

lemma subLD {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (X : Mat J) (t : ℝ) : logDet t (X.submatrix e e) = logDet t X := by
  have a : (t:ℂ) • (1 : Mat I) + X.submatrix e e =
      reindex e.symm e.symm ((t:ℂ) • (1 : Mat J) + X) := by
    ext i j
    simp [reindex_apply,one_apply]
  rw [logDet,logDet,a,det_reindex_self]

lemma subState {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (X : Mat J) (hX : IsDensityMatrix X) : IsDensityMatrix (X.submatrix e e) :=
  ⟨hX.1.submatrix _,(e.sum_comp (fun i => X i i)).trans hX.2⟩

lemma transport (e : Fin m ≃ Reg d n) (hd : 0 < d) (p : ℝ) (X : Mat (Fin m)) :
    tailMap e hd p X =
      (depolarizingN d n p (X.submatrix e.symm e.symm)).submatrix e e := by
  ext a b
  rw [submatrix_apply,depolarizingN,dif_pos hd]
  simp only [piSuperop,of_apply,submatrix_apply]
  conv_rhs => rw [← e.sum_comp]; arg 2; ext; rw [← e.sum_comp]
  simp only [e.symm_apply_apply]
  rfl

def wtN (d n : ℕ) (p : ℝ) (x : Reg d n) := ∏ i, wt d p (x i)

lemma refDiag (d n : ℕ) (p : ℝ) : reference d n p =
    diagonal (fun x => (wtN d n p x:ℂ)) := by
  ext i j
  simp only [reference,tensorPower,diagonal_apply,prod_ite_zero, mem_univ,forall_true_left,
    wtN,wt,Complex.ofReal_prod,funext_iff]

lemma wtPos (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) (x : Reg d n) :
    0 < wtN d n p x := by
  obtain ⟨h,_,g⟩ := params hd hp hm
  exact prod_pos fun i _ => by unfold wt; split <;> assumption

lemma refPSD (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) (n : ℕ) :
    (reference d n p).PosSemidef := by
  rw [refDiag]
  exact PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (wtPos hd hp hm i).le

lemma ldDiag {I : Type} [Fintype I] [DecidableEq I] (t : ℝ) (ht : 0 < t)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    logDet t (diagonal fun i => (w i:ℂ)) = ∑ i, Real.log (t+w i) := by
  have e : (t:ℂ) • (1:Mat I) + diagonal (fun i => (w i:ℂ)) =
      diagonal (fun i => ((t+w i:ℝ):ℂ)) := by
    ext i j; simp [diagonal_apply,Matrix.one_apply]; split <;> simp
  rw [logDet,e,det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re,
    Real.log_prod (fun i _ => (add_pos ht (hw i)).ne')]

lemma ldRef (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d)
    (e : Fin m ≃ Reg d n) (t : ℝ) (ht : 0 < t) :
    let Y := (reference d n p).submatrix e e
    logDet t (reference d (n+1) p) =
      logDet t ((alpha d p:ℂ) • Y) + (d-1:ℝ) * logDet t ((beta d p:ℂ) • Y) := by
  dsimp only
  have g (a : ℝ) (ha : 0 < a) :
      logDet t ((a:ℂ) • (reference d n p).submatrix e e) =
        ∑ x : Fin m, Real.log (t + a * wtN d n p (e x)) := by
    have eq : (a:ℂ) • (reference d n p).submatrix e e =
        diagonal (fun x => ((a*wtN d n p (e x):ℝ):ℂ)) := by
      rw [refDiag]
      ext i j; simp [diagonal_apply]
    rw [eq,ldDiag t ht _ (fun i => mul_pos ha (wtPos hd hp hm _))]
  obtain ⟨hb,_,ha⟩ := params hd hp hm
  rw [g _ ha,g _ hb,refDiag,ldDiag t ht _ (wtPos hd hp hm),← (join e).sum_comp,Fintype.sum_prod_type]
  have h (i : Fin d) (x : Fin m) : wtN d (n+1) p (join e (i,x)) = wt d p i * wtN d n p (e x) := by
    unfold wtN
    rw [Fin.prod_univ_succ]
    simp [join,Fin.consEquiv]
  simp_rw [h]
  cases d with
  | zero => omega
  | succ d =>
    rw [Fin.sum_univ_succ]
    simp [wt]

lemma zeroCase (hd : 0 < d) (p : ℝ) (X : Mat (Reg d 0)) (hX : IsDensityMatrix X) :
    depolarizingN d 0 p X = reference d 0 p := by
  have h : ∑ i, ∑ j, X i j = 1 := by
    rw [← hX.2,trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_unique]
    exact congrArg (X i) (Subsingleton.elim _ _)
  ext i j
  simpa [depolarizingN,hd,piSuperop,reference,tensorPower] using h

theorem ordering (bd : BlockBound) (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d)
    (n : ℕ) (X : Mat (Reg d n)) (hX : IsDensityMatrix X) (t : ℝ) (ht : 0 < t) :
    logDet t (reference d n p) ≤ logDet t (depolarizingN d n p X) := by
  have hd' : 0 < d := by omega
  induction n generalizing t with
  | zero => rw [zeroCase hd' p X hX]
  | succ n ih =>
    let _ : Nonempty (Fin d) := ⟨⟨0,hd'⟩⟩
    let m := Fintype.card (Reg d n)
    have hpos : 0 < m := Fintype.card_pos
    let e : Fin m ≃ Reg d n := (Fintype.equivFin _).symm
    let A := X.submatrix (join e) (join e)
    have hA : IsDensityMatrix A := subState (join e) X hX
    obtain ⟨V,hv,w,hw,hs⟩ := normal A hA
    have hB : (rot V A).PosSemidef := by
      rw [rotate]; exact hA.1.conjTranspose_mul_mul_same _
    let R := part e hd' p (rot V A)
    have hr : R.PosSemidef := partPSD hd hp hm e _ hB
    let Y := (reference d n p).submatrix e e
    have hy : Y.PosSemidef := (refPSD hd hp hm n).submatrix e
    have he : logDet t (depolarizingN d (n+1) p X) = logDet t (localDep p R) := by
      rw [← subLD (join e),splitDep e hd']
      unfold R
      rw [← partRot, cov V hv,rotate]
      simpa only [conjTranspose_conjTranspose] using (invariant (t:=t) (localDep p (part e hd' p A)) (liftV (m:=m) V)ᴴ (by rw [conjTranspose_conjTranspose, lifted V hv])).symm
    rw [he,ldRef hd hp hm e t ht]
    refine (stepScaled bd hd hpos p t hp hm ht R hr Y hy ?_).2
    intro U _ hf i
    have a := compressState hd' _ hB w hw hs U hf i
    refine ⟨blockPos U i R hr,?_⟩
    intro s h
    change logDet s Y ≤ logDet s (compress U (part e hd' p (rot V A)) i)
    unfold Y
    rw [partComp,transport,subLD,subLD]
    exact ih _ (subState e.symm _ a) s h

end Depol

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (p t : ℝ) (hp : 0 < p) (hpmax : p ≤ pMax d) (ht : 0 < t)
    (X : Mat (Fin n → Fin d)) (hX : IsDensityMatrix X) :
    logDet t (reference d n p) ≤ logDet t (depolarizingN d n p X) := by
  exact Depol.ordering blockDeterminant hd hp hpmax n X hX t ht

end
