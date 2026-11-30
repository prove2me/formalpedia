-- Prove2me | Definitions.hex_ff.hex_12.Def_CommutativeRankNC_Approximation_L3_BerkMath
-- name    : CommutativeRankNC_Approximation_L3_BerkMath
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:56:26.966074+00:00
-- url     : https://prove2.me/theorems/ff12cdec-c366-59f9-8b9c-c859440594eb
-- title:
--   Product formula for the reversed characteristic polynomial (Berkowitz)
-- statement:
--   For a square matrix $A$ over a commutative ring, $\det(I-XA)$ equals the product over $i$ of $1-a_{ii}X-\sum_{l\ge0} r_i M_i^l c_i\,X^{l+2}$ modulo $X^{s+1}$, where $M_i$ is the trailing principal submatrix after index $i$ and $r_i,c_i$ its border row and column. This is the division-free formula behind Berkowitz's algorithm.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Mathlib
section
namespace CommutativeRankNC.Approximation.UC.Berk
open PowerSeries
variable {s : ℕ}
def Bm (A : Matrix (Fin s) (Fin s) ℤ) (i : ℕ) : Matrix (Fin s) (Fin s) ℤ :=
  fun u v => if i ≤ u.val ∧ i ≤ v.val then A u v else 0
def Dm (A : Matrix (Fin s) (Fin s) ℤ) (i : ℕ) : Matrix (Fin s) (Fin s) ℤ :=
  fun u v => if i < u.val ∧ i < v.val then A u v else 0
def rv (A : Matrix (Fin s) (Fin s) ℤ) (i : Fin s) : Fin s → ℤ :=
  fun u => if i.val < u.val then A i u else 0
def cv (A : Matrix (Fin s) (Fin s) ℤ) (i : Fin s) : Fin s → ℤ :=
  fun u => if i.val < u.val then A u i else 0
def tval (A : Matrix (Fin s) (Fin s) ℤ) (i : Fin s) (l : ℕ) : ℤ :=
  ∑ w, (∑ u, rv A i u * (Dm A i ^ l) u w) * cv A i w
def qcoef (A : Matrix (Fin s) (Fin s) ℤ) (i : Fin s) (d : ℕ) : ℤ :=
  if d = 0 then 1 else if d = 1 then -A i i else -tval A i (d - 2)
def qps (A : Matrix (Fin s) (Fin s) ℤ) (i : Fin s) : PowerSeries ℤ := PowerSeries.mk (qcoef A i)
noncomputable def detX (M : Matrix (Fin s) (Fin s) ℤ) : PowerSeries ℤ :=
  (1 - (X : PowerSeries ℤ) • M.map (C (R := ℤ))).det
theorem charpolyRev_coe (A : Matrix (Fin s) (Fin s) ℤ) :
    ((A.charpolyRev : Polynomial ℤ) : PowerSeries ℤ) = detX A := by
  unfold Matrix.charpolyRev detX
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
  congr 1
  ext u v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X, Polynomial.coe_C]
  split_ifs <;> simp
noncomputable def Yr (D : Matrix (Fin s) (Fin s) ℤ) : Matrix (Fin s) (Fin s) (PowerSeries ℤ) :=
  fun u v => PowerSeries.mk fun l => (D ^ l) u v
theorem coeff_X_mul' (n : ℕ) (φ : PowerSeries ℤ) :
    coeff n (X * φ) = if n = 0 then 0 else coeff (n - 1) φ := by
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul]
theorem Yr_mul (D : Matrix (Fin s) (Fin s) ℤ) :
    Yr D * (1 - (X : PowerSeries ℤ) • D.map (C (R := ℤ))) = 1 := by
  ext u v n
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub]
  rw [coeff_X_mul']
  have h1 : ∀ m, coeff m ((Yr D * D.map (C (R := ℤ))) u v) = (D ^ m * D) u v := by
    intro m
    simp only [Matrix.mul_apply, map_sum, Matrix.map_apply, Yr]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_comm, coeff_C_mul, coeff_mk, mul_comm]
  rw [h1]
  simp only [Yr, coeff_mk, Matrix.one_apply]
  by_cases hn : n = 0
  · subst hn; simp [Matrix.one_apply]
  · rw [if_neg hn, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), sub_self]
    split_ifs <;> simp [coeff_one, hn]
section step
variable (A : Matrix (Fin s) (Fin s) ℤ) (i : Fin s)
theorem Dm_col (w : Fin s) : Dm A i w i = 0 := by simp [Dm]
theorem Dm_row (w : Fin s) : Dm A i i w = 0 := by simp [Dm]
theorem Dm_pow_col (l : ℕ) (u : Fin s) : (Dm A i ^ l) u i = if l = 0 then (if u = i then 1 else 0) else 0 := by
  cases l with
  | zero => simp [Matrix.one_apply]
  | succ l => simp [pow_succ, Matrix.mul_apply, Dm_col]
theorem Dm_pow_row (l : ℕ) (w : Fin s) : (Dm A i ^ l) i w = if l = 0 then (if i = w then 1 else 0) else 0 := by
  cases l with
  | zero => simp [Matrix.one_apply]
  | succ l => simp [pow_succ', Matrix.mul_apply, Dm_row]
theorem Yr_col (u : Fin s) : Yr (Dm A i) u i = if u = i then 1 else 0 := by
  ext n
  simp only [Yr, coeff_mk, Dm_pow_col]
  split_ifs <;> simp_all [coeff_one]
theorem Yr_row (w : Fin s) : Yr (Dm A i) i w = if i = w then 1 else 0 := by
  ext n
  simp only [Yr, coeff_mk, Dm_pow_row]
  split_ifs <;> simp_all [coeff_one]
def rho : Fin s → ℤ := fun v => if i.val ≤ v.val then A i v else 0
noncomputable def Yc : Fin s → PowerSeries ℤ :=
  fun u => ∑ w, Yr (Dm A i) u w * C (cv A i w)
theorem Yc_i : Yc A i i = 0 := by
  simp only [Yc, Yr_row, cv]
  apply Finset.sum_eq_zero
  intro x _
  split_ifs with h1 h2 <;> simp_all
def Em : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun u v =>
    (if u = i ∧ i.val ≤ v.val then A i v else 0) + (if i.val < u.val ∧ v = i then A u i else 0)
theorem Bm_eq : Bm A i.val = Dm A i.val + Em A i := by
  ext u v
  simp only [Bm, Dm, Em, Matrix.add_apply, Matrix.of_apply]
  by_cases hu : u = i
  · subst hu; by_cases hv : v = u
    · subst hv; simp
    · have : v.val ≠ u.val := fun h => hv (Fin.ext h)
      by_cases h : u.val ≤ v.val <;> simp [hv, h] <;> omega
  · have hu' : u.val ≠ i.val := fun h => hu (Fin.ext h)
    by_cases hv : v = i
    · subst hv; by_cases h : v.val ≤ u.val <;> simp [hu, h] <;> omega
    · have hv' : v.val ≠ i.val := fun h => hv (Fin.ext h)
      by_cases h1 : i.val ≤ u.val <;> by_cases h2 : i.val ≤ v.val <;> simp [hu, hv, h1, h2] <;> omega
theorem YE (u v : Fin s) : (Yr (Dm A i) * (Em A i).map (C (R := ℤ))) u v =
    (if u = i then C (rho A i v) else 0) + (if v = i then Yc A i u else 0) := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Em, Matrix.of_apply, map_add, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i (fun w _ hw => by simp [hw]) (by simp)]
    rw [Yr_col]; split_ifs <;> simp_all [rho]
  · by_cases hv : v = i
    · simp only [hv, if_true, Yc, and_true, cv]
    · simp [hv]
noncomputable def Um : Matrix (Fin s) (Fin 2) (PowerSeries ℤ) := fun u j =>
  if j = 0 then (if u = i then -X else 0) else -X * Yc A i u
noncomputable def Vm : Matrix (Fin 2) (Fin s) (PowerSeries ℤ) := fun j v =>
  if j = 0 then C (rho A i v) else (if v = i then 1 else 0)
theorem UV : Um A i * Vm A i = -((X : PowerSeries ℤ) • (Yr (Dm A i) * (Em A i).map (C (R := ℤ)))) := by
  refine Matrix.ext fun u v => ?_
  rw [Matrix.neg_apply, Matrix.smul_apply, YE, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Um, Vm, smul_eq_mul]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false]
  split_ifs <;> ring
theorem VU_det : (1 + Vm A i * Um A i).det =
    1 - X * C (A i i) - X ^ 2 * ∑ u, C (rho A i u) * Yc A i u := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Vm, Um]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false, zero_ne_one]
  have e1 : (∑ x : Fin s, C (rho A i x) * (if x = i then -X else 0)) = -X * C (A i i) := by
    rw [Finset.sum_eq_single i] <;> simp_all [rho]
    · ring
  have e2 : (∑ x : Fin s, (if x = i then (1 : PowerSeries ℤ) else 0) * (if x = i then -X else 0)) = -X := by
    rw [Finset.sum_eq_single i] <;> simp_all
  have e3 : (∑ x : Fin s, (if x = i then (1 : PowerSeries ℤ) else 0) * (-X * Yc A i x)) = 0 := by
    rw [Finset.sum_eq_single i] <;> simp_all [Yc_i]
  rw [e1, e2, e3]
  have h4 : ∀ x, C (rho A i x) * (-X * Yc A i x) * -X = X ^ 2 * (C (rho A i x) * Yc A i x) :=
    fun x => by ring
  simp only [add_zero, zero_add, mul_one, Finset.sum_mul, h4, Finset.mul_sum]
  ring
theorem coeff_S (m : ℕ) : coeff m (∑ u, C (rho A i u) * Yc A i u) = tval A i m := by
  have hT : ∀ u, rho A i u * (∑ w, (Dm A i ^ m) u w * cv A i w) =
      rv A i u * (∑ w, (Dm A i ^ m) u w * cv A i w) := by
    intro u
    by_cases hu : u = i
    · subst hu
      have : (∑ w, (Dm A u ^ m) u w * cv A u w) = 0 := by
        apply Finset.sum_eq_zero; intro w _
        rw [Dm_pow_row]; split_ifs with h1 h2 <;> simp_all [cv]
      rw [this]; simp
    · have : u.val ≠ i.val := fun h => hu (Fin.ext h)
      simp only [rho, rv]
      split_ifs <;> first | rfl | omega
  simp only [map_sum, coeff_C_mul, Yc, coeff_mul_C, Yr, coeff_mk, hT, tval]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  ring
theorem Q_eq : 1 - X * C (A i i) - X ^ 2 * ∑ u, C (rho A i u) * Yc A i u = qps A i := by
  ext n
  rw [map_sub, map_sub, coeff_X_pow_mul', coeff_X_mul', coeff_S, qps, coeff_mk, qcoef, coeff_one,
    coeff_C]
  rcases n with _ | _ | n
  · simp
  · simp
  · simp
theorem detX_step : detX (Bm A i.val) = qps A i * detX (Dm A i.val) := by
  have hM : (1 - (X : PowerSeries ℤ) • (Bm A i.val).map (C (R := ℤ))) =
      (1 - (X : PowerSeries ℤ) • (Dm A i.val).map (C (R := ℤ))) -
        (X : PowerSeries ℤ) • (Em A i).map (C (R := ℤ)) := by
    rw [Bm_eq, Matrix.map_add _ (map_add _), smul_add, sub_add_eq_sub_sub]
  have hYM : Yr (Dm A i) * (1 - (X : PowerSeries ℤ) • (Bm A i.val).map (C (R := ℤ))) =
      1 + Um A i * Vm A i := by
    rw [hM, Matrix.mul_sub, Yr_mul, Matrix.mul_smul, UV, sub_eq_add_neg]
  have h1 : (Yr (Dm A i)).det * detX (Dm A i.val) = 1 := by
    rw [detX, ← Matrix.det_mul, Yr_mul, Matrix.det_one]
  have h2 : (Yr (Dm A i)).det * detX (Bm A i.val) = qps A i := by
    rw [detX, ← Matrix.det_mul, hYM, Matrix.det_one_add_mul_comm, VU_det, Q_eq]
  calc detX (Bm A i.val) = detX (Bm A i.val) * ((Yr (Dm A i)).det * detX (Dm A i.val)) := by
        rw [h1, mul_one]
    _ = ((Yr (Dm A i)).det * detX (Bm A i.val)) * detX (Dm A i.val) := by ring
    _ = qps A i * detX (Dm A i.val) := by rw [h2]
end step
theorem Bm_succ (A : Matrix (Fin s) (Fin s) ℤ) (i : Fin s) : Bm A (i.val + 1) = Dm A i.val := by
  ext u v; simp only [Bm, Dm, Nat.succ_le_iff]
theorem Bm_zero (A : Matrix (Fin s) (Fin s) ℤ) : Bm A 0 = A := by
  ext u v; simp [Bm]
theorem Bm_top (A : Matrix (Fin s) (Fin s) ℤ) : Bm A s = 0 := by
  ext u v; simp only [Bm, Matrix.zero_apply]; split_ifs with h
  · omega
  · rfl
theorem detX_zero : detX (0 : Matrix (Fin s) (Fin s) ℤ) = 1 := by
  simp [detX]
theorem detX_tele (A : Matrix (Fin s) (Fin s) ℤ) :
    ∀ k ≤ s, detX (Bm A (s - k)) = ∏ j : Fin s, if s - k ≤ j.val then qps A j else 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.sub_zero, Bm_top, detX_zero]
    symm; apply Finset.prod_eq_one; intro j _; rw [if_neg (by omega)]
  | succ k ih =>
    intro hk
    have hi : s - (k + 1) < s := by omega
    have := detX_step A ⟨s - (k + 1), hi⟩
    simp only at this
    rw [this, ← Bm_succ A ⟨s - (k + 1), hi⟩]
    simp only
    rw [show s - (k + 1) + 1 = s - k by omega, ih (by omega)]
    have hsplit : ∀ j : Fin s, (if s - (k + 1) ≤ j.val then qps A j else 1) =
        (if j = ⟨s - (k + 1), hi⟩ then qps A j else 1) * (if s - k ≤ j.val then qps A j else 1) := by
      intro j
      by_cases hj : j = ⟨s - (k + 1), hi⟩
      · subst hj; simp only [if_true, le_refl]; rw [if_neg (by simp; omega)]; simp
      · have : j.val ≠ s - (k + 1) := fun h => hj (Fin.ext h)
        rw [if_neg hj, one_mul]
        by_cases h : s - k ≤ j.val
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [Finset.prod_congr rfl (fun j _ => hsplit j), Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
theorem charpolyRev_coeff_prod (A : Matrix (Fin s) (Fin s) ℤ) (d : ℕ) :
    A.charpolyRev.coeff d = coeff d (∏ i, qps A i) := by
  rw [← Polynomial.coeff_coe, charpolyRev_coe]
  have := detX_tele A s le_rfl
  rw [Nat.sub_self, Bm_zero] at this
  rw [this]
  simp
noncomputable def fq (A : Matrix (Fin s) (Fin s) ℤ) (j : ℕ) : PowerSeries ℤ :=
  if h : j < s then qps A ⟨j, h⟩ else 1
noncomputable def pnode (A : Matrix (Fin s) (Fin s) ℤ) (g k : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range (2 ^ g), fq A (k * 2 ^ g + j)
theorem pnode_zero (A : Matrix (Fin s) (Fin s) ℤ) (k : ℕ) : pnode A 0 k = fq A k := by
  simp [pnode]
theorem pnode_succ (A : Matrix (Fin s) (Fin s) ℤ) (g k : ℕ) :
    pnode A (g + 1) k = pnode A g (2 * k) * pnode A g (2 * k + 1) := by
  simp only [pnode]
  rw [pow_succ, mul_two, Finset.prod_range_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; ring
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; ring
theorem pnode_top (A : Matrix (Fin s) (Fin s) ℤ) (G : ℕ) (hG : s ≤ 2 ^ G) :
    pnode A G 0 = ∏ i, qps A i := by
  simp only [pnode, zero_mul, zero_add]
  rw [← Nat.add_sub_cancel' hG, Finset.prod_range_add]
  rw [Finset.prod_eq_one (s := Finset.range (2 ^ G - s)) (fun j _ => by simp [fq]), mul_one]
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [fq, j.isLt]
theorem coeff_mul_range (φ ψ : PowerSeries ℤ) (d : ℕ) :
    coeff d (φ * ψ) = ∑ e ∈ Finset.range (d + 1), coeff e φ * coeff (d - e) ψ := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
theorem coeff_fq (A : Matrix (Fin s) (Fin s) ℤ) (j d : ℕ) :
    coeff d (fq A j) = if h : j < s then qcoef A ⟨j, h⟩ d else (if d = 0 then 1 else 0) := by
  unfold fq; split_ifs <;> simp [qps, coeff_one, *]
end CommutativeRankNC.Approximation.UC.Berk
end


