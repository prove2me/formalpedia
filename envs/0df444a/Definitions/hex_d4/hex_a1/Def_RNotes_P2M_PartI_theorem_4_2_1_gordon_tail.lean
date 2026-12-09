-- Prove2me | Definitions.hex_d4.hex_a1.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_tail
-- name    : RNotes_P2M_PartI_theorem_4_2_1_gordon_tail
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:10:44.029317+00:00
-- url     : https://prove2.me/theorems/d4a1b0f2-10ab-5897-a6e8-520e92d7f7b1
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_4_2_1_gordon_tail
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_4_2_1_gordon_tail` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 31 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_4_2_1_gordon_tail of the rnote repository at ea7f0168.

import Definitions.hex_64.hex_1e.Def_RNotesQseries_Chapter19_d2
import Mathlib
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_33.hex_07.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_biseries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Gordon's theorem, Package B: `q`-factorials and tails.

Ambient ring `R = ℤ[[q]]`, `𝓡 = R[[x]] = PowerSeries (PowerSeries ℤ)`.
`D_r = 1/(q;q)_r` and `T_r(x,q) = ∑_{m≥0} x^m q^{(r+1)m} D_m(q)`.
-/
namespace RamanujanLostNotebook.PartI
open PowerSeries
open scoped BigOperators

noncomputable section

/-- `D_r(q) = 1/(q;q)_r = ∏_{s=1}^r (1-q^s)^{-1}`. -/
def D : ℕ → PowerSeries ℤ
  | 0 => 1
  | r+1 => D r * PowerSeries.invOfUnit (1 - PowerSeries.X^(r+1)) (1 : Units ℤ)

/-- `T_r(x,q) = ∑_{m≥0} x^m q^{(r+1)m} D_m(q)`. -/
def T (r : ℕ) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk (fun m => (PowerSeries.X : PowerSeries ℤ)^((r+1)*m) * D m)

theorem D_zero : D 0 = 1 := rfl

theorem D_succ (r : ℕ) :
    D (r+1) = D r * PowerSeries.invOfUnit (1 - PowerSeries.X^(r+1)) (1 : Units ℤ) := rfl

theorem constantCoeff_one_sub_X_pow_succ (r : ℕ) :
    PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℤ)^(r+1)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [PowerSeries.coeff_X_pow]

theorem constantCoeff_D (r : ℕ) : PowerSeries.constantCoeff (D r) = 1 := by
  induction r with
  | zero => simp [D_zero]
  | succ r ih =>
    rw [D_succ, map_mul, ih, PowerSeries.constantCoeff_invOfUnit]
    simp

/-- Lemma 9 (step 1): `D_0 = 1`. -/
theorem qFactorialInv_zero : D 0 = 1 := D_zero

/-- Lemma 9 (step 2): `(1-q^{r+1}) D_{r+1} = D_r`. -/
theorem qFactorialInv_step (r : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ)^(r+1)) * D (r+1) = D r := by
  rw [D_succ]
  rw [← mul_assoc]
  rw [mul_comm (1 - (PowerSeries.X : PowerSeries ℤ)^(r+1)) (D r)]
  rw [mul_assoc]
  rw [PowerSeries.mul_invOfUnit _ _ (constantCoeff_one_sub_X_pow_succ r)]
  rw [mul_one]

theorem T_coeff (r m : ℕ) :
    (T r).coeff m = (PowerSeries.X : PowerSeries ℤ)^((r+1)*m) * D m := by
  simp [T]

/-- Lemma 10: every `T_r` is admissible. -/
theorem tail_admissible (r : ℕ) : Adm (T r) := by
  intro m n hn
  rw [bicoeff, T_coeff, PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = n := by simpa using hp
  rw [PowerSeries.coeff_X_pow]
  by_cases h : p.1 = (r+1)*m
  · rw [if_pos h]
    exfalso
    have hle : (r+1)*m ≤ n := by omega
    have hge : m ≤ (r+1)*m := Nat.le_mul_of_pos_left m (by omega)
    omega
  · rw [if_neg h, zero_mul]

/-- The outer coefficient of `x q^{r+1} T_r`. -/
theorem coeff_xq_mul_tail (r m : ℕ) :
    (PowerSeries.coeff m) (((PowerSeries.X : PowerSeries (PowerSeries ℤ)) *
        PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(r+1))) * T r) =
      if m = 0 then 0 else (PowerSeries.X : PowerSeries ℤ)^((r+1)*m) * D (m-1) := by
  rw [mul_assoc]
  cases m with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, T_coeff]
    rw [if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one]
    rw [← mul_assoc, ← pow_add]
    congr 1
    ring

/-- Lemma 11: `(1 - x q^{r+1}) T_r = T_{r+1}`. -/
theorem one_sub_xq_mul_tail (r : ℕ) :
    (1 - (PowerSeries.X : PowerSeries (PowerSeries ℤ)) *
        PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(r+1))) * T r = T (r+1) := by
  apply PowerSeries.ext
  intro m
  rw [sub_mul, one_mul, map_sub, T_coeff, coeff_xq_mul_tail, T_coeff]
  cases m with
  | zero => simp
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one]
    have hstep : D (k+1) - D k = (PowerSeries.X : PowerSeries ℤ)^(k+1) * D (k+1) := by
      have h := qFactorialInv_step k
      rw [sub_mul, one_mul] at h
      rw [← h]
      abel
    have hDk : D k = D (k+1) - (PowerSeries.X : PowerSeries ℤ)^(k+1) * D (k+1) := by
      rw [← hstep]
      abel
    rw [hDk]
    rw [← mul_sub, sub_sub_cancel]
    rw [← mul_assoc, ← pow_add]
    congr 1
    ring

/-- Lemma 12: `σ(T_r) = T_{r+1}`. -/
theorem xqSubst_tail (r : ℕ) : xqSubst (T r) = T (r+1) := by
  apply PowerSeries.ext
  intro m
  rw [xqSubst_coeff, T_coeff, T_coeff]
  rw [← mul_assoc, ← pow_add]
  congr 1
  ring

/-! ## The series `x q^{r+1}` and evaluation at `x = 1` -/

/-- `x q^{r+1}` in `𝓡`. -/
def xqPow (r : ℕ) : PowerSeries (PowerSeries ℤ) :=
  (PowerSeries.X : PowerSeries (PowerSeries ℤ)) *
    PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(r+1))

theorem coeff_xqPow (r m : ℕ) :
    (xqPow r).coeff m = if m = 1 then (PowerSeries.X : PowerSeries ℤ)^(r+1) else 0 := by
  rw [xqPow, PowerSeries.coeff_mul]
  by_cases hm : m = 1
  · subst hm
    rw [Finset.sum_eq_single (1,0)]
    · simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
    · intro b hb hne
      have hb' : b.1 + b.2 = 1 := by simpa using hb
      rw [PowerSeries.coeff_X, PowerSeries.coeff_C]
      by_cases hb1 : b.1 = 1
      · rw [if_pos hb1]
        have hb2 : b.2 = 0 := by omega
        exact False.elim (hne (Prod.ext hb1 hb2))
      · rw [if_neg hb1, zero_mul]
    · intro h
      exfalso
      apply h
      simp
  · rw [Finset.sum_eq_zero (fun b hb => by
      have hb' : b.1 + b.2 = m := by simpa using hb
      rw [PowerSeries.coeff_X, PowerSeries.coeff_C]
      by_cases hb1 : b.1 = 1
      · rw [if_pos hb1]
        have hb2 : b.2 ≠ 0 := by omega
        rw [if_neg hb2, mul_zero]
      · rw [if_neg hb1, zero_mul])]
    rw [if_neg hm]

theorem adm_xqPow (r : ℕ) : Adm (xqPow r) := by
  intro m n hn
  rw [bicoeff, coeff_xqPow]
  by_cases hm : m = 1
  · rw [if_pos hm, PowerSeries.coeff_X_pow]
    rw [if_neg (by omega)]
  · rw [if_neg hm]
    simp

theorem adm_one_sub_xqPow (r : ℕ) : Adm (1 - xqPow r) := by
  rw [sub_eq_add_neg]
  exact adm_add adm_one (adm_neg (adm_xqPow r))

theorem evalXOne_xqPow (r : ℕ) :
    evalXOne (xqPow r) = (PowerSeries.X : PowerSeries ℤ)^(r+1) := by
  apply PowerSeries.ext
  intro n
  rw [evalXOne_coeff, Finset.sum_eq_single 1]
  · rw [bicoeff, coeff_xqPow, if_pos rfl, PowerSeries.coeff_X_pow]
  · intro m hm hm1
    rw [bicoeff, coeff_xqPow]
    by_cases hm' : m = 1
    · exact False.elim (hm1 hm')
    · rw [if_neg hm']
      simp
  · intro h
    have hn0 : n = 0 := by
      by_contra hn
      apply h
      simp [Nat.pos_of_ne_zero hn]
    subst hn0
    rw [bicoeff, coeff_xqPow, if_pos rfl, PowerSeries.coeff_X_pow]
    rw [if_neg (by omega)]

/-- `S_r = ε(T_r)`. -/
def S (r : ℕ) : PowerSeries ℤ := evalXOne (T r)

/-- Lemma 13: `(1 - q^{r+1}) S_r = S_{r+1}`. -/
theorem tailAtOne_step (r : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ)^(r+1)) * S r = S (r+1) := by
  have h := one_sub_xq_mul_tail r
  have h' := congrArg evalXOne h
  change evalXOne ((1 - xqPow r) * T r) = evalXOne (T (r+1)) at h'
  rw [evalXOne_mul (adm_one_sub_xqPow r) (tail_admissible r)] at h'
  have hsub : evalXOne (1 - xqPow r) = 1 - (PowerSeries.X : PowerSeries ℤ)^(r+1) := by
    rw [sub_eq_add_neg, evalXOne_add, evalXOne_one, evalXOne_neg, evalXOne_xqPow]
    abel
  rw [hsub] at h'
  exact h'

/-! ## Lemma 14: `D_r S_r = (q;q)_∞^{-1}` -/

theorem invOfUnit_mul_of_constantCoeff_one {R : Type*} [CommRing R] {a b : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = (1 : Units R)) (hb : PowerSeries.constantCoeff b = (1 : Units R)) :
    PowerSeries.invOfUnit (a*b) (1 : Units R) =
      PowerSeries.invOfUnit a (1 : Units R) * PowerSeries.invOfUnit b (1 : Units R) := by
  have hab : PowerSeries.constantCoeff (a*b) = (1 : Units R) := by
    rw [map_mul, ha, hb]
    simp
  have hx : PowerSeries.invOfUnit (a*b) (1 : Units R) * (a*b) = 1 :=
    PowerSeries.invOfUnit_mul _ _ hab
  have hy : (PowerSeries.invOfUnit a (1 : Units R) * PowerSeries.invOfUnit b (1 : Units R)) * (a*b) = 1 := by
    rw [mul_mul_mul_comm, PowerSeries.invOfUnit_mul _ _ ha, PowerSeries.invOfUnit_mul _ _ hb, one_mul]
  have hunit : IsUnit (a*b) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hab]
    exact Units.isUnit (1 : Units R)
  obtain ⟨w, hw⟩ := hunit
  have hxy : PowerSeries.invOfUnit (a*b) (1 : Units R) * (w : PowerSeries R) =
      (PowerSeries.invOfUnit a (1 : Units R) * PowerSeries.invOfUnit b (1 : Units R)) * (w : PowerSeries R) := by
    rw [hw, hx, hy]
  calc PowerSeries.invOfUnit (a*b) (1 : Units R)
      = PowerSeries.invOfUnit (a*b) (1 : Units R) * 1 := (mul_one _).symm
    _ = PowerSeries.invOfUnit (a*b) (1 : Units R) * ((w : PowerSeries R) * (w⁻¹ : (PowerSeries R)ˣ)) := by rw [Units.mul_inv]
    _ = (PowerSeries.invOfUnit (a*b) (1 : Units R) * (w : PowerSeries R)) * (w⁻¹ : (PowerSeries R)ˣ) := by rw [mul_assoc]
    _ = ((PowerSeries.invOfUnit a (1 : Units R) * PowerSeries.invOfUnit b (1 : Units R)) * (w : PowerSeries R)) * (w⁻¹ : (PowerSeries R)ˣ) := by rw [hxy]
    _ = (PowerSeries.invOfUnit a (1 : Units R) * PowerSeries.invOfUnit b (1 : Units R)) * ((w : PowerSeries R) * (w⁻¹ : (PowerSeries R)ˣ)) := by rw [mul_assoc]
    _ = (PowerSeries.invOfUnit a (1 : Units R) * PowerSeries.invOfUnit b (1 : Units R)) * 1 := by rw [Units.mul_inv]
    _ = PowerSeries.invOfUnit a (1 : Units R) * PowerSeries.invOfUnit b (1 : Units R) := mul_one _

theorem constantCoeff_qPochFinitePS (r : ℕ) :
    PowerSeries.constantCoeff (RNotesQseries.PartIV.Ch19.qPochFinitePS ℤ r) = 1 := by
  induction r with
  | zero => simp [RNotesQseries.PartIV.Ch19.qPochFinitePS_zero]
  | succ r ih =>
    rw [RNotesQseries.PartIV.Ch19.qPochFinitePS_succ, map_mul, ih]
    simp [RNotesQseries.PartIV.Ch19.oneSubXPow, PowerSeries.coeff_X_pow]

theorem D_eq_invOfUnit (r : ℕ) :
    D r = PowerSeries.invOfUnit (RNotesQseries.PartIV.Ch19.qPochFinitePS ℤ r) (1 : Units ℤ) := by
  induction r with
  | zero =>
    rw [D_zero, RNotesQseries.PartIV.Ch19.qPochFinitePS_zero]
    have h : PowerSeries.invOfUnit (1 : PowerSeries ℤ) (1 : Units ℤ) * 1 = 1 :=
      PowerSeries.invOfUnit_mul _ _ (by simp)
    simpa using h.symm
  | succ r ih =>
    rw [D_succ, ih, RNotesQseries.PartIV.Ch19.qPochFinitePS_succ]
    exact (invOfUnit_mul_of_constantCoeff_one (constantCoeff_qPochFinitePS r)
      (by simp [RNotesQseries.PartIV.Ch19.oneSubXPow, PowerSeries.coeff_X_pow])).symm

theorem invOfUnit_sub_coeff_eq {R : Type*} [CommRing R] {a b : PowerSeries R} (u : Units R)
    (ha : PowerSeries.constantCoeff a = u) (hb : PowerSeries.constantCoeff b = u)
    (N : ℕ) (h : ∀ k < N, a.coeff k = b.coeff k) :
    ∀ k < N, (PowerSeries.invOfUnit a u).coeff k = (PowerSeries.invOfUnit b u).coeff k := by
  have hA : PowerSeries.invOfUnit a u * a = 1 := PowerSeries.invOfUnit_mul a u ha
  have hB : PowerSeries.invOfUnit b u * b = 1 := PowerSeries.invOfUnit_mul b u hb
  have key : PowerSeries.invOfUnit a u - PowerSeries.invOfUnit b u =
      PowerSeries.invOfUnit a u * PowerSeries.invOfUnit b u * (b - a) := by
    calc PowerSeries.invOfUnit a u - PowerSeries.invOfUnit b u
        = PowerSeries.invOfUnit a u * (PowerSeries.invOfUnit b u * b)
          - PowerSeries.invOfUnit b u * (PowerSeries.invOfUnit a u * a) := by rw [hB, hA]; ring
      _ = PowerSeries.invOfUnit a u * PowerSeries.invOfUnit b u * (b - a) := by ring
  intro k hk
  have hba : ∀ j < N, (b - a).coeff j = 0 := by
    intro j hj
    rw [map_sub, h j hj, sub_self]
  have hcoeff : (PowerSeries.invOfUnit a u - PowerSeries.invOfUnit b u).coeff k = 0 := by
    rw [key, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hx' : x.1 + x.2 = k := by simpa using hx
    rw [hba x.2 (by omega), mul_zero]
  have hsub : (PowerSeries.invOfUnit a u).coeff k - (PowerSeries.invOfUnit b u).coeff k = 0 := by
    simpa [map_sub] using hcoeff
  exact sub_eq_zero.mp hsub

theorem qPochInfPS_coeff_eq_finite (N k : ℕ) (hk : k < N) :
    (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ).coeff k =
      (RNotesQseries.PartIV.Ch19.qPochFinitePS ℤ N).coeff k := by
  have htr := RNotesQseries.PartIV.Ch19.trunc_qPochInfPS_eq_trunc_finite_product ℤ N
  have h1 : PowerSeries.trunc N (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) =
      PowerSeries.trunc N (RNotesQseries.PartIV.Ch19.qPochFinitePS ℤ N) := by
    simpa [RNotesQseries.PartIV.Ch19.qPochFinitePS,
      RNotesQseries.PartIV.Ch19.oneSubXPow] using htr
  have h2 : (PowerSeries.trunc N (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ)).coeff k =
      (PowerSeries.trunc N (RNotesQseries.PartIV.Ch19.qPochFinitePS ℤ N)).coeff k := by
    rw [h1]
  simpa [PowerSeries.coeff_trunc, hk] using h2

theorem D_coeff_eq_partitionGenFun (r N : ℕ) (hN : N < r) :
    (D r).coeff N = (RNotesQseries.PartIV.Ch19.partitionGenFun ℤ).coeff N := by
  rw [D_eq_invOfUnit]
  have hpg : RNotesQseries.PartIV.Ch19.partitionGenFun ℤ =
      PowerSeries.invOfUnit (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) (1 : Units ℤ) := by
    have h1 : PowerSeries.invOfUnit (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) (1 : Units ℤ) *
        RNotesQseries.PartIV.Ch19.qPochInfPS ℤ = 1 := by
      rw [PowerSeries.invOfUnit_mul]
      simpa using RNotesQseries.PartIV.Ch19.constantCoeff_qPochInfPS ℤ
    have h2 : RNotesQseries.PartIV.Ch19.partitionGenFun ℤ *
        RNotesQseries.PartIV.Ch19.qPochInfPS ℤ = 1 :=
      RNotesQseries.PartIV.Ch19.partitionGenFun_mul_qPochInfPS ℤ
    obtain ⟨w, hw⟩ := RNotesQseries.PartIV.Ch19.isUnit_qPochInfPS ℤ
    have hxy : PowerSeries.invOfUnit (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) (1 : Units ℤ) * (w : PowerSeries ℤ) =
        RNotesQseries.PartIV.Ch19.partitionGenFun ℤ * (w : PowerSeries ℤ) := by
      rw [hw, h1, h2]
    have hmain : PowerSeries.invOfUnit (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) (1 : Units ℤ) =
        RNotesQseries.PartIV.Ch19.partitionGenFun ℤ := by
      calc PowerSeries.invOfUnit (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) (1 : Units ℤ)
          = PowerSeries.invOfUnit (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) (1 : Units ℤ) * 1 := (mul_one _).symm
        _ = PowerSeries.invOfUnit (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) (1 : Units ℤ) * ((w : PowerSeries ℤ) * (w⁻¹ : (PowerSeries ℤ)ˣ)) := by rw [Units.mul_inv]
        _ = (PowerSeries.invOfUnit (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) (1 : Units ℤ) * (w : PowerSeries ℤ)) * (w⁻¹ : (PowerSeries ℤ)ˣ) := by rw [mul_assoc]
        _ = (RNotesQseries.PartIV.Ch19.partitionGenFun ℤ * (w : PowerSeries ℤ)) * (w⁻¹ : (PowerSeries ℤ)ˣ) := by rw [hxy]
        _ = RNotesQseries.PartIV.Ch19.partitionGenFun ℤ * ((w : PowerSeries ℤ) * (w⁻¹ : (PowerSeries ℤ)ˣ)) := by rw [mul_assoc]
        _ = RNotesQseries.PartIV.Ch19.partitionGenFun ℤ * 1 := by rw [Units.mul_inv]
        _ = RNotesQseries.PartIV.Ch19.partitionGenFun ℤ := mul_one _
    exact hmain.symm
  rw [hpg]
  exact (invOfUnit_sub_coeff_eq (1 : Units ℤ)
    (by simpa using RNotesQseries.PartIV.Ch19.constantCoeff_qPochInfPS ℤ)
    (constantCoeff_qPochFinitePS r) (N+1)
    (fun k hk => qPochInfPS_coeff_eq_finite r k (by omega)) N (by omega)).symm

theorem D_mul_S_step (r : ℕ) : D r * S r = D (r+1) * S (r+1) := by
  have h := tailAtOne_step r
  calc D r * S r
      = ((1 - (PowerSeries.X : PowerSeries ℤ)^(r+1)) * D (r+1)) * S r := by rw [qFactorialInv_step]
    _ = D (r+1) * ((1 - (PowerSeries.X : PowerSeries ℤ)^(r+1)) * S r) := by ring
    _ = D (r+1) * S (r+1) := by rw [← h]

theorem D_mul_S_eq (r N : ℕ) : D r * S r = D (r+N) * S (r+N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show r + (N+1) = (r+N)+1 from by omega]
    rw [← D_mul_S_step (r+N)]
    exact ih

theorem S_coeff_eq (r N k : ℕ) (hr : N ≤ r) (hk : k ≤ N) :
    (S r).coeff k = if k = 0 then 1 else 0 := by
  rw [S, evalXOne_coeff, Finset.sum_eq_single 0]
  · rw [bicoeff, T_coeff]
    simp [D_zero]
  · intro m hm hm0
    rw [bicoeff, T_coeff, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : p.1 + p.2 = k := by simpa using hp
    rw [PowerSeries.coeff_X_pow]
    by_cases h : p.1 = (r+1)*m
    · rw [if_pos h]
      exfalso
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)
      have hge : r+1 ≤ (r+1)*m := by
        calc r+1 = (r+1)*1 := by ring
          _ ≤ (r+1)*m := by gcongr
      omega
    · rw [if_neg h, zero_mul]
  · intro h
    exfalso
    apply h
    simp

theorem coeff_mul_of_coeff_eq_one (N : ℕ) {A B : PowerSeries ℤ}
    (h : ∀ k ≤ N, B.coeff k = if k = 0 then 1 else 0) :
    (A * B).coeff N = A.coeff N := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (N, 0)]
  · simp [h 0 (by omega)]
  · intro p hp hne
    have hp' : p.1 + p.2 = N := by simpa using hp
    rw [h p.2 (by omega)]
    by_cases hp2 : p.2 = 0
    · rw [if_pos hp2]
      exact False.elim (hne (Prod.ext (by omega) hp2))
    · rw [if_neg hp2, mul_zero]
  · intro h
    exfalso
    apply h
    simp

/-- Lemma 14: `D_r S_r = (q;q)_∞^{-1}`. -/
theorem qFactorialInv_mul_tailAtOne (r : ℕ) :
    D r * S r = RNotesQseries.PartIV.Ch19.partitionGenFun ℤ := by
  apply PowerSeries.ext
  intro N
  rw [D_mul_S_eq r (N+1)]
  have hS : ∀ k ≤ N, (S (r+(N+1))).coeff k = if k = 0 then 1 else 0 :=
    fun k hk => S_coeff_eq (r+(N+1)) N k (by omega) hk
  rw [coeff_mul_of_coeff_eq_one N hS]
  exact D_coeff_eq_partitionGenFun (r+(N+1)) N (by omega)

end
end RamanujanLostNotebook.PartI


