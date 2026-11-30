-- Prove2me | Definitions.hex_23.hex_26.Def_FourBlockIP350_CV_G13
-- name    : FourBlockIP350_CV_G13
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:19.571769+00:00
-- url     : https://prove2.me/theorems/23267837-3ab7-45fe-9836-a7940cef8e43
-- title:
--   Convic minimization: shallow-cut containment
-- statement:
--   Shallow-cut containment for the rational ellipsoid update of VGZC20: for a well-formed section $S$ and a cut direction $q$, the updated ellipsoid $E' = c' + B'\mathrm{Ball}_m$ contains every point of $E$ satisfying $\langle q, B^{-1}(y-c)\rangle \le \beta\|q\|$, the update keeps the section well formed, and $|\det B'| \le \gamma_m|\det B|$ with an explicit $\gamma_m<1$. The proof uses the Schur-complement determinant formula and the matrix determinant lemma.
-- source:
--   Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598 (Theorem 2.9, Lemmas 1-5); used in the 4-block IP FPT algorithm

import Mathlib
import Definitions.hex_5d.hex_ab.Def_FourBlockIP350_CV_Base
section
namespace FourBlockIP350.CV.G13
open FourBlockIP350.CV
open Matrix
def vecQ (m : ℕ) (v : QV) : Fin m → ℚ := fun i => v.getD i 0
theorem getD_zipWith {f : ℚ → ℚ → ℚ} (hf : f 0 0 = 0) :
    ∀ (a b : QV), a.length = b.length → ∀ i : ℕ,
      (List.zipWith f a b).getD i 0 = f (a.getD i 0) (b.getD i 0)
  | [], [], _, i => by simp [hf]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, i => by
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.zipWith_cons_cons, List.getD_cons_succ]
      exact getD_zipWith hf a b (by simpa using h) i
theorem getD_map {g : ℚ → ℚ} (hg : g 0 = 0) (a : QV) (i : ℕ) :
    (a.map g).getD i 0 = g (a.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases a[i]? <;> simp [hg]
theorem dotQ_eq : ∀ {m : ℕ} (a b : QV), a.length = m → b.length = m →
    dotQ a b = ∑ i : Fin m, a.getD i 0 * b.getD i 0
  | 0, [], [], _, _ => by simp [dotQ]
  | 0, _ :: _, _, h, _ => by simp at h
  | 0, [], _ :: _, _, h => by simp at h
  | _ + 1, [], _, h, _ => by simp at h
  | _ + 1, _ :: _, [], _, h => by simp at h
  | m + 1, x :: a, y :: b, ha, hb => by
    rw [Fin.sum_univ_succ]
    have := dotQ_eq (m := m) a b (by simpa using ha) (by simpa using hb)
    simp only [dotQ, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    rw [this]; simp
theorem dotQ_vec {m : ℕ} (a b : QV) (ha : a.length = m) (hb : b.length = m) :
    dotQ a b = vecQ m a ⬝ᵥ vecQ m b := by
  rw [dotQ_eq a b ha hb]; rfl
theorem sqNormQ_vec {m : ℕ} (a : QV) (ha : a.length = m) :
    sqNormQ a = vecQ m a ⬝ᵥ vecQ m a := dotQ_vec a a ha ha
theorem len_vsubQ (a b : QV) : (vsubQ a b).length = min a.length b.length := by
  simp [vsubQ]
theorem len_vaddQ (a b : QV) : (vaddQ a b).length = min a.length b.length := by
  simp [vaddQ]
theorem len_smulQ (t : ℚ) (a : QV) : (smulQ t a).length = a.length := by simp [smulQ]
theorem len_castV (a : ZV) : (castV a).length = a.length := by simp [castV]
theorem len_mvQ (A : QM) (v : QV) : (mvQ A v).length = A.length := by simp [mvQ]
theorem vec_vsubQ {m : ℕ} (a b : QV) (h : a.length = b.length) :
    vecQ m (vsubQ a b) = vecQ m a - vecQ m b := by
  funext i; simp only [vecQ, vsubQ, Pi.sub_apply]
  exact getD_zipWith (f := fun x y => x - y) (by simp) a b h i
theorem vec_smulQ {m : ℕ} (t : ℚ) (a : QV) : vecQ m (smulQ t a) = t • vecQ m a := by
  funext i; simp only [vecQ, smulQ, Pi.smul_apply, smul_eq_mul]
  exact getD_map (g := fun x => t * x) (by simp) a i
theorem getD_mvQ (A : QM) (v : QV) (i : ℕ) : (mvQ A v).getD i 0 = dotQ (A.getD i []) v := by
  simp only [mvQ]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases A[i]? <;> simp [dotQ]
theorem vec_mvQ {m : ℕ} (A : QM) (v : QV) (hA : IsSqM m A) (hv : v.length = m) :
    vecQ m (mvQ A v) = toMQ m A *ᵥ vecQ m v := by
  funext i
  simp only [vecQ, getD_mvQ, Matrix.mulVec, dotProduct, toMQ, Matrix.of_apply]
  have hr : (A.getD i []).length = m := by
    apply hA.2
    rw [List.getD_eq_getElem _ _ (by rw [hA.1]; exact i.2)]
    exact List.getElem_mem _
  rw [dotQ_eq _ _ hr hv]
theorem row_mem {α : Type} (A : List (List α)) (i : ℕ) (hi : i < A.length) :
    A.getD i [] ∈ A := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
theorem len_colQ (C : QM) (j : ℕ) : (colQ C j).length = C.length := by simp [colQ]
theorem mmQ_sq {m : ℕ} (A C : QM) (hA : IsSqM m A) : IsSqM m (mmQ m A C) := by
  refine ⟨by simp [mmQ, hA.1], fun r hr => ?_⟩
  simp only [mmQ, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr; simp
theorem gm {α β : Type} (l : List α) (f : α → β) (d : β) (i : ℕ) (hi : i < l.length) :
    (l.map f).getD i d = f l[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
theorem gr {β : Type} (m : ℕ) (f : ℕ → β) (d : β) (j : ℕ) (hj : j < m) :
    ((List.range m).map f).getD j d = f j := by
  rw [gm _ _ _ _ (by simpa using hj)]; simp
theorem getD_colQ (C : QM) (j k : ℕ) : (colQ C j).getD k 0 = (C.getD k []).getD j 0 := by
  simp only [colQ, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases C[k]? <;> simp
theorem toMQ_mmQ {m : ℕ} (A C : QM) (hA : IsSqM m A) (hC : IsSqM m C) :
    toMQ m (mmQ m A C) = toMQ m A * toMQ m C := by
  ext i j
  have hi : (i : ℕ) < A.length := by rw [hA.1]; exact i.2
  have hr : A[(i : ℕ)].length = m := hA.2 _ (List.getElem_mem _)
  simp only [toMQ, mmQ, Matrix.of_apply, Matrix.mul_apply]
  rw [gm _ _ _ _ hi, gr _ _ _ _ j.2, dotQ_eq _ _ hr (by rw [len_colQ, hC.1]),
    List.getD_eq_getElem _ _ hi]
  apply Finset.sum_congr rfl; intro k _
  rw [getD_colQ]
theorem addM_sq {m : ℕ} (A C : QM) (hA : IsSqM m A) (hC : IsSqM m C) : IsSqM m (addM A C) := by
  refine ⟨by simp [addM, hA.1, hC.1], fun r hr => ?_⟩
  simp only [addM] at hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  simp only [List.getElem_zipWith, vaddQ, List.length_zipWith]
  rw [hA.2 _ (List.getElem_mem _), hC.2 _ (List.getElem_mem _), min_self]
theorem toMQ_addM {m : ℕ} (A C : QM) (hA : IsSqM m A) (hC : IsSqM m C) :
    toMQ m (addM A C) = toMQ m A + toMQ m C := by
  ext i j
  simp only [toMQ, addM, Matrix.of_apply, Matrix.add_apply]
  have hi : (i : ℕ) < A.length := by rw [hA.1]; exact i.2
  have hi' : (i : ℕ) < C.length := by rw [hC.1]; exact i.2
  rw [List.getD_eq_getElem (List.zipWith _ _ _) _ (by simp [hi, hi']), List.getElem_zipWith,
    List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi']
  simp only [vaddQ]
  apply getD_zipWith (f := fun x y => x + y) (by simp)
  rw [hA.2 _ (List.getElem_mem _), hC.2 _ (List.getElem_mem _)]
theorem smulM_sq {m : ℕ} (t : ℚ) (A : QM) (hA : IsSqM m A) : IsSqM m (smulM t A) := by
  refine ⟨by simp [smulM, hA.1], fun r hr => ?_⟩
  simp only [smulM, List.mem_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr; simp [smulQ, hA.2 r' hr']
theorem toMQ_smulM {m : ℕ} (t : ℚ) (A : QM) : toMQ m (smulM t A) = t • toMQ m A := by
  ext i j
  simp only [toMQ, smulM, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [List.getD_eq_getElem?_getD (l := List.map _ A), List.getElem?_map,
    List.getD_eq_getElem?_getD (l := A)]
  cases h : A[(i : ℕ)]? with
  | none => simp
  | some r => simp only [Option.map_some, Option.getD_some]; exact getD_map (g := fun x => t * x) (by simp) r j
theorem idQ_sq (m : ℕ) (a : ℚ) : IsSqM m (idQ m a) := by
  refine ⟨by simp [idQ], fun r hr => ?_⟩
  simp only [idQ, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr; simp
theorem toMQ_idQ (m : ℕ) (a : ℚ) : toMQ m (idQ m a) = a • (1 : Matrix (Fin m) (Fin m) ℚ) := by
  ext i j
  simp only [toMQ, idQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [gr _ _ _ _ i.2, gr _ _ _ _ j.2]
  simp [Fin.ext_iff]
theorem outer_sq {m : ℕ} (p : QV) (hp : p.length = m) (N : ℚ) :
    IsSqM m (p.map (fun a => p.map (fun b => a * b / N))) := by
  refine ⟨by simp [hp], fun r hr => ?_⟩
  simp only [List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr; simp [hp]
theorem toMQ_outer {m : ℕ} (p : QV) (hp : p.length = m) (N : ℚ) :
    toMQ m (p.map (fun a => p.map (fun b => a * b / N))) =
      Matrix.of (fun i j => vecQ m p i * vecQ m p j / N) := by
  ext i j
  have hi : (i : ℕ) < p.length := by rw [hp]; exact i.2
  have hj : (j : ℕ) < p.length := by rw [hp]; exact j.2
  simp only [toMQ, Matrix.of_apply, vecQ]
  rw [gm _ _ _ _ hi, gm _ _ _ _ hj, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
end FourBlockIP350.CV.G13
end
section
namespace FourBlockIP350.CV.G13
open Matrix
variable {m : ℕ}
def Pm (p : Fin m → ℚ) (N : ℚ) : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => p i * p j / N
theorem Pm_mulVec (p : Fin m → ℚ) (N : ℚ) (v : Fin m → ℚ) :
    Pm p N *ᵥ v = ((p ⬝ᵥ v) / N) • p := by
  funext i
  simp only [Pm, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _; ring
theorem Pm_mul (p : Fin m → ℚ) (N : ℚ) (hN : p ⬝ᵥ p = N) (hN0 : N ≠ 0) :
    Pm p N * Pm p N = Pm p N := by
  ext i j
  simp only [Pm, Matrix.mul_apply, Matrix.of_apply]
  have : ∑ k, p i * p k / N * (p k * p j / N) = p i * p j / N * ((p ⬝ᵥ p) / N) := by
    simp only [dotProduct, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [this, hN, div_self hN0, mul_one]
theorem Mt_mul (P : Matrix (Fin m) (Fin m) ℚ) (hP : P * P = P) (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b • (1 : Matrix (Fin m) (Fin m) ℚ) + (a - b) • P) *
      ((1 / b) • (1 : Matrix (Fin m) (Fin m) ℚ) + (1 / a - 1 / b) • P) = 1 := by
  have e : (b • (1 : Matrix (Fin m) (Fin m) ℚ) + (a - b) • P) *
      ((1 / b) • (1 : Matrix (Fin m) (Fin m) ℚ) + (1 / a - 1 / b) • P) =
      (b * (1 / b)) • (1 : Matrix (Fin m) (Fin m) ℚ) +
        (b * (1 / a - 1 / b) + (a - b) * (1 / b) + (a - b) * (1 / a - 1 / b)) • P := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hP, add_smul]
    abel
  rw [e]
  have h1 : b * (1 / b) = 1 := by field_simp
  have h2 : b * (1 / a - 1 / b) + (a - b) * (1 / b) + (a - b) * (1 / a - 1 / b) = 0 := by
    field_simp; ring
  rw [h1, h2, one_smul, zero_smul, add_zero]
theorem det_Mt (hm : 0 < m) (p : Fin m → ℚ) (N : ℚ) (hN : p ⬝ᵥ p = N) (hN0 : N ≠ 0)
    (a b : ℚ) (hb : b ≠ 0) :
    (b • (1 : Matrix (Fin m) (Fin m) ℚ) + (a - b) • Pm p N).det = a * b ^ (m - 1) := by
  have e : b • (1 : Matrix (Fin m) (Fin m) ℚ) + (a - b) • Pm p N =
      b • (1 + replicateCol (Fin 1) (((a - b) / (b * N)) • p) * replicateRow (Fin 1) p) := by
    ext i j
    simp only [Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.mul_apply, replicateCol_apply, replicateRow_apply, Pi.smul_apply,
      Finset.univ_unique, Finset.sum_singleton]
    field_simp
    try ring
  rw [e, det_smul]
  erw [det_one_add_replicateCol_mul_replicateRow]
  rw [dotProduct_smul, hN, smul_eq_mul]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Fintype.card_fin, Nat.add_sub_cancel]
  field_simp
  ring
theorem norm_Mti (p v : Fin m → ℚ) (N : ℚ) (hN : p ⬝ᵥ p = N) (hN0 : N ≠ 0) (a b : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (((1 / b) • (1 : Matrix (Fin m) (Fin m) ℚ) + (1 / a - 1 / b) • Pm p N) *ᵥ v) ⬝ᵥ
      (((1 / b) • (1 : Matrix (Fin m) (Fin m) ℚ) + (1 / a - 1 / b) • Pm p N) *ᵥ v) =
      (v ⬝ᵥ v) / b ^ 2 + (p ⬝ᵥ v) ^ 2 / N * (1 / a ^ 2 - 1 / b ^ 2) := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pm_mulVec]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hN,
    dotProduct_comm v p]
  field_simp
  ring
end FourBlockIP350.CV.G13
end
section
namespace FourBlockIP350.CV.G13
open FourBlockIP350.CV
theorem szQ_bounds (x : ℚ) (hx : 0 < x) :
    (2 : ℚ) ^ (szQ x - 1) < x ∧ x < (2 : ℚ) ^ (szQ x + 1) := by
  set a := x.num.natAbs with ha
  set b := x.den with hb
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have ha0 : 0 < a := Int.natAbs_pos.mpr hnum.ne'
  have hb0 : 0 < b := x.den_pos
  have hxab : x = (a : ℚ) / (b : ℚ) := by
    have h1 : ((a : ℤ) : ℚ) = (x.num : ℚ) := by
      rw [ha, Int.natAbs_of_nonneg hnum.le]
    rw [← Rat.num_div_den x]; push_cast at h1 ⊢; rw [h1]
  have hsa : 0 < a.size := Nat.size_pos.mpr ha0
  have hsb : 0 < b.size := Nat.size_pos.mpr hb0
  have ha1 : 2 ^ (a.size - 1) ≤ a := Nat.lt_size.mp (by omega)
  have ha2 : a < 2 ^ a.size := Nat.lt_size_self a
  have hb1 : 2 ^ (b.size - 1) ≤ b := Nat.lt_size.mp (by omega)
  have hb2 : b < 2 ^ b.size := Nat.lt_size_self b
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb0
  constructor
  · have e1 : szQ x - 1 = ((a.size - 1 : ℕ) : ℤ) - (b.size : ℤ) := by
      simp only [szQ]; rw [← ha, ← hb]; omega
    rw [e1, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, hxab,
      div_lt_div_iff₀ (by positivity) hbq]
    have : 2 ^ (a.size - 1) * b < a * 2 ^ b.size :=
      calc 2 ^ (a.size - 1) * b < 2 ^ (a.size - 1) * 2 ^ b.size :=
            Nat.mul_lt_mul_of_pos_left hb2 (by positivity)
        _ ≤ a * 2 ^ b.size := Nat.mul_le_mul_right _ ha1
    exact_mod_cast this
  · have e1 : szQ x + 1 = (a.size : ℤ) - ((b.size - 1 : ℕ) : ℤ) := by
      simp only [szQ]; rw [← ha, ← hb]; omega
    rw [e1, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, hxab,
      div_lt_div_iff₀ hbq (by positivity)]
    have : a * 2 ^ (b.size - 1) < 2 ^ a.size * b :=
      calc a * 2 ^ (b.size - 1) < 2 ^ a.size * 2 ^ (b.size - 1) :=
            Nat.mul_lt_mul_of_pos_right ha2 (by positivity)
        _ ≤ 2 ^ a.size * b := Nat.mul_le_mul_left _ hb1
    exact_mod_cast this
theorem pow2Q_eq (e : ℤ) : pow2Q e = (2 : ℚ) ^ e := by
  unfold pow2Q
  split_ifs with h
  · rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, one_div, inv_inv]
theorem nu_bounds (Q : ℚ) (hQ : 0 < Q) :
    1 < pow2Q (-((szQ Q - 1) / 2)) ^ 2 * Q ∧ pow2Q (-((szQ Q - 1) / 2)) ^ 2 * Q < 8 := by
  have hs := szQ_bounds Q hQ
  set z := szQ Q
  set h := (z - 1) / 2 with hh
  rw [pow2Q_eq, ← zpow_natCast, ← zpow_mul]
  have hpos : 0 < (2 : ℚ) ^ (-h * ((2 : ℕ) : ℤ)) := zpow_pos two_pos _
  constructor
  · calc (1 : ℚ) ≤ 2 ^ (-h * ((2 : ℕ) : ℤ) + (z - 1)) := one_le_zpow₀ one_le_two (by omega)
      _ = 2 ^ (-h * ((2 : ℕ) : ℤ)) * 2 ^ (z - 1) := zpow_add₀ two_ne_zero _ _
      _ < _ := mul_lt_mul_of_pos_left hs.1 hpos
  · calc 2 ^ (-h * ((2 : ℕ) : ℤ)) * Q < 2 ^ (-h * ((2 : ℕ) : ℤ)) * 2 ^ (z + 1) :=
          mul_lt_mul_of_pos_left hs.2 hpos
      _ = 2 ^ (-h * ((2 : ℕ) : ℤ) + (z + 1)) := (zpow_add₀ two_ne_zero _ _).symm
      _ ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      _ = 8 := by norm_num
theorem rnd_err (y : ℚ) : |(rnd y : ℚ) - y| ≤ 1 / 2 := by
  unfold rnd
  have h1 := Int.floor_le (y + 1 / 2)
  have h2 := Int.sub_one_lt_floor (y + 1 / 2)
  rw [abs_le]; constructor <;> linarith
theorem conv_bound (A Bc κ x x1 : ℝ) (hAB : A ≤ Bc) (hx : -1 ≤ x) (hx1 : x ≤ x1) (h0 : 0 < x1)
    (g1 : A * (1 - (-1) ^ 2) + Bc * (-1 + κ) ^ 2 ≤ 1)
    (g2 : A * (1 - x1 ^ 2) + Bc * (x1 + κ) ^ 2 ≤ 1) :
    A * (1 - x ^ 2) + Bc * (x + κ) ^ 2 ≤ 1 := by
  have hid : (x1 + 1) * (A * (1 - x ^ 2) + Bc * (x + κ) ^ 2) =
      (x1 - x) * (A * (1 - (-1) ^ 2) + Bc * (-1 + κ) ^ 2) +
        (x + 1) * (A * (1 - x1 ^ 2) + Bc * (x1 + κ) ^ 2) -
        (x1 + 1) * (Bc - A) * ((x + 1) * (x1 - x)) := by ring
  have h1 : (x1 - x) * (A * (1 - (-1) ^ 2) + Bc * (-1 + κ) ^ 2) ≤ (x1 - x) :=
    by nlinarith
  have h2 : (x + 1) * (A * (1 - x1 ^ 2) + Bc * (x1 + κ) ^ 2) ≤ (x + 1) := by nlinarith
  have h3 : 0 ≤ (x1 + 1) * (Bc - A) * ((x + 1) * (x1 - x)) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
    exact mul_nonneg (by linarith) (by linarith)
  have h4 : (x1 + 1) * (A * (1 - x ^ 2) + Bc * (x + κ) ^ 2) ≤ (x1 + 1) * 1 := by
    rw [hid]; linarith
  exact le_of_mul_le_mul_left h4 (by linarith)
theorem scal (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (U X r κ : ℝ) (hr : 0 < r) (hU : U ≤ 1)
    (hXU : X ^ 2 ≤ r ^ 2 * U) (hX : X ≤ r * (t / 32)) (hk1 : t / 16 ≤ κ * r)
    (hk2 : κ * r ≤ 2 * (t / 16)) :
    (U + 2 * κ * X + κ ^ 2 * r ^ 2) / (1 + t ^ 2 / 64) ^ 2 +
      (X + κ * r ^ 2) ^ 2 / r ^ 2 * (1 / (1 - t / 16) ^ 2 - 1 / (1 + t ^ 2 / 64) ^ 2) ≤ 1 := by
  set ap := 1 - t / 16 with hap
  set aq := 1 + t ^ 2 / 64 with haq
  set x := X / r with hx
  set k := κ * r with hk
  have hXx : X = x * r := by rw [hx]; field_simp
  have hap0 : 15 / 16 ≤ ap := by rw [hap]; linarith
  have haq1 : 1 ≤ aq := by rw [haq]; nlinarith
  set A := 1 / aq ^ 2 with hA
  set Bc := 1 / ap ^ 2 with hB
  have hA0 : 0 < A := by positivity
  have hAB : A ≤ Bc := by
    rw [hA, hB]; apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hrew : (U + 2 * κ * X + κ ^ 2 * r ^ 2) / aq ^ 2 +
      (X + κ * r ^ 2) ^ 2 / r ^ 2 * (Bc - A) = A * (U - x ^ 2) + Bc * (x + k) ^ 2 := by
    rw [hXx, hA, hB, hk]; field_simp; ring
  rw [hrew]
  have hx2 : x ^ 2 ≤ U := by
    rw [hx, div_pow, div_le_iff₀ (by positivity)]; linarith
  have hxm : -1 ≤ x := by nlinarith
  have hxt : x ≤ t / 32 := by
    rw [hx, div_le_iff₀ hr]; linarith
  have hstep : A * (U - x ^ 2) + Bc * (x + k) ^ 2 ≤ A * (1 - x ^ 2) + Bc * (x + k) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : U - x ^ 2 ≤ 1 - x ^ 2) hA0.le
    linarith
  refine le_trans hstep (conv_bound A Bc k x (t / 32) hAB hxm hxt (by positivity) ?_ ?_)
  · 
    have e0 : (1 : ℝ) - (-1) ^ 2 = 0 := by norm_num
    rw [e0, mul_zero, zero_add, hB, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    have e1 : (-1 + k) ^ 2 = (1 - k) ^ 2 := by ring
    rw [e1]
    exact pow_le_pow_left₀ (by linarith) (by rw [hap]; linarith) 2
  · 
    have hAle : A ≤ 1 - t ^ 2 / 36 := by
      rw [hA, div_le_iff₀ (by positivity)]
      have h1 : 1 + t ^ 2 / 32 ≤ aq ^ 2 := by
        have e : aq ^ 2 = 1 + t ^ 2 / 32 + (t ^ 2 / 64) ^ 2 := by rw [haq]; ring
        have := sq_nonneg (t ^ 2 / 64); linarith
      have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
      have h2 : 0 ≤ 1 - t ^ 2 / 36 := by linarith
      have h3 : 1 ≤ (1 - t ^ 2 / 36) * (1 + t ^ 2 / 32) := by
        have e : (1 - t ^ 2 / 36) * (1 + t ^ 2 / 32) = 1 + t ^ 2 * (4 - t ^ 2) / 1152 := by ring
        have := mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 4 - t ^ 2)
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 h2
      linarith
    have hBle : Bc * (t / 32 + k) ^ 2 ≤ t ^ 2 / 36 := by
      rw [hB, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have h1 : (t / 32 + k) ^ 2 ≤ (5 * t / 32) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) (by linarith)
      have h2 : (15 / 16 : ℝ) ^ 2 ≤ ap ^ 2 := pow_le_pow_left₀ (by norm_num) hap0 2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ t ^ 2 / 36)
      have e2 : (5 * t / 32) ^ 2 = t ^ 2 / 36 * (15 / 16) ^ 2 := by ring
      linarith
    have h5 : A * (1 - (t / 32) ^ 2) ≤ A := by
      have := mul_nonneg hA0.le (sq_nonneg (t / 32))
      have e : A * (1 - (t / 32) ^ 2) = A - A * (t / 32) ^ 2 := by ring
      linarith
    linarith
end FourBlockIP350.CV.G13
end
section
namespace FourBlockIP350.CV.G13
open FourBlockIP350.CV
theorem geom {m : ℕ} (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (P Q Uv : EuclideanSpace ℝ (Fin m))
    (hU : ‖Uv‖ ^ 2 ≤ 1) (hL1 : 1 < ‖Q‖ ^ 2) (hL8 : ‖Q‖ ^ 2 < 8)
    (he : ‖P - Q‖ ^ 2 ≤ (t / 512) ^ 2)
    (hY : inner ℝ Q Uv ≤ 0 ∨ (inner ℝ Q Uv) ^ 2 ≤ ‖Q‖ ^ 2 * (t / 64) ^ 2)
    (s : ℝ) (hs : s = if ‖P‖ ^ 2 ≤ 1 then 1 else if ‖P‖ ^ 2 ≤ 4 then 2 else 3) :
    (‖Uv‖ ^ 2 + 2 * (2 * (t / 16) / s) * inner ℝ P Uv + (2 * (t / 16) / s) ^ 2 * ‖P‖ ^ 2) /
        (1 + t ^ 2 / 64) ^ 2 +
      (inner ℝ P Uv + (2 * (t / 16) / s) * ‖P‖ ^ 2) ^ 2 / ‖P‖ ^ 2 *
        (1 / (1 - t / 16) ^ 2 - 1 / (1 + t ^ 2 / 64) ^ 2) ≤ 1 := by
  set L := ‖Q‖ with hLd
  set r := ‖P‖ with hrd
  set e := ‖P - Q‖ with hed
  have hL0 : 0 ≤ L := norm_nonneg _
  have hr0' : 0 ≤ r := norm_nonneg _
  have hL : 1 < L := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ hL0 h 2; linarith
  have hL3 : L < 29 / 10 := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 2; linarith
  have he' : e ≤ t / 512 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp he
  have hr1 : L - e ≤ r := by
    have := norm_sub_norm_le Q P
    rw [norm_sub_rev] at this; linarith
  have hr2 : r ≤ L + e := by
    have := norm_add_le Q (P - Q)
    rw [add_sub_cancel] at this; linarith
  have hUv : ‖Uv‖ ≤ 1 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hU)
  have hr : 0 < r := by linarith
  set X := inner ℝ P Uv with hXd
  have hXs : X = inner ℝ Q Uv + inner ℝ (P - Q) Uv := by rw [hXd, inner_sub_left]; ring
  have hd : inner ℝ (P - Q) Uv ≤ t / 512 := by
    have h1 := real_inner_le_norm (P - Q) Uv
    have h2 : e * ‖Uv‖ ≤ e := by
      have := mul_le_mul_of_nonneg_left hUv (norm_nonneg (P - Q)); simpa using this
    linarith
  have hw : inner ℝ Q Uv ≤ L * (t / 64) := by
    rcases hY with h | h
    · have : 0 ≤ L * (t / 64) := by positivity
      linarith
    · by_contra hc; push Not at hc
      have h2 := pow_lt_pow_left₀ hc (by positivity) two_ne_zero
      rw [mul_pow] at h2; linarith
  have hX : X ≤ r * (t / 32) := by
    have h1 : L * (t / 64) + t / 512 ≤ (L - t / 512) * (t / 32) := by
      have := mul_pos ht0 (by linarith : (0 : ℝ) < 8 * L - 1 - t / 32)
      nlinarith
    have h2 : (L - t / 512) * (t / 32) ≤ r * (t / 32) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hXU : X ^ 2 ≤ r ^ 2 * ‖Uv‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm P Uv
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2; exact h2
  have hk : t / 16 ≤ 2 * (t / 16) / s * r ∧ 2 * (t / 16) / s * r ≤ 2 * (t / 16) := by
    have ht16 : 0 < t / 16 := by positivity
    split_ifs at hs with h1 h2
    · subst hs
      have hr1' : r ≤ 1 := (pow_le_pow_iff_left₀ hr0' zero_le_one two_ne_zero).mp (by simpa using h1)
      constructor <;> nlinarith
    · subst hs
      have hra : 1 < r := (pow_lt_pow_iff_left₀ zero_le_one hr0' two_ne_zero).mp (by simpa using h1)
      have hrb : r ≤ 2 := (pow_le_pow_iff_left₀ hr0' zero_le_two two_ne_zero).mp (by
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; exact h2)
      constructor <;> nlinarith
    · subst hs
      have hra : 2 < r := (pow_lt_pow_iff_left₀ zero_le_two hr0' two_ne_zero).mp (by
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; linarith)
      have hrb : r ≤ 3 := by linarith
      constructor <;> nlinarith
  exact scal t ht0 ht1 (‖Uv‖ ^ 2) X r (2 * (t / 16) / s) hr hU hXU hX hk.1 hk.2
end FourBlockIP350.CV.G13
end
section
namespace FourBlockIP350.CV.G13
open FourBlockIP350.CV
open Matrix
noncomputable def Rv {m : ℕ} (v : Fin m → ℚ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))
theorem inner_Rv {m : ℕ} (v w : Fin m → ℚ) : inner ℝ (Rv v) (Rv w) = ((v ⬝ᵥ w : ℚ) : ℝ) := by
  simp [Rv, PiLp.inner_apply, dotProduct, mul_comm]
theorem normsq_Rv {m : ℕ} (v : Fin m → ℚ) : ‖Rv v‖ ^ 2 = ((v ⬝ᵥ v : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_Rv]
theorem Rv_sub {m : ℕ} (v w : Fin m → ℚ) : Rv (v - w) = Rv v - Rv w := by
  ext i; simp [Rv]
def ptOf (S : Sec) (q : QV) : QV :=
  q.map (fun x => (rnd (grid S.m * pow2Q (-((szQ (sqNormQ q) - 1) / 2)) * x) : ℚ) / grid S.m)
def sOf (N : ℚ) : ℚ := if N ≤ 1 then 1 else if N ≤ 4 then 2 else 3
def PrOf (pt : QV) : QM := pt.map (fun a => pt.map (fun b => a * b / sqNormQ pt))
theorem cut_c (S : Sec) (q : QV) : (cutUpd S q).c =
    vsubQ S.c (smulQ (2 * dlt S.m / sOf (sqNormQ (ptOf S q))) (mvQ S.B (ptOf S q))) := rfl
theorem cut_B (S : Sec) (q : QV) : (cutUpd S q).B =
    mmQ S.m S.B (addM (idQ S.m (aperp S.m)) (smulM (apar S.m - aperp S.m) (PrOf (ptOf S q)))) := rfl
theorem cut_Bi (S : Sec) (q : QV) : (cutUpd S q).Bi =
    mmQ S.m (addM (idQ S.m (1 / aperp S.m)) (smulM (1 / apar S.m - 1 / aperp S.m) (PrOf (ptOf S q))))
      S.Bi := rfl
theorem cut_X0 (S : Sec) (q : QV) : (cutUpd S q).X0 = S.X0 := rfl
theorem cut_Mc (S : Sec) (q : QV) : (cutUpd S q).Mc = S.Mc := rfl
theorem pow2Q_pos (e : ℤ) : 0 < pow2Q e := by rw [pow2Q_eq]; exact zpow_pos two_pos _
theorem sOf_cast (N : ℚ) :
    ((sOf N : ℚ) : ℝ) = if (N : ℝ) ≤ 1 then 1 else if (N : ℝ) ≤ 4 then 2 else 3 := by
  unfold sOf
  simp only [show ((N : ℝ) ≤ 1 ↔ N ≤ 1) by norm_cast, show ((N : ℝ) ≤ 4 ↔ N ≤ 4) by norm_cast]
  split_ifs <;> norm_num
theorem contain_vec {m : ℕ} (hm : 0 < m) (qv uv pv : Fin m → ℚ) (ν : ℚ) (hν : 0 < ν)
    (hL1 : 1 < ν ^ 2 * (qv ⬝ᵥ qv)) (hL8 : ν ^ 2 * (qv ⬝ᵥ qv) < 8)
    (hround : ∀ i, |pv i - ν * qv i| ≤ 1 / (2 * grid m)) (hU : uv ⬝ᵥ uv ≤ 1)
    (hY : qv ⬝ᵥ uv ≤ 0 ∨ (qv ⬝ᵥ uv) ^ 2 ≤ (qv ⬝ᵥ qv) / (64 * (m : ℚ)) ^ 2) :
    0 < pv ⬝ᵥ pv ∧
      ((uv + (2 * dlt m / sOf (pv ⬝ᵥ pv)) • pv) ⬝ᵥ (uv + (2 * dlt m / sOf (pv ⬝ᵥ pv)) • pv)) /
          aperp m ^ 2 +
        (pv ⬝ᵥ (uv + (2 * dlt m / sOf (pv ⬝ᵥ pv)) • pv)) ^ 2 / (pv ⬝ᵥ pv) *
          (1 / apar m ^ 2 - 1 / aperp m ^ 2) ≤ 1 := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set t : ℝ := 1 / (m : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; exact hmr
  set P := Rv pv
  set Q := Rv (ν • qv)
  set Uv := Rv uv
  have hQ : ‖Q‖ ^ 2 = ((ν ^ 2 * (qv ⬝ᵥ qv) : ℚ) : ℝ) := by
    rw [normsq_Rv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; push_cast; ring
  have hUr : ‖Uv‖ ^ 2 ≤ 1 := by rw [normsq_Rv]; exact_mod_cast hU
  have hL1r : 1 < ‖Q‖ ^ 2 := by rw [hQ]; exact_mod_cast hL1
  have hL8r : ‖Q‖ ^ 2 < 8 := by rw [hQ]; exact_mod_cast hL8
  have heq : (pv - ν • qv) ⬝ᵥ (pv - ν • qv) ≤ (1 / (512 * (m : ℚ))) ^ 2 := by
    have h1 : ∀ i, (pv - ν • qv) i * (pv - ν • qv) i ≤ (1 / (2 * grid m)) ^ 2 := by
      intro i
      have := pow_le_pow_left₀ (abs_nonneg _) (hround i) 2
      rw [sq_abs] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [this]
    calc (pv - ν • qv) ⬝ᵥ (pv - ν • qv) ≤ ∑ _i : Fin m, (1 / (2 * grid m)) ^ 2 :=
          Finset.sum_le_sum (fun i _ => h1 i)
      _ = (m : ℚ) * (1 / (2 * grid m)) ^ 2 := by simp
      _ = (1 / (512 * (m : ℚ))) ^ 2 * (1 / m) := by unfold grid; field_simp; ring
      _ ≤ (1 / (512 * (m : ℚ))) ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          rw [div_le_one (by linarith)]; exact hmq
      _ = _ := mul_one _
  have he : ‖P - Q‖ ^ 2 ≤ (t / 512) ^ 2 := by
    rw [← Rv_sub, normsq_Rv]
    have : ((1 / (512 * (m : ℚ))) ^ 2 : ℚ) = ((t / 512) ^ 2 : ℝ) := by
      rw [ht]; push_cast; ring
    rw [← this]; exact_mod_cast heq
  have hYr : inner ℝ Q Uv ≤ 0 ∨ (inner ℝ Q Uv) ^ 2 ≤ ‖Q‖ ^ 2 * (t / 64) ^ 2 := by
    rw [hQ, inner_Rv, smul_dotProduct, smul_eq_mul]
    rcases hY with h | h
    · left
      have : ν * (qv ⬝ᵥ uv) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν.le h
      exact_mod_cast this
    · right
      have h' : ((qv ⬝ᵥ uv : ℚ) : ℝ) ^ 2 ≤ ((qv ⬝ᵥ qv : ℚ) : ℝ) * (t / 64) ^ 2 := by
        have e : ((qv ⬝ᵥ qv) / (64 * (m : ℚ)) ^ 2 : ℚ) = ((qv ⬝ᵥ qv : ℚ) : ℝ) * (t / 64) ^ 2 := by
          rw [ht]; push_cast; ring
        rw [← e]; exact_mod_cast h
      push_cast
      have hν2 : (0 : ℝ) ≤ (ν : ℝ) ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_left h' hν2
      calc ((ν : ℝ) * ((qv ⬝ᵥ uv : ℚ) : ℝ)) ^ 2 = (ν : ℝ) ^ 2 * ((qv ⬝ᵥ uv : ℚ) : ℝ) ^ 2 := by ring
        _ ≤ _ := this
        _ = _ := by ring
  set N := pv ⬝ᵥ pv with hN
  have hPN : ‖P‖ ^ 2 = (N : ℝ) := normsq_Rv pv
  have hs : ((sOf N : ℚ) : ℝ) = if ‖P‖ ^ 2 ≤ 1 then 1 else if ‖P‖ ^ 2 ≤ 4 then 2 else 3 := by
    rw [hPN]; exact sOf_cast N
  have hR := geom t ht0 ht1 P Q Uv hUr hL1r hL8r he hYr _ hs
  have hNpos : 0 < N := by
    have hL : 1 < ‖Q‖ := by
      by_contra h; push Not at h
      have := pow_le_pow_left₀ (norm_nonneg _) h 2; linarith
    have he' : ‖P - Q‖ ≤ t / 512 :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp he
    have h1 := norm_sub_norm_le Q P
    rw [norm_sub_rev] at h1
    have hP : 0 < ‖P‖ := by linarith
    have : (0 : ℝ) < N := by rw [← hPN]; positivity
    exact_mod_cast this
  refine ⟨hNpos, ?_⟩
  set k := 2 * dlt m / sOf N with hk
  have e1 : (uv + k • pv) ⬝ᵥ (uv + k • pv) = uv ⬝ᵥ uv + 2 * k * (pv ⬝ᵥ uv) + k ^ 2 * N := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm uv pv, hN]; ring
  have e2 : pv ⬝ᵥ (uv + k • pv) = pv ⬝ᵥ uv + k * N := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hN]
  rw [e1, e2]
  rw [normsq_Rv, inner_Rv, hPN] at hR
  rw [← Rat.cast_le (K := ℝ)]
  simp only [hk, aperp, apar, dlt]
  push_cast
  refine (Eq.trans_le ?_ hR)
  rw [ht]; ring
end FourBlockIP350.CV.G13
end
section
namespace FourBlockIP350.CV.G13
open FourBlockIP350.CV
open Matrix
theorem cut_contain' {n : ℕ} (S : Sec) (q : QV) (hS : WF n S) (hm : 0 < S.m)
    (hq : q.length = S.m) (hq0 : ∃ x ∈ q, x ≠ 0) :
    WF n (cutUpd S q) ∧ (cutUpd S q).m = S.m ∧
    (toMQ S.m (cutUpd S q).B).det = gam S.m * (toMQ S.m S.B).det ∧
    ∀ y : ZV, y.length = S.m → InEll S y →
      (dotQ q (ucoord S y) ≤ 0 ∨ dotQ q (ucoord S y) ^ 2 ≤ sqNormQ q / (64 * (S.m : ℚ)) ^ 2) →
      InEll (cutUpd S q) y := by
  obtain ⟨hmn, hX0, hMc, hcol, hB, hBi, hBBi⟩ := hS
  have hcl : S.c.length = S.m := rfl
  set m := S.m with hmd
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  set pt := ptOf S q with hpt
  have hptl : pt.length = m := by simp [hpt, ptOf, hq]
  set N := sqNormQ pt with hNd
  set qv := vecQ m q with hqv
  set pv := vecQ m pt with hpv
  set Bm := toMQ m S.B with hBm
  set Bim := toMQ m S.Bi with hBim
  set ν := pow2Q (-((szQ (sqNormQ q) - 1) / 2)) with hν
  have hν0 : 0 < ν := pow2Q_pos _
  have hNv : N = pv ⬝ᵥ pv := sqNormQ_vec pt hptl
  have hQv : sqNormQ q = qv ⬝ᵥ qv := sqNormQ_vec q hq
  have hQpos : 0 < sqNormQ q := by
    rw [hQv]
    obtain ⟨x, hx, hx0⟩ := hq0
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    apply Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    refine ⟨⟨j, by omega⟩, Finset.mem_univ _, ?_⟩
    have : qv ⟨j, by omega⟩ = q[j] := by
      simp only [hqv, vecQ]; exact List.getD_eq_getElem _ _ hj
    rw [this]; exact mul_self_pos.mpr hx0
  have hnu := nu_bounds (sqNormQ q) hQpos
  rw [← hν, hQv] at hnu
  have hround : ∀ i, |pv i - ν * qv i| ≤ 1 / (2 * grid m) := by
    intro i
    have hi : (i : ℕ) < q.length := by rw [hq]; exact i.2
    have e1 : pv i = (rnd (grid m * ν * qv i) : ℚ) / grid m := by
      simp only [hpv, hqv, vecQ, hpt, ptOf]
      rw [gm _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
    have hG : 0 < grid m := by unfold grid; positivity
    rw [e1]
    have e2 : (rnd (grid m * ν * qv i) : ℚ) / grid m - ν * qv i =
        ((rnd (grid m * ν * qv i) : ℚ) - grid m * ν * qv i) / grid m := by
      field_simp
    rw [e2, abs_div, abs_of_pos hG, div_le_div_iff₀ hG (by positivity)]
    have := rnd_err (grid m * ν * qv i)
    nlinarith
  have hNpos : 0 < N := by
    rw [hNv]
    exact (contain_vec hm qv 0 pv ν hν0 hnu.1 hnu.2 hround (by simp) (Or.inl (by simp))).1
  have hN0 : N ≠ 0 := hNpos.ne'
  have hapar : 0 < apar m := by
    unfold apar
    have : 1 / (16 * (m : ℚ)) ≤ 1 / 16 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  have haperp : 0 < aperp m := by unfold aperp; positivity
  have hPr : toMQ m (PrOf pt) = Pm pv N := toMQ_outer pt hptl _
  have hPrsq : IsSqM m (PrOf pt) := outer_sq pt hptl _
  have hMtsq : IsSqM m (addM (idQ m (aperp m)) (smulM (apar m - aperp m) (PrOf pt))) :=
    addM_sq _ _ (idQ_sq _ _) (smulM_sq _ _ hPrsq)
  have hMtisq : IsSqM m (addM (idQ m (1 / aperp m)) (smulM (1 / apar m - 1 / aperp m) (PrOf pt))) :=
    addM_sq _ _ (idQ_sq _ _) (smulM_sq _ _ hPrsq)
  have hMt : toMQ m (addM (idQ m (aperp m)) (smulM (apar m - aperp m) (PrOf pt))) =
      aperp m • (1 : Matrix (Fin m) (Fin m) ℚ) + (apar m - aperp m) • Pm pv N := by
    rw [toMQ_addM _ _ (idQ_sq _ _) (smulM_sq _ _ hPrsq), toMQ_idQ, toMQ_smulM, hPr]
  have hMti : toMQ m (addM (idQ m (1 / aperp m)) (smulM (1 / apar m - 1 / aperp m) (PrOf pt))) =
      (1 / aperp m) • (1 : Matrix (Fin m) (Fin m) ℚ) + (1 / apar m - 1 / aperp m) • Pm pv N := by
    rw [toMQ_addM _ _ (idQ_sq _ _) (smulM_sq _ _ hPrsq), toMQ_idQ, toMQ_smulM, hPr]
  have hPP : Pm pv N * Pm pv N = Pm pv N := Pm_mul pv N hNv.symm hN0
  have hMM := Mt_mul (Pm pv N) hPP (apar m) (aperp m) hapar.ne' haperp.ne'
  have hBiB : Bim * Bm = 1 := mul_eq_one_comm.mp hBBi
  have hm' : (cutUpd S q).m = m := by
    show (cutUpd S q).c.length = m
    rw [cut_c, len_vsubQ, len_smulQ, len_mvQ, hB.1, hcl, min_self]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm', ?_, ?_⟩
  · rw [hm']; exact hmn
  · rw [cut_X0]; exact hX0
  · rw [cut_Mc, hm']; exact hMc
  · rw [cut_Mc]; exact hcol
  · rw [hm', cut_B]; exact mmQ_sq _ _ hB
  · rw [hm', cut_Bi]; exact mmQ_sq _ _ hMtisq
  · rw [hm', cut_B, cut_Bi, toMQ_mmQ _ _ hB hMtsq, toMQ_mmQ _ _ hMtisq hBi, hMt, hMti,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (toMQ m S.Bi), hMM, Matrix.one_mul]
    exact hBBi
  · rw [cut_B, toMQ_mmQ _ _ hB hMtsq, det_mul, hMt,
      det_Mt hm pv N hNv.symm hN0 (apar m) (aperp m) haperp.ne']
    unfold gam; ring
  · intro y hy hin hcond
    unfold InEll ucoord at hin ⊢
    set u := mvQ S.Bi (vsubQ (castV y) S.c) with hu
    have hyl : (castV y).length = m := by rw [len_castV]; exact hy
    have hdl : (vsubQ (castV y) S.c).length = m := by rw [len_vsubQ, hyl, hcl, min_self]
    have hul : u.length = m := by rw [hu, len_mvQ, hBi.1]
    set uv := vecQ m u with huvd
    have hU : uv ⬝ᵥ uv ≤ 1 := by rw [← sqNormQ_vec u hul]; exact hin
    have huv : uv = Bim *ᵥ (vecQ m (castV y) - vecQ m S.c) := by
      rw [huvd, hu, vec_mvQ _ _ hBi hdl, vec_vsubQ _ _ (by rw [hyl, hcl])]
    have hY : qv ⬝ᵥ uv ≤ 0 ∨ (qv ⬝ᵥ uv) ^ 2 ≤ (qv ⬝ᵥ qv) / (64 * (m : ℚ)) ^ 2 := by
      rw [← dotQ_vec q u hq hul, ← hQv]; exact hcond
    have hc := (contain_vec hm qv uv pv ν hν0 hnu.1 hnu.2 hround hU hY).2
    rw [← hNv] at hc
    rw [cut_Bi, cut_c]
    set k := 2 * dlt m / sOf N with hk
    set c' := vsubQ S.c (smulQ k (mvQ S.B pt)) with hc'
    have hsl : (smulQ k (mvQ S.B pt)).length = m := by rw [len_smulQ, len_mvQ, hB.1]
    have hc'l : c'.length = m := by rw [hc', len_vsubQ, hcl, hsl, min_self]
    have hd'l : (vsubQ (castV y) c').length = m := by rw [len_vsubQ, hyl, hc'l, min_self]
    have hwl : (mvQ (mmQ m (addM (idQ m (1 / aperp m)) (smulM (1 / apar m - 1 / aperp m)
        (PrOf pt))) S.Bi) (vsubQ (castV y) c')).length = m := by
      rw [len_mvQ]; exact (mmQ_sq _ _ hMtisq).1
    rw [sqNormQ_vec _ hwl, vec_mvQ _ _ (mmQ_sq _ _ hMtisq) hd'l, toMQ_mmQ _ _ hMtisq hBi, hMti,
      vec_vsubQ _ _ (by rw [hyl, hc'l]), hc', vec_vsubQ _ _ (by rw [hcl, hsl]), vec_smulQ,
      vec_mvQ _ _ hB hptl]
    have hv : (((1 / aperp m) • (1 : Matrix (Fin m) (Fin m) ℚ) + (1 / apar m - 1 / aperp m) • Pm pv N) *
        Bim) *ᵥ (vecQ m (castV y) - (vecQ m S.c - k • (Bm *ᵥ pv))) =
        ((1 / aperp m) • (1 : Matrix (Fin m) (Fin m) ℚ) + (1 / apar m - 1 / aperp m) • Pm pv N) *ᵥ
          (uv + k • pv) := by
      rw [← mulVec_mulVec]; congr 1
      rw [show vecQ m (castV y) - (vecQ m S.c - k • (Bm *ᵥ pv)) =
          (vecQ m (castV y) - vecQ m S.c) + k • (Bm *ᵥ pv) by abel,
        mulVec_add, mulVec_smul, mulVec_mulVec, hBiB, one_mulVec, huv]
    rw [hv, norm_Mti pv _ N hNv.symm hN0 (apar m) (aperp m) hapar.ne' haperp.ne']
    exact hc
end FourBlockIP350.CV.G13
end
namespace FourBlockIP350.CV
theorem cut_contain : type_of% @FourBlockIP350.CV.G13.cut_contain' := @FourBlockIP350.CV.G13.cut_contain'
end FourBlockIP350.CV


