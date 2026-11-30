-- Prove2me | Definitions.hex_de.hex_04.Def_FourBlockIP350_CV_G2
-- name    : FourBlockIP350_CV_G2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:11:45.617938+00:00
-- url     : https://prove2.me/theorems/de04e752-60c6-4d66-8317-83fd133ec738
-- title:
--   Convic minimization: rounding lemma
-- statement:
--   Rounding lemma (VGZC20, Lemma 2) in the form used by the fat step. If the scaled reduced basis vectors $d_ih_i$ satisfy $\|B^{-1}d_ih_i\|\le\sigma$, then the ball $c + B\cdot B_r$ is contained in the convex hull of the enumerated lattice points $y_0 + \sum_i s_id_ih_i$ that lie in $c + B\cdot B_R$, where $R \ge r + \sigma m$. The proof uses an explicit multilinear convex combination of the $2^m$ cell vertices.
-- source:
--   Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598 (Theorem 2.9, Lemmas 1-5); used in the 4-block IP FPT algorithm

import Mathlib
import Definitions.hex_5d.hex_ab.Def_FourBlockIP350_CV_Base
section
namespace FourBlockIP350.CV.G2
open scoped BigOperators
open Matrix
def colSq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (l : Fin m) : ℝ := ∑ k, M k l ^ 2
theorem colSq_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (l : Fin m) : 0 ≤ colSq M l :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem abs_entry_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k l : Fin m) :
    |M k l| ≤ Real.sqrt (colSq M l) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold colSq
  exact Finset.single_le_sum (f := fun k => M k l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
theorem abs_det_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    |M.det| ≤ (m.factorial : ℝ) * ∏ l, Real.sqrt (colSq M l) := by
  rw [det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ l, Real.sqrt (colSq M l) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [Units.smul_def, zsmul_eq_mul]
        rw [abs_mul]
        have h1 : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [h1, one_mul, Finset.abs_prod]
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => abs_entry_le M (σ i) i)
    _ = (m.factorial : ℝ) * ∏ l, Real.sqrt (colSq M l) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
theorem det_sq_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M.det ^ 2 ≤ (m.factorial : ℝ) ^ 2 * ∏ l, colSq M l := by
  have h := abs_det_le M
  have h0 : 0 ≤ (m.factorial : ℝ) * ∏ l, Real.sqrt (colSq M l) := by positivity
  calc M.det ^ 2 = |M.det| ^ 2 := (sq_abs _).symm
    _ ≤ ((m.factorial : ℝ) * ∏ l, Real.sqrt (colSq M l)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (m.factorial : ℝ) ^ 2 * ∏ l, colSq M l := by
        rw [mul_pow, ← Finset.prod_pow]
        congr 1
        exact Finset.prod_congr rfl (fun l _ => Real.sq_sqrt (colSq_nonneg M l))
noncomputable def cw {m : ℕ} (f : Fin m → ℝ) (v : Fin m → Bool) : ℝ :=
  ∏ j, (if v j then f j else 1 - f j)
theorem cw_nonneg {m : ℕ} (f : Fin m → ℝ) (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1)
    (v : Fin m → Bool) : 0 ≤ cw f v := by
  unfold cw
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact hf0 j
  · linarith [hf1 j]
theorem sum_cw {m : ℕ} (f : Fin m → ℝ) : ∑ v : Fin m → Bool, cw f v = 1 := by
  unfold cw
  have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun j (b : Bool) => if b then f j else 1 - f j)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  apply Finset.prod_eq_one
  intro j _
  simp [Fintype.univ_bool]
theorem sum_cw_coord {m : ℕ} (f : Fin m → ℝ) (k : Fin m) :
    ∑ v : Fin m → Bool, cw f v * (if v k then 1 else 0) = f k := by
  classical
  unfold cw
  have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun j (b : Bool) => if j = k then (if b then f j else 0) else (if b then f j else 1 - f j))
  rw [Fintype.piFinset_univ] at this
  have hrw : ∀ v : Fin m → Bool, (∏ j, (if v j then f j else 1 - f j)) * (if v k then 1 else 0) =
      ∏ j, (if j = k then (if v j then f j else 0) else (if v j then f j else 1 - f j)) := by
    intro v
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun j => if j = k then (if v j then f j else 0)
        else (if v j then f j else 1 - f j)) (Finset.mem_univ k)]
    have hrest : ∏ j ∈ Finset.univ.erase k, (if j = k then (if v j then f j else 0)
        else (if v j then f j else 1 - f j)) = ∏ j ∈ Finset.univ.erase k,
          (if v j then f j else 1 - f j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    simp only [if_true]
    cases v k <;> simp
  simp_rw [hrw]
  rw [← this]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hrest : ∏ j ∈ Finset.univ.erase k, ∑ b : Bool, (if j = k then (if b then f j else 0)
        else (if b then f j else 1 - f j)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp only [if_neg (Finset.ne_of_mem_erase hj)]
    simp [Fintype.univ_bool]
  rw [hrest]
  simp [Fintype.univ_bool]
noncomputable def sig2 (m : ℕ) : ℝ := (1 / ((2 : ℝ) ^ 22 * (m : ℝ) ^ 4)) ^ 2
noncomputable def Rr (m : ℕ) : ℝ := 1 / (128 * (m : ℝ))
noncomputable def rr' (m : ℕ) : ℝ := 1 / (128 * (m : ℝ)) * (1 - 1 / (32768 * (m : ℝ) ^ 2))
theorem rr'_add {m : ℕ} (hm : 0 < m) :
    rr' m + m * Real.sqrt (sig2 m) = Rr m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : Real.sqrt (sig2 m) = 1 / ((2 : ℝ) ^ 22 * (m : ℝ) ^ 4) := by
    unfold sig2; rw [Real.sqrt_sq]; positivity
  rw [hs]; unfold rr' Rr
  field_simp
  ring
theorem rr'_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ rr' m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold rr'
  apply mul_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by positivity)]
  nlinarith
def nsq {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i, v i ^ 2
theorem nsq_eq {m : ℕ} (v : Fin m → ℝ) : nsq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [nsq]
end FourBlockIP350.CV.G2
end
section
namespace FourBlockIP350.CV.G2
open FourBlockIP350.CV
open scoped BigOperators
theorem enumBox_aux (K P : ℕ) (hK : 1 ≤ K) (hKP : K ≤ P) :
    ∀ (lo : ZV) (acc : List ZV), acc.length * K ^ lo.length ≤ P →
      ∀ v ∈ acc, ∀ s : ZV, s.length = lo.length →
        (∀ i (h1 : i < s.length) (h2 : i < lo.length), lo[i] ≤ s[i] ∧ s[i] < lo[i] + K) →
        v ++ s ∈ lo.foldl (fun acc l => (acc.flatMap (fun v => (List.range (min K P)).map
          (fun k => v ++ [l + (k : ℤ)]))).take P) acc := by
  intro lo
  induction lo with
  | nil =>
    intro acc _ v hv s hs _
    simp only [List.length_nil, List.length_eq_zero_iff] at hs
    subst hs; simpa using hv
  | cons l lo ih =>
    intro acc hacc v hv s hs hb
    obtain ⟨x, s', rfl⟩ : ∃ x s', s = x :: s' := by
      cases s with
      | nil => simp at hs
      | cons x s' => exact ⟨x, s', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hs
    have hmin : min K P = K := Nat.min_eq_left hKP
    set acc' := (acc.flatMap (fun v => (List.range (min K P)).map
          (fun k => v ++ [l + (k : ℤ)]))).take P with hacc'
    have hlenfm : (acc.flatMap (fun v => (List.range (min K P)).map
          (fun k => v ++ [l + (k : ℤ)]))).length = acc.length * K := by
      rw [List.length_flatMap]
      simp [hmin, List.sum_replicate, Nat.mul_comm]
    have hKpow : K ≤ K ^ (lo.length + 1) := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ (lo.length + 1) := Nat.pow_le_pow_right hK (by omega)
    have hle : acc.length * K ≤ P := by
      have : acc.length * K ≤ acc.length * K ^ (lo.length + 1) := Nat.mul_le_mul_left _ hKpow
      simp only [List.length_cons] at hacc
      omega
    have hacc'eq : acc' = acc.flatMap (fun v => (List.range (min K P)).map
          (fun k => v ++ [l + (k : ℤ)])) := by
      rw [hacc']; exact List.take_of_length_le (by omega)
    have hlen' : acc'.length = acc.length * K := by rw [hacc'eq, hlenfm]
    have hb0 := hb 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at hb0
    have hmem : v ++ [x] ∈ acc' := by
      rw [hacc'eq, List.mem_flatMap]
      refine ⟨v, hv, ?_⟩
      rw [List.mem_map]
      refine ⟨((x - l).toNat : ℤ), ?_, ?_⟩
      · simp
        exact ⟨(x - l).toNat, ⟨by omega, by omega⟩, by omega⟩
      · congr 2; omega
    have := ih acc' (by
        rw [hlen']; simp only [List.length_cons] at hacc
        calc acc.length * K * K ^ lo.length = acc.length * K ^ (lo.length + 1) := by ring
          _ ≤ P := hacc) (v ++ [x]) hmem s' hs (by
        intro i h1 h2
        have := hb (i + 1) (by simp; omega) (by simp; omega)
        simpa using this)
    rw [List.foldl_cons, ← hacc']
    simpa using this
theorem mem_enumBox (lo : ZV) (K P : ℕ) (hK : 1 ≤ K) (hP : K ^ lo.length ≤ P) (s : ZV)
    (hs : s.length = lo.length)
    (hb : ∀ i (h1 : i < s.length) (h2 : i < lo.length), lo[i] ≤ s[i] ∧ s[i] < lo[i] + K) :
    s ∈ enumBox lo K P := by
  rcases Nat.eq_zero_or_pos lo.length with h | h
  · rw [List.length_eq_zero_iff] at h; subst h
    rw [List.length_nil, List.length_eq_zero_iff] at hs; subst hs
    simp [enumBox]
  have hKP : K ≤ P :=
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ lo.length := Nat.pow_le_pow_right hK h
      _ ≤ P := hP
  have := enumBox_aux K P hK hKP lo [[]] (by simpa using hP) [] (by simp) s hs hb
  simpa [enumBox] using this
theorem dotQ_eq : ∀ (m : ℕ) (a b : QV), a.length = m → b.length = m →
    dotQ a b = ∑ i : Fin m, a.getD i 0 * b.getD i 0
  | 0, a, b, ha, hb => by
    rw [List.length_eq_zero_iff] at ha hb; subst ha; subst hb; simp [dotQ]
  | m + 1, a, b, ha, hb => by
    obtain ⟨x, a', rfl⟩ : ∃ x a', a = x :: a' := by
      cases a with
      | nil => simp at ha
      | cons x a' => exact ⟨x, a', rfl⟩
    obtain ⟨y, b', rfl⟩ : ∃ y b', b = y :: b' := by
      cases b with
      | nil => simp at hb
      | cons y b' => exact ⟨y, b', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    have ih := dotQ_eq m a' b' ha hb
    rw [Fin.sum_univ_succ]
    simp only [dotQ, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp
theorem dotZ_eq : ∀ (m : ℕ) (a b : ZV), a.length = m → b.length = m →
    dotZ a b = ∑ i : Fin m, a.getD i 0 * b.getD i 0
  | 0, a, b, ha, hb => by
    rw [List.length_eq_zero_iff] at ha hb; subst ha; subst hb; simp [dotZ]
  | m + 1, a, b, ha, hb => by
    obtain ⟨x, a', rfl⟩ : ∃ x a', a = x :: a' := by
      cases a with
      | nil => simp at ha
      | cons x a' => exact ⟨x, a', rfl⟩
    obtain ⟨y, b', rfl⟩ : ∃ y b', b = y :: b' := by
      cases b with
      | nil => simp at hb
      | cons y b' => exact ⟨y, b', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    have ih := dotZ_eq m a' b' ha hb
    rw [Fin.sum_univ_succ]
    simp only [dotZ, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp
theorem getD_zipWith {α : Type} (f : α → α → α) (a b : List α) (z : α) (i : ℕ)
    (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith f a b).getD i z = f (a.getD i z) (b.getD i z) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ ha,
    List.getD_eq_getElem _ _ hb, List.getElem_zipWith]
theorem getD_map' {α γ : Type} (f : α → γ) (a : List α) (z : α) (z' : γ) (i : ℕ)
    (ha : i < a.length) : (a.map f).getD i z' = f (a.getD i z) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ ha, List.getElem_map]
end FourBlockIP350.CV.G2
end
section
namespace FourBlockIP350.CV.G2
open FourBlockIP350.CV
open scoped BigOperators
open Matrix
def colv {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : Fin m → ℝ := fun k => M k j
theorem mulVec_eq_sum_col {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → ℝ) :
    M *ᵥ z = ∑ j, z j • colv M j := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, colv, mul_comm]
theorem norm_toLp_eq {m : ℕ} (v : Fin m → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ = Real.sqrt (nsq v) := by
  rw [EuclideanSpace.norm_eq]; simp [nsq, Real.norm_eq_abs, sq_abs]
theorem nsq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ nsq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem kappa_bound {m : ℕ} (B Bi Hr Hir : Matrix (Fin m) (Fin m) ℝ)
    (hB : B * Bi = 1) (hH : Hr * Hir = 1) (hdetH : 1 ≤ Hr.det ^ 2)
    (hdef : ∏ j, colSq (Bi * Hr) j ≤ 2 ^ (2 * m ^ 2) * Bi.det ^ 2)
    (w : Fin m → ℝ) (rad : ℝ) (hw : nsq w ≤ rad ^ 2) (j : Fin m) :
    (Hir *ᵥ (B *ᵥ w)) j ^ 2 * colSq (Bi * Hr) j ≤
      (m.factorial : ℝ) ^ 2 * rad ^ 2 * 2 ^ (2 * m ^ 2) := by
  classical
  set C := Bi * Hr with hC
  set κ := Hir *ᵥ (B *ᵥ w) with hκ
  have hBi : Bi * B = 1 := mul_eq_one_comm.mp hB
  have hCk : C *ᵥ κ = w := by
    rw [hκ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have : C * (Hir * B) = 1 := by
      rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc Hr, hH, Matrix.one_mul, hBi]
    rw [Matrix.mul_assoc, this, Matrix.one_mulVec]
  have hcr : C.det • κ = C.cramer w := by
    rw [cramer_eq_adjugate_mulVec, ← hCk, Matrix.mulVec_mulVec, adjugate_mul, smul_mulVec,
      Matrix.one_mulVec]
  have hj : C.det * κ j = (C.updateCol j w).det := by
    have := congrFun hcr j
    simpa [cramer_apply] using this
  have hcol : ∀ l, colSq (C.updateCol j w) l = if l = j then nsq w else colSq C l := by
    intro l
    unfold colSq nsq
    by_cases h : l = j <;> simp [h]
  have hprod : (∏ l, colSq (C.updateCol j w) l) * colSq C j = nsq w * ∏ l, colSq C l := by
    rw [Finset.prod_congr rfl (fun l _ => hcol l)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun l => colSq C l) (Finset.mem_univ j)]
    have hrest : ∏ l ∈ Finset.univ.erase j, (if l = j then nsq w else colSq C l) =
        ∏ l ∈ Finset.univ.erase j, colSq C l := by
      apply Finset.prod_congr rfl
      intro l hl
      rw [if_neg (Finset.ne_of_mem_erase hl)]
    rw [hrest, if_pos rfl]
    ring
  have hdetC : C.det = Bi.det * Hr.det := by rw [hC, det_mul]
  have hdBi : Bi.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have hdBi2 : 0 < Bi.det ^ 2 := by positivity
  have hτ : 0 ≤ colSq C j := colSq_nonneg C j
  have hP : 0 ≤ ∏ l, colSq C l := Finset.prod_nonneg (fun l _ => colSq_nonneg C l)
  have hL := det_sq_le (C.updateCol j w)
  have hfac : (0 : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by positivity
  have key : Bi.det ^ 2 * (κ j ^ 2 * colSq C j) ≤
      Bi.det ^ 2 * ((m.factorial : ℝ) ^ 2 * rad ^ 2 * 2 ^ (2 * m ^ 2)) := by
    have hk2 : 0 ≤ κ j ^ 2 * colSq C j := mul_nonneg (sq_nonneg _) hτ
    calc Bi.det ^ 2 * (κ j ^ 2 * colSq C j)
        ≤ Bi.det ^ 2 * Hr.det ^ 2 * (κ j ^ 2 * colSq C j) := by
          rw [mul_assoc (Bi.det ^ 2)]
          apply mul_le_mul_of_nonneg_left _ hdBi2.le
          calc κ j ^ 2 * colSq C j = 1 * (κ j ^ 2 * colSq C j) := (one_mul _).symm
            _ ≤ Hr.det ^ 2 * (κ j ^ 2 * colSq C j) := mul_le_mul_of_nonneg_right hdetH hk2
      _ = (C.det * κ j) ^ 2 * colSq C j := by rw [hdetC]; ring
      _ = (C.updateCol j w).det ^ 2 * colSq C j := by rw [hj]
      _ ≤ ((m.factorial : ℝ) ^ 2 * ∏ l, colSq (C.updateCol j w) l) * colSq C j :=
          mul_le_mul_of_nonneg_right hL hτ
      _ = (m.factorial : ℝ) ^ 2 * (nsq w * ∏ l, colSq C l) := by rw [mul_assoc, hprod]
      _ ≤ (m.factorial : ℝ) ^ 2 * (rad ^ 2 * (2 ^ (2 * m ^ 2) * Bi.det ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hfac
          exact mul_le_mul hw hdef hP (by positivity)
      _ = Bi.det ^ 2 * ((m.factorial : ℝ) ^ 2 * rad ^ 2 * 2 ^ (2 * m ^ 2)) := by ring
  exact le_of_mul_le_mul_left key hdBi2
theorem const_check {m : ℕ} (hm : 0 < m) :
    8 * ((m.factorial : ℝ) ^ 2 * rr' m ^ 2 * 2 ^ (2 * m ^ 2)) ≤
      ((Ym m : ℝ) - 2) ^ 2 * sig2 m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set F : ℝ := (m.factorial : ℝ) * 2 ^ (m * m) with hF
  have hF1 : 1 ≤ F := by
    have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2 : (1 : ℝ) ≤ 2 ^ (m * m) := one_le_pow₀ (by norm_num)
    nlinarith
  have hYm : (Ym m : ℝ) - 2 = F * 2 ^ 17 * (m : ℝ) ^ 3 - 1 := by
    simp only [Ym, hF]; push_cast; ring
  rw [hYm]
  have hpow : (m.factorial : ℝ) ^ 2 * 2 ^ (2 * m ^ 2) = F ^ 2 := by
    rw [hF, mul_pow, ← pow_mul]; ring_nf
  have hr0 := rr'_nonneg hm
  have hrR : rr' m ≤ Rr m := by
    unfold rr' Rr
    have : 0 < 1 / (128 * (m : ℝ)) := by positivity
    have h2 : 0 ≤ 1 / (32768 * (m : ℝ) ^ 2) := by positivity
    nlinarith
  have hrr2 : rr' m ^ 2 ≤ Rr m ^ 2 := pow_le_pow_left₀ hr0 hrR 2
  have hX : 4 ≤ F * 2 ^ 17 * (m : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
    nlinarith
  set X := F * 2 ^ 17 * (m : ℝ) ^ 3 with hXdef
  have hXsq : X ^ 2 / 2 ≤ (X - 1) ^ 2 := by nlinarith
  have hs0 : 0 ≤ sig2 m := by unfold sig2; positivity
  have hexact : 8 * (F ^ 2 * Rr m ^ 2) = X ^ 2 / 2 * sig2 m := by
    rw [hXdef]; unfold Rr sig2
    have : (m : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  calc 8 * ((m.factorial : ℝ) ^ 2 * rr' m ^ 2 * 2 ^ (2 * m ^ 2))
      = 8 * (F ^ 2 * rr' m ^ 2) := by rw [← hpow]; ring
    _ ≤ 8 * (F ^ 2 * Rr m ^ 2) := by
        have : 0 ≤ F ^ 2 := sq_nonneg _
        nlinarith
    _ = X ^ 2 / 2 * sig2 m := hexact
    _ ≤ (X - 1) ^ 2 * sig2 m := mul_le_mul_of_nonneg_right hXsq hs0
theorem cell_round {m : ℕ} (hm : 0 < m) (B Bi Hr Hir : Matrix (Fin m) (Fin m) ℝ)
    (hB : B * Bi = 1) (hH : Hr * Hir = 1) (hdetH : 1 ≤ Hr.det ^ 2)
    (hdef : ∏ j, colSq (Bi * Hr) j ≤ 2 ^ (2 * m ^ 2) * Bi.det ^ 2)
    (d : Fin m → ℝ) (hd : ∀ j, 0 < d j)
    (hup : ∀ j, d j ^ 2 * colSq (Bi * Hr) j ≤ sig2 m)
    (hlo : ∀ j, sig2 m / 8 < d j ^ 2 * colSq (Bi * Hr) j)
    (c y0 w : Fin m → ℝ) (hw : nsq w ≤ rr' m ^ 2) :
    ∃ (s : (Fin m → Bool) → Fin m → ℤ) (lam : (Fin m → Bool) → ℝ),
      (∀ v, 0 ≤ lam v) ∧ ∑ v, lam v = 1 ∧
      ∑ v, lam v • (Bi *ᵥ (y0 + Hr *ᵥ (fun j => d j * (s v j : ℝ)) - c)) = w ∧
      ∀ v, nsq (Bi *ᵥ (y0 + Hr *ᵥ (fun j => d j * (s v j : ℝ)) - c)) ≤ Rr m ^ 2 ∧
        ∀ j, ⌊(Hir *ᵥ (c - y0)) j / d j⌋ - (Ym m : ℤ) ≤ s v j ∧
          s v j < ⌊(Hir *ᵥ (c - y0)) j / d j⌋ - (Ym m : ℤ) + ((2 * Ym m + 1 : ℕ) : ℤ) := by
  classical
  set C := Bi * Hr with hC
  have hBi : Bi * B = 1 := mul_eq_one_comm.mp hB
  set z : Fin m → ℝ := Hir *ᵥ (B *ᵥ w + (c - y0)) with hz
  set a : Fin m → ℝ := fun j => z j / d j with ha
  have hda : (fun j => d j * a j) = z := by
    funext j; simp only [ha]; field_simp [(hd j).ne']
  have hCz : C *ᵥ z = w + Bi *ᵥ (c - y0) := by
    rw [hz, hC, Matrix.mulVec_mulVec, Matrix.mul_assoc, hH, Matrix.mul_one, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, hBi, Matrix.one_mulVec]
  have hua : ∀ x : Fin m → ℝ, Bi *ᵥ (y0 + Hr *ᵥ (fun j => d j * x j) - c) =
      w + C *ᵥ (fun j => d j * (x j - a j)) := by
    intro x
    have e1 : y0 + Hr *ᵥ (fun j => d j * x j) - c = -(c - y0) + Hr *ᵥ (fun j => d j * x j) := by
      abel
    have e2 : (fun j => d j * (x j - a j)) = (fun j => d j * x j) - z := by
      rw [← hda]; funext j; simp only [Pi.sub_apply]; ring
    rw [e1, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← hC, e2,
      Matrix.mulVec_sub C, hCz]
    abel
  set fl : Fin m → ℤ := fun j => ⌊a j⌋ with hfl
  set f : Fin m → ℝ := fun j => a j - (fl j : ℝ) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by simp only [hf, hfl]; linarith [Int.floor_le (a j)]
  have hf1 : ∀ j, f j ≤ 1 := fun j => by simp only [hf, hfl]; linarith [Int.lt_floor_add_one (a j)]
  set s : (Fin m → Bool) → Fin m → ℤ := fun v j => fl j + (if v j then 1 else 0) with hs
  have hsr : ∀ v j, ((s v j : ℤ) : ℝ) = (fl j : ℝ) + (if v j then 1 else 0) := by
    intro v j; simp only [hs]; split_ifs <;> push_cast <;> ring
  have hsa : ∀ v j, |(s v j : ℝ) - a j| ≤ 1 := by
    intro v j
    rw [hsr]
    have := hf0 j; have := hf1 j
    simp only [hf] at *
    rw [abs_le]; split_ifs <;> constructor <;> linarith
  refine ⟨s, cw f, cw_nonneg f hf0 hf1, sum_cw f, ?_, ?_⟩
  · 
    have hua' : ∀ v, Bi *ᵥ (y0 + Hr *ᵥ (fun j => d j * (s v j : ℝ)) - c) =
        w + C *ᵥ (fun j => d j * ((s v j : ℝ) - a j)) := fun v => hua (fun j => (s v j : ℝ))
    simp_rw [hua', smul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_cw, one_smul]
    simp_rw [← Matrix.mulVec_smul]
    rw [← Matrix.mulVec_sum]
    have hg : ∑ v, cw f v • (fun j => d j * ((s v j : ℝ) - a j)) = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have e : ∀ v : Fin m → Bool, cw f v * (d j * ((s v j : ℝ) - a j)) =
          d j * ((fl j : ℝ) - a j) * cw f v + d j * (cw f v * (if v j then 1 else 0)) := by
        intro v; rw [hsr]; ring
      rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_cw, sum_cw_coord]
      simp only [hf]; ring
    rw [hg, Matrix.mulVec_zero, add_zero]
  intro v
  constructor
  · 
    rw [hua]
    have hn : ‖(WithLp.toLp 2 (w + C *ᵥ (fun j => d j * ((s v j : ℝ) - a j))) :
        EuclideanSpace ℝ (Fin m))‖ ≤ Rr m := by
      rw [WithLp.toLp_add, mulVec_eq_sum_col, WithLp.toLp_sum]
      calc _ ≤ ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ +
            ‖∑ j, (WithLp.toLp 2 ((d j * ((s v j : ℝ) - a j)) • colv C j) :
              EuclideanSpace ℝ (Fin m))‖ := norm_add_le _ _
        _ ≤ rr' m + ∑ j : Fin m, Real.sqrt (sig2 m) := by
          apply add_le_add
          · rw [norm_toLp_eq]
            calc Real.sqrt (nsq w) ≤ Real.sqrt (rr' m ^ 2) := Real.sqrt_le_sqrt hw
              _ = rr' m := Real.sqrt_sq (rr'_nonneg hm)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [WithLp.toLp_smul, norm_smul, norm_toLp_eq, Real.norm_eq_abs, abs_mul,
              abs_of_pos (hd j)]
            have hcs : nsq (colv C j) = colSq C j := by simp [nsq, colv, colSq]
            rw [hcs]
            calc d j * |(s v j : ℝ) - a j| * Real.sqrt (colSq C j)
                ≤ d j * 1 * Real.sqrt (colSq C j) := by
                  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
                  exact mul_le_mul_of_nonneg_left (hsa v j) (hd j).le
              _ = Real.sqrt (d j ^ 2 * colSq C j) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hd j).le]; ring
              _ ≤ Real.sqrt (sig2 m) := Real.sqrt_le_sqrt (hup j)
        _ = Rr m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact rr'_add hm
    have h0 : 0 ≤ ‖(WithLp.toLp 2 (w + C *ᵥ (fun j => d j * ((s v j : ℝ) - a j))) :
        EuclideanSpace ℝ (Fin m))‖ := norm_nonneg _
    rw [nsq_eq]
    exact pow_le_pow_left₀ h0 hn 2
  · 
    intro j
    set t : ℝ := (Hir *ᵥ (c - y0)) j / d j with ht
    set e : ℝ := (Hir *ᵥ (B *ᵥ w)) j / d j with he
    have hate : a j = t + e := by
      simp only [ha, hz, ht, he, Matrix.mulVec_add, Pi.add_apply]; ring
    have hkb := kappa_bound B Bi Hr Hir hB hH hdetH hdef w (rr' m) hw j
    have hcc := const_check hm
    have hτ0 : 0 ≤ colSq C j := colSq_nonneg C j
    have hs0 : 0 < sig2 m := by unfold sig2; have : (0 : ℝ) < m := by exact_mod_cast hm
                                positivity
    have he2 : e ^ 2 * (d j ^ 2 * colSq C j) = (Hir *ᵥ (B *ᵥ w)) j ^ 2 * colSq C j := by
      rw [he, div_pow]; field_simp [(hd j).ne']
    have hesq : e ^ 2 ≤ ((Ym m : ℝ) - 2) ^ 2 := by
      have h1 : e ^ 2 * (sig2 m / 8) ≤ e ^ 2 * (d j ^ 2 * colSq C j) :=
        mul_le_mul_of_nonneg_left (hlo j).le (sq_nonneg _)
      have h2 : e ^ 2 * sig2 m ≤ ((Ym m : ℝ) - 2) ^ 2 * sig2 m := by nlinarith
      exact le_of_mul_le_mul_right h2 hs0
    have hY2 : (0 : ℝ) ≤ (Ym m : ℝ) - 2 := by
      have : 2 ≤ Ym m := by
        unfold Ym
        have : 1 ≤ m.factorial * 2 ^ (m * m) * 2 ^ 17 * m ^ 3 := by
          apply Nat.one_le_iff_ne_zero.mpr; positivity
        omega
      have : (2 : ℝ) ≤ (Ym m : ℝ) := by exact_mod_cast this
      linarith
    obtain ⟨heL, heU⟩ := abs_le.mp (abs_le_of_sq_le_sq' hesq hY2 |> fun h => abs_le.mpr h)
    have hfa := Int.floor_le (a j)
    have hfa' := Int.lt_floor_add_one (a j)
    have hft := Int.floor_le t
    have hft' := Int.lt_floor_add_one t
    have hL : (((⌊t⌋ - (Ym m : ℤ) : ℤ)) : ℝ) < (fl j : ℝ) + 1 := by
      push_cast; simp only [hfl]; linarith
    have hU : ((fl j : ℤ) : ℝ) < ((⌊t⌋ + (Ym m : ℤ) : ℤ) : ℝ) := by
      push_cast; simp only [hfl]; linarith
    have hL' : ⌊t⌋ - (Ym m : ℤ) < fl j + 1 := by exact_mod_cast hL
    have hU' : fl j < ⌊t⌋ + (Ym m : ℤ) := by exact_mod_cast hU
    simp only [hs]
    push_cast
    constructor <;> split_ifs <;> omega
end FourBlockIP350.CV.G2
end
section
namespace FourBlockIP350.CV.G2
open FourBlockIP350.CV
theorem nat_scale (A D : ℕ) (hA : 0 < A) (hD : 0 < D) (hDA : D ≤ A) (e : ℕ)
    (he : e = (max 0 (((A.size : ℤ) - (D.size : ℤ) - 1) / 2)).toNat) :
    2 ^ (2 * e) * D ≤ A ∧ A < 8 * 2 ^ (2 * e) * D := by
  set a := A.size with ha
  set b := D.size with hb
  have ha1 : 0 < a := Nat.size_pos.mpr hA
  have hb1 : 0 < b := Nat.size_pos.mpr hD
  have hAlo : 2 ^ (a - 1) ≤ A := Nat.lt_size.mp (by omega)
  have hAhi : A < 2 ^ a := Nat.lt_size_self A
  have hDlo : 2 ^ (b - 1) ≤ D := Nat.lt_size.mp (by omega)
  have hDhi : D < 2 ^ b := Nat.lt_size_self D
  have hb2 : 2 ^ b ≤ 2 * D := by
    have : 2 ^ b = 2 * 2 ^ (b - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hab : b ≤ a := by
    by_contra h
    have : 2 ^ a ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases Nat.eq_or_lt_of_le hab with h | h
  · 
    have he0 : e = 0 := by rw [he]; omega
    subst he0
    have : 2 ^ a ≤ 2 * D := by rw [← h]; exact hb2
    constructor <;> simp <;> omega
  · have he1 : 2 * e + b + 1 ≤ a := by rw [he]; omega
    have he2 : a ≤ 2 * e + 2 + b := by rw [he]; omega
    constructor
    · calc 2 ^ (2 * e) * D ≤ 2 ^ (2 * e) * 2 ^ b := Nat.mul_le_mul_left _ hDhi.le
        _ = 2 ^ (2 * e + b) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ A := hAlo
    · calc A < 2 ^ a := hAhi
        _ ≤ 2 ^ (2 * e + 2 + b) := Nat.pow_le_pow_right (by norm_num) he2
        _ = 4 * 2 ^ (2 * e) * 2 ^ b := by rw [pow_add, pow_add]; ring
        _ ≤ 4 * 2 ^ (2 * e) * (2 * D) := Nat.mul_le_mul_left _ hb2
        _ = 8 * 2 ^ (2 * e) * D := by ring
theorem rat_scale (q : ℚ) (hq : 1 ≤ q) (e : ℕ)
    (he : e = (max 0 ((szQ q - 1) / 2)).toNat) :
    (2 : ℚ) ^ (2 * e) ≤ q ∧ q < 8 * (2 : ℚ) ^ (2 * e) := by
  have hq0 : 0 < q := by linarith
  have hnum : 0 < q.num := Rat.num_pos.mpr hq0
  set A := q.num.natAbs with hAdef
  set D := q.den with hDdef
  have hAq : (A : ℚ) = (q.num : ℚ) := by
    rw [hAdef, Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hnum)]
  have hqAD : q = (A : ℚ) / (D : ℚ) := by rw [hAq, hDdef, Rat.num_div_den]
  have hD : 0 < D := q.den_pos
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hA : 0 < A := by omega
  have hDA : D ≤ A := by
    have : (D : ℚ) ≤ A := by
      rw [hqAD, le_div_iff₀ hDq] at hq; linarith
    exact_mod_cast this
  have := nat_scale A D hA hD hDA e (by rw [he]; rfl)
  obtain ⟨h1, h2⟩ := this
  have h1' : (2 : ℚ) ^ (2 * e) * D ≤ A := by exact_mod_cast h1
  have h2' : (A : ℚ) < 8 * 2 ^ (2 * e) * D := by exact_mod_cast h2
  rw [hqAD]
  constructor
  · rw [le_div_iff₀ hDq]; exact h1'
  · rw [div_lt_iff₀ hDq]; exact h2'
theorem scaleExp_bounds (m : ℕ) (t2 : ℚ) (ht : 0 < t2) (hle : t2 ≤ sigSq m) :
    ((2 : ℚ) ^ scaleExp m t2) ^ 2 * t2 ≤ sigSq m ∧
      sigSq m / 8 < ((2 : ℚ) ^ scaleExp m t2) ^ 2 * t2 := by
  have hq : 1 ≤ sigSq m / t2 := by rw [le_div_iff₀ ht]; linarith
  obtain ⟨h1, h2⟩ := rat_scale (sigSq m / t2) hq (scaleExp m t2) rfl
  rw [← pow_mul, mul_comm (scaleExp m t2) 2]
  constructor
  · rw [le_div_iff₀ ht] at h1; exact h1
  · rw [div_lt_iff₀ ht] at h2
    linarith
end FourBlockIP350.CV.G2
end
section
namespace FourBlockIP350.CV.G2
open FourBlockIP350.CV
open scoped BigOperators
open Matrix
noncomputable def rM (m : ℕ) (A : QM) : Matrix (Fin m) (Fin m) ℝ := (toMQ m A).map (Rat.castHom ℝ)
noncomputable def zM (m : ℕ) (A : ZM) : Matrix (Fin m) (Fin m) ℝ := (toMZ m A).map (Int.castRingHom ℝ)
noncomputable def rV (m : ℕ) (v : QV) : Fin m → ℝ := fun i => ((v.getD i 0 : ℚ) : ℝ)
noncomputable def zV (m : ℕ) (v : ZV) : Fin m → ℝ := fun i => ((v.getD i 0 : ℤ) : ℝ)
theorem getD_mem_of_lt {α : Type} (A : List α) (z : α) (i : ℕ) (h : i < A.length) :
    A.getD i z ∈ A := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem range_getD (m i : ℕ) (h : i < m) : (List.range m).getD i 0 = i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_range]
theorem mvQ_getD {m : ℕ} (A : QM) (v : QV) (hA : IsSqM m A) (hv : v.length = m) (i : Fin m) :
    (((mvQ A v).getD i 0 : ℚ) : ℝ) = (rM m A *ᵥ rV m v) i := by
  have hi : (i : ℕ) < A.length := by rw [hA.1]; exact i.2
  unfold mvQ
  rw [getD_map' _ _ [] _ _ hi, dotQ_eq m _ _ (hA.2 _ (getD_mem_of_lt A [] i hi)) hv]
  push_cast
  simp [Matrix.mulVec, dotProduct, rM, rV, toMQ]
theorem rV_vsub {m : ℕ} (a b : QV) (ha : a.length = m) (hb : b.length = m) :
    rV m (vsubQ a b) = rV m a - rV m b := by
  funext i
  simp only [rV, vsubQ, Pi.sub_apply]
  rw [getD_zipWith _ _ _ _ _ (by omega) (by omega)]
  push_cast; ring
theorem castV_eq (y : ZV) : castV y = y.map (fun x : ℤ => (x : ℚ)) := by
  unfold castV
  simp only [List.map_id']
  induction y with
  | nil => rfl
  | cons a y ih => simp_all
theorem rV_castV {m : ℕ} (y : ZV) (hy : y.length = m) : rV m (castV y) = zV m y := by
  funext i
  simp only [rV, zV, castV_eq]
  rw [getD_map' _ _ 0 _ _ (by omega)]
  simp
theorem castV_length (y : ZV) : (castV y).length = y.length := by simp [castV_eq]
theorem vsubQ_length (a b : QV) : (vsubQ a b).length = min a.length b.length := by simp [vsubQ]
theorem vaddZ_length (a b : ZV) : (vaddZ a b).length = min a.length b.length := by simp [vaddZ]
theorem mvQ_length (A : QM) (v : QV) : (mvQ A v).length = A.length := by simp [mvQ]
theorem ucoord_eq (S : Sec) (y : ZV) (hBi : IsSqM S.m S.Bi) (hy : y.length = S.m) (i : Fin S.m) :
    (((ucoord S y).getD i 0 : ℚ) : ℝ) = (rM S.m S.Bi *ᵥ (zV S.m y - rV S.m S.c)) i := by
  unfold ucoord
  rw [mvQ_getD _ _ hBi (by rw [vsubQ_length, castV_length, hy]; simp [Sec.m]) i,
    rV_vsub (m := S.m) _ _ (by rw [castV_length, hy]) rfl, rV_castV y hy]
theorem ucoord_length (S : Sec) (y : ZV) (hBi : IsSqM S.m S.Bi) :
    (ucoord S y).length = S.m := by
  unfold ucoord; rw [mvQ_length, hBi.1]
theorem sqNorm_ucoord (S : Sec) (y : ZV) (hBi : IsSqM S.m S.Bi) (hy : y.length = S.m) :
    (((sqNormQ (ucoord S y)) : ℚ) : ℝ) = nsq (rM S.m S.Bi *ᵥ (zV S.m y - rV S.m S.c)) := by
  unfold sqNormQ
  rw [dotQ_eq S.m _ _ (ucoord_length S y hBi) (ucoord_length S y hBi)]
  push_cast
  unfold nsq
  apply Finset.sum_congr rfl
  intro i _
  rw [ucoord_eq S y hBi hy i]; ring
theorem toE_ucoord (S : Sec) (y : ZV) (hBi : IsSqM S.m S.Bi) (hy : y.length = S.m) :
    toE S.m (ucoord S y) =
      (WithLp.toLp 2 (rM S.m S.Bi *ᵥ (zV S.m y - rV S.m S.c)) : EuclideanSpace ℝ (Fin S.m)) := by
  unfold toE
  congr 1
  funext i
  exact ucoord_eq S y hBi hy i
theorem rV_castV_colZ {m : ℕ} (H : ZM) (hH : IsSqM m H) (j : Fin m) :
    rV m (castV (colZ H j)) = fun l => zM m H l j := by
  funext l
  have hl : (l : ℕ) < H.length := by rw [hH.1]; exact l.2
  simp only [rV, castV_eq, colZ]
  rw [getD_map' _ _ 0 _ _ (by simpa using hl), getD_map' _ _ [] _ _ hl]
  simp [zM, toMZ]
theorem tau_g (S : Sec) (H : ZM) (hBi : IsSqM S.m S.Bi) (hH : IsSqM S.m H) (j : Fin S.m) :
    (((sqNormQ (mvQ S.Bi (castV (colZ H j)))) : ℚ) : ℝ) = colSq (rM S.m S.Bi * zM S.m H) j := by
  have hlen : (castV (colZ H j)).length = S.m := by rw [castV_length]; simp [colZ, hH.1]
  have hmv : (mvQ S.Bi (castV (colZ H j))).length = S.m := by rw [mvQ_length, hBi.1]
  unfold sqNormQ
  rw [dotQ_eq S.m _ _ hmv hmv]
  push_cast
  unfold colSq
  apply Finset.sum_congr rfl
  intro k _
  rw [mvQ_getD _ _ hBi hlen k, rV_castV_colZ H hH j, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct]
  ring
theorem tauSq_length (S : Sec) (H : ZM) : (tauSq S H).length = S.m := by simp [tauSq]
theorem tauSq_getD (S : Sec) (H : ZM) (hBi : IsSqM S.m S.Bi) (hH : IsSqM S.m H) (j : Fin S.m) :
    ((((tauSq S H).getD j 0) : ℚ) : ℝ) = colSq (rM S.m S.Bi * zM S.m H) j := by
  unfold tauSq
  rw [getD_map' _ _ 0 _ _ (by simp), range_getD _ _ j.2]
  exact tau_g S H hBi hH j
theorem prod_range_cast (m : ℕ) (g : ℕ → ℚ) :
    ((((List.range m).map g).prod : ℚ) : ℝ) = ∏ j : Fin m, ((g j : ℚ) : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.prod_range_succ, Fin.prod_univ_castSucc, Rat.cast_mul, ih]
    simp
theorem tauSq_prod (S : Sec) (H : ZM) (hBi : IsSqM S.m S.Bi) (hH : IsSqM S.m H) :
    ((((tauSq S H).prod) : ℚ) : ℝ) = ∏ j, colSq (rM S.m S.Bi * zM S.m H) j := by
  unfold tauSq
  rw [prod_range_cast]
  exact Finset.prod_congr rfl (fun j _ => tau_g S H hBi hH j)
theorem tau_le_of_fat (S : Sec) (H : ZM) (hfat : isThin S H = false) (j : Fin S.m) :
    (tauSq S H).getD j 0 ≤ sigSq S.m := by
  unfold isThin at hfat
  rw [List.any_eq_false] at hfat
  have hmem := getD_mem_of_lt (tauSq S H) 0 j (by rw [tauSq_length]; exact j.2)
  have := hfat _ hmem
  simpa using this
theorem dsOf_getD (S : Sec) (H : ZM) (j : Fin S.m) (z : ℤ) :
    (dsOf S H).getD j z = (2 : ℤ) ^ scaleExp S.m ((tauSq S H).getD j 0) := by
  unfold dsOf
  rw [getD_map' _ _ 0 _ _ (by rw [tauSq_length]; exact j.2)]
theorem dsOf_length (S : Sec) (H : ZM) : (dsOf S H).length = S.m := by
  simp [dsOf, tauSq_length]
theorem latPt_getD (S : Sec) (H : ZM) (hH : IsSqM S.m H) (s : ZV) (hs : s.length = S.m)
    (i : Fin S.m) :
    ((((latPt S H s).getD i 0) : ℤ) : ℝ) =
      (zM S.m H *ᵥ (fun j => (((dsOf S H).getD j 1 : ℤ) : ℝ) * ((s.getD j 0 : ℤ) : ℝ))) i := by
  have hgl : (genL S H).length = S.m := by simp [genL]
  unfold latPt
  rw [getD_map' _ _ 0 _ _ (by simp), range_getD _ _ i.2]
  rw [dotZ_eq S.m _ _ (by simp [hgl]) hs]
  push_cast
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  have hi : (i : ℕ) < H.length := by rw [hH.1]; exact i.2
  rw [getD_map' _ _ [] _ _ (by rw [hgl]; exact j.2)]
  unfold genL
  rw [getD_map' _ _ 0 _ _ (by simp), range_getD _ _ j.2]
  unfold smulZ
  rw [getD_map' _ _ 0 _ _ (by simpa [colZ] using hi)]
  unfold colZ
  rw [getD_map' _ _ [] _ _ hi]
  simp [zM, toMZ]
  ring
theorem latPt_length (S : Sec) (H : ZM) (s : ZV) : (latPt S H s).length = S.m := by
  simp [latPt]
theorem vaddZ_getD (a b : ZV) (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (vaddZ a b).getD i 0 = a.getD i 0 + b.getD i 0 := getD_zipWith _ _ _ _ _ ha hb
theorem castM_rM (m : ℕ) (Hi : ZM) : rM m (castM Hi) = zM m Hi := by
  ext i j
  simp only [rM, zM, toMQ, toMZ, castM, Matrix.map_apply, Matrix.of_apply]
  have h1 : (List.map castV Hi).getD i [] = castV (Hi.getD i []) := by
    have := List.getD_map Hi [] (n := i) castV
    simpa [castV_eq] using this
  rw [h1]
  have h2 : (castV (Hi.getD i [])).getD j 0 = (((Hi.getD i []).getD j 0 : ℤ) : ℚ) := by
    have := List.getD_map (Hi.getD i []) 0 (n := j) (fun x : ℤ => (x : ℚ))
    simpa [castV_eq] using this
  rw [h2]
  simp
theorem castM_sq {m : ℕ} (Hi : ZM) (hHi : IsSqM m Hi) : IsSqM m (castM Hi) := by
  refine ⟨by simp [castM, hHi.1], ?_⟩
  intro r hr
  simp only [castM, List.mem_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  simp [castV_eq, hHi.2 r' hr']
end FourBlockIP350.CV.G2
end
section
namespace FourBlockIP350.CV.G2
open FourBlockIP350.CV
open scoped BigOperators
open Matrix
theorem lo_getD (S : Sec) (H Hi : ZM) (hHi : IsSqM S.m Hi) (i : Fin S.m) :
    ((List.zipWith (fun a (dd : ℤ) => a / (dd : ℚ))
        (mvQ (castM Hi) (vsubQ S.c (castV (S.c.map rnd)))) (dsOf S H)).map
        (fun x => ⌊x⌋ - (Ym S.m : ℤ))).getD i 0 =
      ⌊(zM S.m Hi *ᵥ (rV S.m S.c - zV S.m (S.c.map rnd))) i /
          (((dsOf S H).getD i 1 : ℤ) : ℝ)⌋ - (Ym S.m : ℤ) := by
  have hy0 : (S.c.map rnd).length = S.m := by simp [Sec.m]
  have hvs : (vsubQ S.c (castV (S.c.map rnd))).length = S.m := by
    rw [vsubQ_length, castV_length, hy0]; simp [Sec.m]
  have hwl : (mvQ (castM Hi) (vsubQ S.c (castV (S.c.map rnd)))).length = S.m := by
    rw [mvQ_length]; simp [castM, hHi.1]
  have hzl : (List.zipWith (fun a (dd : ℤ) => a / (dd : ℚ))
        (mvQ (castM Hi) (vsubQ S.c (castV (S.c.map rnd)))) (dsOf S H)).length = S.m := by
    simp [hwl, dsOf_length]
  rw [getD_map' _ _ 0 _ _ (by rw [hzl]; exact i.2)]
  congr 1
  rw [List.getD_eq_getElem _ _ (by rw [hzl]; exact i.2), List.getElem_zipWith,
    ← Rat.floor_cast (α := ℝ)]
  congr 1
  have h1 := mvQ_getD (castM Hi) (vsubQ S.c (castV (S.c.map rnd))) (castM_sq Hi hHi) hvs i
  rw [castM_rM, rV_vsub (m := S.m) _ _ rfl (by rw [castV_length, hy0]),
    rV_castV _ hy0] at h1
  rw [List.getD_eq_getElem _ _ (by rw [hwl]; exact i.2)] at h1
  have h2 : (dsOf S H)[(i : ℕ)]'(by rw [dsOf_length]; exact i.2) = (dsOf S H).getD i 1 := by
    rw [List.getD_eq_getElem]
  push_cast
  rw [h1, h2]
theorem fat_hull' {n : ℕ} (S : Sec) (H Hi : ZM) (P : ℕ) (hS : WF n S) (hm : 0 < S.m)
    (hH : IsSqM S.m H) (hHi : IsSqM S.m Hi) (hinv : toMZ S.m H * toMZ S.m Hi = 1)
    (hdef : (tauSq S H).prod ≤ 2 ^ (2 * S.m ^ 2) * (toMQ S.m S.Bi).det ^ 2)
    (hfat : isThin S H = false) (hP : (2 * Ym S.m + 1) ^ S.m ≤ P) :
    (∀ y ∈ enumPts P S H Hi, y.length = S.m ∧ sqNormQ (ucoord S y) ≤ Rsq S.m) ∧
    ∀ w : EuclideanSpace ℝ (Fin S.m), ‖w‖ ≤ rr S.m →
      w ∈ convexHull ℝ ((fun y => toE S.m (ucoord S y)) '' {y | y ∈ enumPts P S H Hi}) := by
  obtain ⟨-, -, -, -, -, hBi, hBBi⟩ := hS
  have hy0 : (S.c.map rnd).length = S.m := by simp [Sec.m]
  constructor
  · intro y hy
    simp only [enumPts, List.mem_filter, List.mem_map, decide_eq_true_eq] at hy
    obtain ⟨⟨s, _, rfl⟩, hle⟩ := hy
    refine ⟨?_, hle⟩
    rw [vaddZ_length, latPt_length, hy0, min_self]
  intro w hw
  have hBr : rM S.m S.B * rM S.m S.Bi = 1 := by
    unfold rM; rw [← Matrix.map_mul, hBBi]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hHr : zM S.m H * zM S.m Hi = 1 := by
    unfold zM; rw [← Matrix.map_mul, hinv]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hdetZ : (toMZ S.m H).det = 1 ∨ (toMZ S.m H).det = -1 := by
    have := congrArg Matrix.det hinv
    rw [det_mul, det_one] at this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' this with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hdetHz : (zM S.m H).det = (((toMZ S.m H).det : ℤ) : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) _).symm
  have hdetH : 1 ≤ (zM S.m H).det ^ 2 := by
    rw [hdetHz]; rcases hdetZ with h | h <;> simp [h]
  have hdetBi : (rM S.m S.Bi).det = (((toMQ S.m S.Bi).det : ℚ) : ℝ) :=
    (RingHom.map_det (Rat.castHom ℝ) _).symm
  have hdef' : ∏ j, colSq (rM S.m S.Bi * zM S.m H) j ≤
      2 ^ (2 * S.m ^ 2) * (rM S.m S.Bi).det ^ 2 := by
    rw [← tauSq_prod S H hBi hH, hdetBi]
    have := (Rat.cast_le (K := ℝ)).mpr hdef
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using this
  have hdBi0 : (rM S.m S.Bi).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hBr
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have hdH0 : (zM S.m H).det ≠ 0 := by
    intro h0; rw [h0] at hdetH; norm_num at hdetH
  have htau_pos : ∀ j : Fin S.m, 0 < colSq (rM S.m S.Bi * zM S.m H) j := by
    intro j
    rcases (colSq_nonneg (rM S.m S.Bi * zM S.m H) j).lt_or_eq with h | h
    · exact h
    · exfalso
      unfold colSq at h
      have hz : ∀ k, (rM S.m S.Bi * zM S.m H) k j = 0 := by
        intro k
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => sq_nonneg ((rM S.m S.Bi * zM S.m H) k j))).mp h.symm k (Finset.mem_univ _)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have := Matrix.det_eq_zero_of_column_eq_zero j hz
      rw [det_mul] at this
      exact mul_ne_zero hdBi0 hdH0 this
  set d : Fin S.m → ℝ := fun j => (((dsOf S H).getD j 1 : ℤ) : ℝ) with hd_def
  have hdv : ∀ j : Fin S.m, d j = (2 : ℝ) ^ scaleExp S.m ((tauSq S H).getD j 0) := by
    intro j; simp only [hd_def]; rw [dsOf_getD]; push_cast; rfl
  have hd : ∀ j, 0 < d j := fun j => by rw [hdv]; positivity
  have hsig : ((sigSq S.m : ℚ) : ℝ) = sig2 S.m := by
    unfold sigSq sig2; push_cast; ring
  have hsc : ∀ j : Fin S.m, d j ^ 2 * colSq (rM S.m S.Bi * zM S.m H) j =
      ((((2 : ℚ) ^ scaleExp S.m ((tauSq S H).getD j 0)) ^ 2 * (tauSq S H).getD j 0 : ℚ) : ℝ) := by
    intro j; rw [hdv, ← tauSq_getD S H hBi hH j]; push_cast; ring
  have htq : ∀ j : Fin S.m, 0 < (tauSq S H).getD j 0 := by
    intro j
    have := htau_pos j
    rw [← tauSq_getD S H hBi hH j] at this
    exact_mod_cast this
  have hup : ∀ j, d j ^ 2 * colSq (rM S.m S.Bi * zM S.m H) j ≤ sig2 S.m := by
    intro j
    rw [hsc, ← hsig]
    exact_mod_cast (scaleExp_bounds S.m _ (htq j) (tau_le_of_fat S H hfat j)).1
  have hlo : ∀ j, sig2 S.m / 8 < d j ^ 2 * colSq (rM S.m S.Bi * zM S.m H) j := by
    intro j
    rw [hsc, ← hsig]
    have := (scaleExp_bounds S.m _ (htq j) (tau_le_of_fat S H hfat j)).2
    have h' := (Rat.cast_lt (K := ℝ)).mpr this
    push_cast at h' ⊢
    linarith
  have hwn : nsq (w.ofLp) ≤ rr' S.m ^ 2 := by
    rw [nsq_eq, WithLp.toLp_ofLp]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  obtain ⟨s, lam, hlam0, hlam1, hsum, hv⟩ := cell_round hm (rM S.m S.B) (rM S.m S.Bi)
    (zM S.m H) (zM S.m Hi) hBr hHr hdetH hdef' d hd hup hlo (rV S.m S.c)
    (zV S.m (S.c.map rnd)) w.ofLp hwn
  have hsl : ∀ v, (List.ofFn (s v)).length = S.m := fun v => by simp
  have hsg : ∀ v (j : Fin S.m), (List.ofFn (s v)).getD j 0 = s v j := by
    intro v j
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  set y : (Fin S.m → Bool) → ZV := fun v => vaddZ (S.c.map rnd) (latPt S H (List.ofFn (s v)))
    with hy_def
  have hyl : ∀ v, (y v).length = S.m := by
    intro v; simp only [hy_def]; rw [vaddZ_length, latPt_length, hy0, min_self]
  have hzy : ∀ v, zV S.m (y v) =
      zV S.m (S.c.map rnd) + zM S.m H *ᵥ (fun j => d j * (s v j : ℝ)) := by
    intro v
    funext i
    simp only [zV, Pi.add_apply, hy_def]
    rw [vaddZ_getD _ _ _ (by rw [hy0]; exact i.2) (by rw [latPt_length]; exact i.2)]
    push_cast
    rw [latPt_getD S H hH _ (hsl v) i]
    congr 2
    funext j
    rw [hsg v j]
  have hmem : ∀ v, y v ∈ enumPts P S H Hi := by
    intro v
    simp only [enumPts, List.mem_filter, List.mem_map, decide_eq_true_eq]
    refine ⟨⟨List.ofFn (s v), ?_, rfl⟩, ?_⟩
    · have hlol : ((List.zipWith (fun a (dd : ℤ) => a / (dd : ℚ))
          (mvQ (castM Hi) (vsubQ S.c (castV (S.c.map rnd)))) (dsOf S H)).map
          (fun x => ⌊x⌋ - (Ym S.m : ℤ))).length = S.m := by
        simp [mvQ_length, castM, hHi.1, dsOf_length]
      apply mem_enumBox _ _ _ (by omega) (by rw [hlol]; exact hP) _ (by rw [hlol, hsl])
      intro i h1 h2
      have hi : i < S.m := by rw [hlol] at h2; exact h2
      have hb := (hv v).2 ⟨i, hi⟩
      have hl := lo_getD S H Hi hHi ⟨i, hi⟩
      rw [List.getD_eq_getElem _ _ h2] at hl
      simp only at hl
      simp only [hd_def] at hb
      rw [hl, List.getElem_ofFn]
      push_cast at hb ⊢
      constructor <;> omega
    · rw [← Rat.cast_le (K := ℝ)]
      change ((sqNormQ (ucoord S (y v)) : ℚ) : ℝ) ≤ _
      rw [sqNorm_ucoord S _ hBi (hyl v), hzy v]
      have := (hv v).1
      have hR : ((Rsq S.m : ℚ) : ℝ) = Rr S.m ^ 2 := by unfold Rsq Rr; push_cast; ring
      rw [hR]; exact this
  have hw_eq : w = ∑ v, lam v • toE S.m (ucoord S (y v)) := by
    rw [← WithLp.toLp_ofLp (p := 2) w]
    conv_lhs => rw [← hsum]
    rw [WithLp.toLp_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [WithLp.toLp_smul, toE_ucoord S _ hBi (hyl v), hzy v]
  rw [hw_eq]
  apply (convex_convexHull ℝ _).sum_mem (fun v _ => hlam0 v) hlam1
  intro v _
  apply subset_convexHull
  exact ⟨y v, hmem v, rfl⟩
end FourBlockIP350.CV.G2
end
namespace FourBlockIP350.CV
theorem fat_hull : type_of% @FourBlockIP350.CV.G2.fat_hull' := @FourBlockIP350.CV.G2.fat_hull'
end FourBlockIP350.CV


