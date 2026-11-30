-- Prove2me | Definitions.hex_76.hex_38.Def_FourBlockIP350_CV_C
-- name    : FourBlockIP350_CV_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:14.96917+00:00
-- url     : https://prove2.me/theorems/7638f4ad-1d06-5628-a30e-775ba6fffcc3
-- title:
--   Convic minimization: correctness and polynomial time
-- statement:
--   Correctness and polynomial running time of the convic minimization algorithm (Veselov–Gribanov–Zolotykh–Chirkov, Theorem 2.9, with the KZ basis replaced by LLL). The algorithm takes polynomial-time maps $d, \rho$ and $J$.
--
--   1. The comparison cut keeps every domain point that is strictly better than the incumbent.
--   2. One step of the algorithm preserves the invariant.
--   3. The rank $\sum_S \mathrm{rankS}(S)$ of the worklist decreases.
--   4. When the padding is at least $\mathrm{convNeed}(d)$, the run returns a minimizer of $w\mapsto J(\mathrm{ctx}, w)$ over $\mathbb Z^d\cap B_\rho$, provided this function is discretely convic.
--   5. The resulting map $(\mathrm{ctx}, \mathrm{pad})\mapsto$ minimizer is polynomial-time computable. This is `FourBlockIP350.CV.P.convic_poly'`.
-- source:
--   Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598 (Theorem 2.9, Lemmas 1-5); used in the 4-block IP FPT algorithm

import Mathlib
import Definitions.hex_d5.hex_8c.Def_FourBlockIP350_CV_TB
import Definitions.hex_de.hex_04.Def_FourBlockIP350_CV_G2
import Definitions.hex_c5.hex_52.Def_FourBlockIP350_CV_PA
import Theorems.hex_b0.hex_45.Thm_InfoLossLAR_WorstCase_NativeLLL_Uniform_exists_reduce
import Theorems.hex_9b.hex_55.Thm_InfoLossLAR_WorstCase_RegevSketch_native_integer_determinant
section
namespace FourBlockIP350.CV.C
open FourBlockIP350.CV FourBlockIP350.Main Matrix
open scoped BigOperators
def vq (m : ℕ) (l : List ℚ) : Fin m → ℚ := fun i => l.getD i 0
def vz (m : ℕ) (l : List ℤ) : Fin m → ℤ := fun i => l.getD i 0
theorem sum_zipWith_mul {α : Type} [CommRing α] : ∀ (m : ℕ) (a b : List α),
    a.length = m → b.length = m →
    (List.zipWith (· * ·) a b).sum = ∑ i : Fin m, a.getD i 0 * b.getD i 0
  | 0, [], [], _, _ => by simp
  | m+1, x :: a, y :: b, ha, hb => by
      simp only [List.length_cons, add_left_inj] at ha hb
      rw [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ, sum_zipWith_mul m a b ha hb]
      simp
  | 0, _ :: _, _, ha, _ => by simp at ha
  | 0, [], _ :: _, _, hb => by simp at hb
  | _+1, [], _, ha, _ => by simp at ha
  | _+1, _ :: _, [], _, hb => by simp at hb
theorem dotQ_eq {m : ℕ} (a b : QV) (ha : a.length = m) (hb : b.length = m) :
    dotQ a b = ∑ i, vq m a i * vq m b i := sum_zipWith_mul m a b ha hb
theorem dotZ_eq {m : ℕ} (a b : ZV) (ha : a.length = m) (hb : b.length = m) :
    dotZ a b = ∑ i, vz m a i * vz m b i := sum_zipWith_mul m a b ha hb
theorem dotQ_nil (v : QV) : dotQ [] v = 0 := by simp [dotQ]
theorem dotZ_nil (v : ZV) : dotZ [] v = 0 := by simp [dotZ]
@[simp] theorem length_vaddZ (a b : ZV) : (vaddZ a b).length = min a.length b.length := by
  simp [vaddZ]
@[simp] theorem length_vaddQ (a b : QV) : (vaddQ a b).length = min a.length b.length := by
  simp [vaddQ]
@[simp] theorem length_vsubQ (a b : QV) : (vsubQ a b).length = min a.length b.length := by
  simp [vsubQ]
@[simp] theorem length_smulQ (t : ℚ) (a : QV) : (smulQ t a).length = a.length := by simp [smulQ]
@[simp] theorem length_smulZ (t : ℤ) (a : ZV) : (smulZ t a).length = a.length := by simp [smulZ]
@[simp] theorem length_mvQ (A : QM) (v : QV) : (mvQ A v).length = A.length := by simp [mvQ]
@[simp] theorem length_mvZ (A : ZM) (v : ZV) : (mvZ A v).length = A.length := by simp [mvZ]
@[simp] theorem length_combZ (n : ℕ) (Mc : ZM) (y : ZV) : (combZ n Mc y).length = n := by
  simp [combZ]
@[simp] theorem length_trQ (m : ℕ) (A : QM) : (trQ m A).length = m := by simp [trQ]
@[simp] theorem length_colQ (A : QM) (j : ℕ) : (colQ A j).length = A.length := by simp [colQ]
@[simp] theorem length_colZ (A : ZM) (j : ℕ) : (colZ A j).length = A.length := by simp [colZ]
theorem length_toOrig (n : ℕ) (S : Sec) (y : ZV) (h : S.X0.length = n) :
    (toOrig n S y).length = n := by simp [toOrig, h]
theorem length_ucoord (S : Sec) (y : ZV) : (ucoord S y).length = S.Bi.length := by
  simp [ucoord]
theorem getD_mvQ (A : QM) (v : QV) (i : ℕ) : (mvQ A v).getD i 0 = dotQ (A.getD i []) v := by
  unfold mvQ
  have := List.getD_map (f := fun r => dotQ r v) (l := A) (n := i) (d := [])
  rw [dotQ_nil] at this
  exact this
theorem getD_mvZ (A : ZM) (v : ZV) (i : ℕ) : (mvZ A v).getD i 0 = dotZ (A.getD i []) v := by
  unfold mvZ
  have := List.getD_map (f := fun r => dotZ r v) (l := A) (n := i) (d := [])
  rw [dotZ_nil] at this
  exact this
theorem getD_zipWith_of_lt {α : Type} (f : α → α → α) (a b : List α) (d : α) (i : ℕ)
    (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith f a b).getD i d = f (a.getD i d) (b.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ ha,
    List.getD_eq_getElem _ _ hb, List.getElem_zipWith]
theorem getD_map0 {α γ : Type} [Zero α] [Zero γ] (f : α → γ) (hf : f 0 = 0) (l : List α)
    (i : ℕ) : (l.map f).getD i 0 = f (l.getD i 0) := by
  have := List.getD_map (f := f) (l := l) (n := i) (d := 0)
  rwa [hf] at this
theorem castV_cons (x : ℤ) (a : ZV) : castV (x :: a) = (x : ℚ) :: castV a := by
  simp [castV]
theorem castV_nil : castV [] = [] := by simp [castV]
theorem getD_castV (a : ZV) (i : ℕ) : (castV a).getD i 0 = ((a.getD i 0 : ℤ) : ℚ) := by
  induction a generalizing i with
  | nil => simp [castV_nil]
  | cons x a ih =>
    cases i with
    | zero => simp [castV_cons]
    | succ i => rw [castV_cons, List.getD_cons_succ, List.getD_cons_succ, ih]
@[simp] theorem length_castV (a : ZV) : (castV a).length = a.length := by
  induction a with
  | nil => simp [castV_nil]
  | cons x a ih => simp [castV_cons, ih]
theorem getD_smulQ (t : ℚ) (a : QV) (i : ℕ) : (smulQ t a).getD i 0 = t * a.getD i 0 :=
  getD_map0 (fun x : ℚ => t * x) (by simp) a i
theorem getD_smulZ (t : ℤ) (a : ZV) (i : ℕ) : (smulZ t a).getD i 0 = t * a.getD i 0 :=
  getD_map0 (fun x : ℤ => t * x) (by simp) a i
theorem getD_vsubQ (a b : QV) (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (vsubQ a b).getD i 0 = a.getD i 0 - b.getD i 0 :=
  getD_zipWith_of_lt _ a b 0 i ha hb
theorem getD_vaddZ (a b : ZV) (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (vaddZ a b).getD i 0 = a.getD i 0 + b.getD i 0 :=
  getD_zipWith_of_lt _ a b 0 i ha hb
theorem getD_vaddQ (a b : QV) (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (vaddQ a b).getD i 0 = a.getD i 0 + b.getD i 0 :=
  getD_zipWith_of_lt _ a b 0 i ha hb
theorem getD_range_map {α : Type} (n : ℕ) (f : ℕ → α) (d : α) (i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
theorem getD_combZ (n : ℕ) (Mc : ZM) (y : ZV) (i : ℕ) (hi : i < n) :
    (combZ n Mc y).getD i 0 = dotZ (Mc.map (fun col => col.getD i 0)) y :=
  getD_range_map n _ 0 i hi
theorem row_len {α : Type} {m : ℕ} {A : List (List α)} (h : IsSqM m A) (i : ℕ) :
    (A.getD i []).length = m ∨ A.getD i [] = [] := by
  by_cases hi : i < A.length
  · left; rw [List.getD_eq_getElem _ _ hi]; exact h.2 _ (List.getElem_mem hi)
  · right; rw [List.getD_eq_default _ _ (by omega)]
theorem dotQ_row {m : ℕ} (r v : QV) (hr : r.length = m ∨ r = []) (hv : v.length = m) :
    dotQ r v = ∑ j : Fin m, r.getD j 0 * vq m v j := by
  rcases hr with hr | hr
  · exact dotQ_eq r v hr hv
  · subst hr; simp [dotQ]
theorem dotZ_row {m : ℕ} (r v : ZV) (hr : r.length = m ∨ r = []) (hv : v.length = m) :
    dotZ r v = ∑ j : Fin m, r.getD j 0 * vz m v j := by
  rcases hr with hr | hr
  · exact dotZ_eq r v hr hv
  · subst hr; simp [dotZ]
theorem vq_mvQ {m : ℕ} (A : QM) (v : QV) (hA : IsSqM m A) (hv : v.length = m) :
    vq m (mvQ A v) = toMQ m A *ᵥ vq m v := by
  funext i
  simp only [vq, getD_mvQ, mulVec, dotProduct, toMQ, Matrix.of_apply]
  exact dotQ_row _ v (row_len hA i) hv
theorem vq_vsubQ {m : ℕ} (a b : QV) (ha : a.length = m) (hb : b.length = m) :
    vq m (vsubQ a b) = vq m a - vq m b := by
  funext i; simp only [vq, Pi.sub_apply]
  exact getD_vsubQ a b i (by omega) (by omega)
theorem vq_castV {m : ℕ} (a : ZV) : vq m (castV a) = fun i => ((vz m a i : ℤ) : ℚ) := by
  funext i; simp only [vq, vz]; exact getD_castV a i
theorem vq_smulQ {m : ℕ} (t : ℚ) (a : QV) : vq m (smulQ t a) = t • vq m a := by
  funext i; simp only [vq, Pi.smul_apply, smul_eq_mul]; exact getD_smulQ t a i
theorem toMQ_trQ {m : ℕ} (A : QM) : toMQ m (trQ m A) = (toMQ m A)ᵀ := by
  ext i j
  simp only [toMQ, trQ, Matrix.of_apply, Matrix.transpose_apply]
  rw [getD_range_map m _ [] i i.2]
  unfold colQ
  have := List.getD_map (f := fun r : QV => r.getD (i : ℕ) 0) (l := A) (n := j) (d := [])
  simpa using this
theorem isSq_trQ {m : ℕ} (A : QM) (hA : A.length = m) : IsSqM m (trQ m A) := by
  refine ⟨by simp, fun r hr => ?_⟩
  simp only [trQ, List.mem_map, List.mem_range] at hr
  obtain ⟨j, -, rfl⟩ := hr
  simp [hA]
theorem inv_left_of_right {m : ℕ} (B Bi : Matrix (Fin m) (Fin m) ℚ) (h : B * Bi = 1) :
    Bi * B = 1 := mul_eq_one_comm.mp h
end FourBlockIP350.CV.C
end
section
namespace FourBlockIP350.CV.C
open FourBlockIP350.CV FourBlockIP350.Main Matrix
open scoped BigOperators
theorem rankS_pos {n L : ℕ} (S : Sec) (hG : Good n L S) : 1 ≤ rankS S := by
  unfold rankS
  obtain ⟨-, -, -, h0, hk, -⟩ := hG
  rcases hm : S.m with _ | m
  · rw [h0 hm]; simp [Steps]
  · rw [hm] at hk
    simp only [Steps]; omega
theorem rankL_pos {n L : ℕ} (l : List Sec) (hG : ∀ S ∈ l, Good n L S) (hne : l ≠ []) :
    1 ≤ rankL l := by
  obtain ⟨S, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  have := rankS_pos S (hG S (by simp))
  simp [rankL]; omega
def gOf (n ρ : ℕ) (S : Sec) (pts : List ZV) : ZV :=
  S.Mc.map (fun col => dotZ col (toOrig n S (pts.getD (pts.findIdx
    (fun y => !inDom ρ (toOrig n S y))) [])))
theorem step_cases {β : Type} (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ)
    (J : β × List ℤ → ℤ) (e : β × List Unit) (S : Sec) (rest : List Sec) (inc : Inc) :
    let n := d e.1
    let H := basisH lll S
    let Hi := hiOf detL S.m H
    let pts := enumPts e.2.length S H Hi
    let iBad := pts.findIdx (fun y => !inDom (ρ e.1) (toOrig n S y))
    let g := gOf n (ρ e.1) S pts
    let xs := pts.map (toOrig n S)
    let vals := xs.map (fun x => J (e.1, x))
    let inc' := (xs.zip vals).foldl better inc
    let q := mvQ S.Bi (vsubQ (castV (pts.getD (argmaxZ vals) [])) S.c)
    let r := step lll detL d ρ J e (S :: rest, inc)
    (S.m = 0 ∧ r = (rest, if inDom (ρ e.1) S.X0 then better inc (S.X0, J (e.1, S.X0)) else inc)) ∨
    (S.m ≠ 0 ∧ isThin S H = true ∧
      r = (children n e.2.length S H Hi (argmaxQ (tauSq S H)) ++ rest, inc)) ∨
    (S.m ≠ 0 ∧ isThin S H = false ∧ iBad < pts.length ∧ g.all (· = 0) = true ∧ r = (rest, inc)) ∨
    (S.m ≠ 0 ∧ isThin S H = false ∧ iBad < pts.length ∧ g.all (· = 0) = false ∧
      r = (cutUpd S (mvQ (trQ S.m S.B) (castV g)) :: rest, inc)) ∨
    (S.m ≠ 0 ∧ isThin S H = false ∧ ¬ iBad < pts.length ∧ pts = [] ∧ r = (rest, inc)) ∨
    (S.m ≠ 0 ∧ isThin S H = false ∧ ¬ iBad < pts.length ∧ pts ≠ [] ∧ q.all (· = 0) = true ∧
      r = (rest, inc')) ∨
    (S.m ≠ 0 ∧ isThin S H = false ∧ ¬ iBad < pts.length ∧ pts ≠ [] ∧ q.all (· = 0) = false ∧
      r = (cutUpd S q :: rest, inc')) := by
  intro n H Hi pts iBad g xs vals inc' q r
  have hr : r = if S.m = 0 then
      (rest, if inDom (ρ e.1) S.X0 then better inc (S.X0, J (e.1, S.X0)) else inc)
    else if isThin S H then (children n e.2.length S H Hi (argmaxQ (tauSq S H)) ++ rest, inc)
    else if iBad < pts.length then
      (if g.all (· = 0) then (rest, inc) else (cutUpd S (mvQ (trQ S.m S.B) (castV g)) :: rest, inc))
    else if pts.isEmpty then (rest, inc)
    else if q.all (· = 0) then (rest, inc') else (cutUpd S q :: rest, inc') := rfl
  by_cases h0 : S.m = 0
  · left; refine ⟨h0, ?_⟩; rw [hr, if_pos h0]
  rw [if_neg h0] at hr
  right
  by_cases hth : isThin S H = true
  · left; refine ⟨h0, hth, ?_⟩; rw [hr, if_pos hth]
  rw [if_neg hth] at hr
  replace hth : isThin S H = false := by simpa using hth
  right
  by_cases hb : iBad < pts.length
  · rw [if_pos hb] at hr
    by_cases hg : g.all (· = 0) = true
    · left; refine ⟨h0, hth, hb, hg, ?_⟩; rw [hr, if_pos hg]
    · right; left
      refine ⟨h0, hth, hb, by simpa using hg, ?_⟩; rw [hr, if_neg hg]
  rw [if_neg hb] at hr
  right; right
  by_cases he : pts = []
  · left; refine ⟨h0, hth, hb, he, ?_⟩
    rw [hr, if_pos (by simp [pts] at he ⊢; exact he)]
  rw [if_neg (by simpa [pts] using he)] at hr
  right
  by_cases hq : q.all (· = 0) = true
  · left; refine ⟨h0, hth, hb, he, hq, ?_⟩; rw [hr, if_pos hq]
  · right; refine ⟨h0, hth, hb, he, by simpa using hq, ?_⟩; rw [hr, if_neg hq]
theorem ext_getD0 {α : Type} [Zero α] (a b : List α) (h : a.length = b.length)
    (hg : ∀ i < a.length, a.getD i 0 = b.getD i 0) : a = b := by
  apply List.ext_getElem h
  intro i h1 h2
  have := hg i h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
theorem sqNormQ_eq {m : ℕ} (a : QV) (ha : a.length = m) : sqNormQ a = ∑ i, vq m a i ^ 2 := by
  unfold sqNormQ; rw [dotQ_eq a a ha ha]; simp [sq]
theorem cmax_mono (m : ℕ) {a b : ℕ} (h : a ≤ b) : cmax m a ≤ cmax m b :=
  Nat.mul_le_mul_left _ (Nat.size_le_size h)
theorem Rch_mono (m : ℕ) {a b : ℕ} (h : a ≤ b) : Rch m a ≤ Rch m b := by
  unfold Rch
  have hc := cmax_mono m h
  have h1 : 2 ^ (cmax m a + 2) ≤ 2 ^ (cmax m b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left (m ^ 3 * 2 ^ (m ^ 2)) h) h1
  omega
theorem Steps_mono : ∀ (m : ℕ) {a b : ℕ}, a ≤ b → Steps m a ≤ Steps m b
  | 0, _, _, _ => le_rfl
  | k + 1, a, b, h => by
    simp only [Steps]
    have h1 := cmax_mono (k + 1) h
    have h2 := Nat.mul_le_mul_left (Kb (k + 1)) (Steps_mono k (Rch_mono (k + 1) h))
    omega
theorem rankL_cons (S : Sec) (l : List Sec) : rankL (S :: l) = rankS S + rankL l := by
  simp [rankL]
theorem rankL_append (a b : List Sec) : rankL (a ++ b) = rankL a + rankL b := by
  simp [rankL]
theorem rankL_le (l : List Sec) (B : ℕ) (h : ∀ x ∈ l, rankS x ≤ B) : rankL l ≤ l.length * B := by
  induction l with
  | nil => simp [rankL]
  | cons x l ih =>
    rw [rankL_cons, List.length_cons, Nat.succ_mul]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega
theorem mem_castV {x : ℤ} {g : ZV} (h : x ∈ g) : (x : ℚ) ∈ castV g := by
  induction g with
  | nil => simp at h
  | cons y g ih =>
    rw [castV_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)
theorem vq_eq_zero_iff {m : ℕ} (l : QV) (hl : l.length = m) : vq m l = 0 ↔ ∀ x ∈ l, x = 0 := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := congrFun h ⟨i, by omega⟩
    simp only [vq, Pi.zero_apply] at this
    rwa [List.getD_eq_getElem _ _ hi] at this
  · intro h; funext i
    simp only [vq, Pi.zero_apply]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h _ (List.getElem_mem _)
theorem trQ_ne_zero {m : ℕ} (B Bi : QM) (hB : IsSqM m B) (hBi : IsSqM m Bi)
    (hinv : toMQ m B * toMQ m Bi = 1) (g : QV) (hg : g.length = m) (hg0 : ∃ x ∈ g, x ≠ 0) :
    ∃ x ∈ mvQ (trQ m B) g, x ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 : vq m (mvQ (trQ m B) g) = 0 := (vq_eq_zero_iff _ (by simp)).2 hc
  rw [vq_mvQ _ _ (isSq_trQ B hB.1) hg, toMQ_trQ] at h1
  have h2 : vq m g = 0 := by
    have := congrArg (fun v => (toMQ m Bi)ᵀ *ᵥ v) h1
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
    rwa [← Matrix.transpose_mul, hinv, Matrix.transpose_one, Matrix.one_mulVec] at this
  obtain ⟨x, hx, hx0⟩ := hg0
  exact hx0 ((vq_eq_zero_iff g hg).1 h2 x hx)
theorem ofFn_getD {n : ℕ} (l : ZV) (hl : l.length = n) :
    List.ofFn (fun i : Fin n => l.getD i 0) = l := by
  apply ext_getD0 _ _ (by simp [hl])
  intro i hi
  simp only [List.length_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp
theorem getD_ofFn {n : ℕ} (z : Fin n → ℤ) (i : Fin n) : (List.ofFn z).getD i 0 = z i := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp
theorem sqNormZ_ofFn {n : ℕ} (z : Fin n → ℤ) : sqNormZ (List.ofFn z) = ∑ i, z i ^ 2 := by
  unfold sqNormZ
  rw [dotZ_eq (m := n) _ _ (by simp) (by simp)]
  simp only [vz, getD_ofFn, sq]
theorem inDom_ofFn {n ρ : ℕ} (z : Fin n → ℤ) :
    inDom ρ (List.ofFn z) = true ↔ z ∈ BallLattice n (ρ : ℝ) := by
  simp only [inDom, decide_eq_true_eq, BallLattice, Set.mem_setOf_eq, sqNormZ_ofFn]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h
theorem getD_map_col (Mc : ZM) (i j : ℕ) :
    (Mc.map (fun col => col.getD i 0)).getD j 0 = (Mc.getD j []).getD i 0 := by
  have := List.getD_map (f := fun col : ZV => col.getD i 0) (l := Mc) (n := j) (d := [])
  simpa using this
theorem getD_map_dot (Mc : ZM) (x : ZV) (j : ℕ) :
    (Mc.map (fun col => dotZ col x)).getD j 0 = dotZ (Mc.getD j []) x := by
  have := List.getD_map (f := fun col : ZV => dotZ col x) (l := Mc) (n := j) (d := [])
  rw [dotZ_nil] at this; exact this
theorem rowZ_len {n : ℕ} {Mc : ZM} (h : ∀ col ∈ Mc, col.length = n) (j : ℕ) :
    (Mc.getD j []).length = n ∨ Mc.getD j [] = [] := by
  by_cases hj : j < Mc.length
  · left; rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · right; rw [List.getD_eq_default _ _ (by omega)]
theorem dot_toOrig (n : ℕ) (S : Sec) (x y : ZV) (hx : x.length = n) (hX0 : S.X0.length = n)
    (hMc : ∀ col ∈ S.Mc, col.length = n) (hy : y.length = S.Mc.length) :
    dotZ x (toOrig n S y) = dotZ x S.X0 + dotZ (S.Mc.map (fun col => dotZ col x)) y := by
  set k := S.Mc.length with hk
  rw [dotZ_eq (m := n) x _ hx (length_toOrig n S y hX0), dotZ_eq (m := n) x _ hx hX0,
    dotZ_eq (m := k) _ y (by simp [hk]) hy]
  have h1 : ∀ i : Fin n, vz n (toOrig n S y) i =
      vz n S.X0 i + ∑ j : Fin k, (S.Mc.getD j []).getD i 0 * vz k y j := by
    intro i
    simp only [vz, toOrig]
    rw [getD_vaddZ _ _ _ (by omega) (by simp), getD_combZ n _ y i i.2,
      dotZ_eq (m := k) _ y (by simp [hk]) hy]
    simp only [vz, getD_map_col]
  have h2 : ∀ j : Fin k, vz k (S.Mc.map (fun col => dotZ col x)) j =
      ∑ i : Fin n, (S.Mc.getD j []).getD i 0 * vz n x i := by
    intro j
    simp only [vz]
    rw [getD_map_dot]
    exact dotZ_row _ x (rowZ_len hMc j) hx
  simp only [h1, h2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring
theorem rr_nonneg (m : ℕ) (hm : 0 < m) : 0 ≤ rr m := by
  unfold rr
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  apply mul_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by positivity)]
  nlinarith
theorem foldl_argmax_lt {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] (N : ℕ) :
    ∀ (l : List (α × ℕ)) (acc : α × ℕ), acc.2 < N → (∀ p ∈ l, p.2 < N) →
      (l.foldl (fun (acc : α × ℕ) p => if acc.1 < p.1 then p else acc) acc).2 < N
  | [], acc, h, _ => h
  | p :: l, acc, h, hl => by
    simp only [List.foldl_cons]
    apply foldl_argmax_lt N l _ _ (fun q hq => hl q (by simp [hq]))
    split_ifs
    · exact hl p (by simp)
    · exact h
theorem mem_zip_range_lt {α : Type} (l : List α) (p : α × ℕ) (h : p ∈ l.zip (List.range l.length)) :
    p.2 < l.length := by
  have := List.of_mem_zip h
  simpa using this.2
theorem argmaxQ_lt (l : QV) (h : l ≠ []) : argmaxQ l < l.length := by
  unfold argmaxQ
  apply foldl_argmax_lt
  · show 0 < l.length; exact List.length_pos_iff.2 h
  · exact fun p hp => mem_zip_range_lt l p hp
theorem argmaxZ_lt (l : List ℤ) (h : l ≠ []) : argmaxZ l < l.length := by
  unfold argmaxZ
  apply foldl_argmax_lt
  · show 0 < l.length; exact List.length_pos_iff.2 h
  · exact fun p hp => mem_zip_range_lt l p hp
end FourBlockIP350.CV.C
end
section
namespace FourBlockIP350.CV.C
open FourBlockIP350.CV FourBlockIP350.Main Matrix
open scoped BigOperators
theorem foldl_amax_mem : ∀ (L : List (ℤ × ℕ)) (acc : ℤ × ℕ),
    L.foldl (fun (acc : ℤ × ℕ) p => if acc.1 < p.1 then p else acc) acc = acc ∨
    L.foldl (fun (acc : ℤ × ℕ) p => if acc.1 < p.1 then p else acc) acc ∈ L
  | [], acc => Or.inl rfl
  | p :: L, acc => by
    simp only [List.foldl_cons]
    rcases foldl_amax_mem L (if acc.1 < p.1 then p else acc) with h | h
    · rw [h]; split_ifs
      · right; simp
      · left; rfl
    · right; exact List.mem_cons_of_mem _ h
theorem foldl_amax_ge : ∀ (L : List (ℤ × ℕ)) (acc : ℤ × ℕ),
    acc.1 ≤ (L.foldl (fun (acc : ℤ × ℕ) p => if acc.1 < p.1 then p else acc) acc).1 ∧
    ∀ p ∈ L, p.1 ≤ (L.foldl (fun (acc : ℤ × ℕ) p => if acc.1 < p.1 then p else acc) acc).1
  | [], acc => ⟨le_rfl, by simp⟩
  | p :: L, acc => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_amax_ge L (if acc.1 < p.1 then p else acc)
    have hp : acc.1 ≤ (if acc.1 < p.1 then p else acc).1 ∧ p.1 ≤ (if acc.1 < p.1 then p else acc).1 := by
      split_ifs with h
      · exact ⟨le_of_lt h, le_rfl⟩
      · exact ⟨le_rfl, by omega⟩
    refine ⟨le_trans hp.1 h1, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact le_trans hp.2 h1
    · exact h2 q hq
theorem mem_zip_range (l : List ℤ) (p : ℤ × ℕ) (h : p ∈ l.zip (List.range l.length)) :
    p.1 = l.getD p.2 0 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_zip, List.length_range, min_self] at hi
  simp [List.getElem_zip, List.getElem?_eq_getElem hi]
theorem argmaxZ_max (l : List ℤ) (a : ℤ) (ha : a ∈ l) : a ≤ l.getD (argmaxZ l) 0 := by
  unfold argmaxZ
  set R := (l.zip (List.range l.length)).foldl
    (fun (acc : ℤ × ℕ) p => if acc.1 < p.1 then p else acc) ((l.headD 0), 0) with hR
  have hval : R.1 = l.getD R.2 0 := by
    rcases foldl_amax_mem (l.zip (List.range l.length)) ((l.headD 0), 0) with h | h
    · rw [← hR] at h; rw [h]; cases l <;> simp
    · rw [← hR] at h; exact mem_zip_range l R h
  rw [← hval]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hmem : (l[i], i) ∈ l.zip (List.range l.length) := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp⟩
  exact (foldl_amax_ge _ _).2 _ hmem
theorem incone_add {k : ℕ} {C : Set (RVec k)} {u v : RVec k} (hu : InCone C u) (hv : InCone C v) :
    InCone C (u + v) := by
  obtain ⟨a, p, l, hp, rfl⟩ := hu
  obtain ⟨b, q, l', hq, rfl⟩ := hv
  refine ⟨a + b, Fin.append p q, Fin.append l l', fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hp i
    · simp only [Fin.append_right]; exact hq i
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
theorem incone_smul {k : ℕ} {C : Set (RVec k)} {u : RVec k} (hu : InCone C u) {c : ℝ}
    (hc : 0 ≤ c) : InCone C (c • u) := by
  obtain ⟨a, p, l, hp, rfl⟩ := hu
  refine ⟨a, p, fun i => c * l i, fun i => ⟨(hp i).1, mul_nonneg hc (hp i).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [mul_smul]
theorem incone_single {k : ℕ} {C : Set (RVec k)} {u : RVec k} (hu : u ∈ C) : InCone C u :=
  ⟨1, fun _ => u, fun _ => 1, fun _ => ⟨hu, zero_le_one⟩, by simp⟩
def MR (n m : ℕ) (Mc : ZM) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => (((Mc.getD j []).getD i 0 : ℤ) : ℝ)
def RV (m : ℕ) (a : ZV) : Fin m → ℝ := fun j => ((a.getD j 0 : ℤ) : ℝ)
def OV (n : ℕ) (S : Sec) (a : ZV) : Fin n → ℝ := fun i => (((toOrig n S a).getD i 0 : ℤ) : ℝ)
theorem getD_toOrig (n : ℕ) (S : Sec) (a : ZV) (hX0 : S.X0.length = n) (ha : a.length = S.m)
    (hMc : S.Mc.length = S.m) (i : Fin n) :
    (toOrig n S a).getD i 0 = S.X0.getD i 0 + ∑ j : Fin S.m, (S.Mc.getD j []).getD i 0 * a.getD j 0 := by
  simp only [toOrig]
  rw [getD_vaddZ _ _ _ (by omega) (by simp), getD_combZ n _ a i i.2,
    dotZ_eq (m := S.m) _ a (by simp [hMc]) ha]
  simp only [vz, getD_map_col]
theorem OV_sub (n : ℕ) (S : Sec) (a b : ZV) (hX0 : S.X0.length = n) (ha : a.length = S.m)
    (hb : b.length = S.m) (hMc : S.Mc.length = S.m) :
    OV n S a - OV n S b = MR n S.m S.Mc *ᵥ (RV S.m a - RV S.m b) := by
  funext i
  simp only [OV, Pi.sub_apply, getD_toOrig n S a hX0 ha hMc i, getD_toOrig n S b hX0 hb hMc i,
    mulVec, dotProduct, MR, RV, Matrix.of_apply]
  push_cast
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring
noncomputable def BR (m : ℕ) (B : QM) : Matrix (Fin m) (Fin m) ℝ := (toMQ m B).map (Rat.castHom ℝ)
theorem BR_U (S : Sec) (hB : IsSqM S.m S.B) (hBi : IsSqM S.m S.Bi)
    (hinv : toMQ S.m S.B * toMQ S.m S.Bi = 1) (a b : ZV) (ha : a.length = S.m)
    (hb : b.length = S.m) :
    BR S.m S.B *ᵥ (WithLp.ofLp (toE S.m (ucoord S a)) - WithLp.ofLp (toE S.m (ucoord S b))) =
      RV S.m a - RV S.m b := by
  have hc : S.c.length = S.m := rfl
  have hq : toMQ S.m S.B *ᵥ (vq S.m (ucoord S a) - vq S.m (ucoord S b)) =
      vq S.m (castV a) - vq S.m (castV b) := by
    unfold ucoord
    rw [vq_mvQ _ _ hBi (by simp [ha, hc]), vq_mvQ _ _ hBi (by simp [hb, hc]),
      vq_vsubQ _ _ (by simp [ha]) hc, vq_vsubQ _ _ (by simp [hb]) hc, ← Matrix.mulVec_sub,
      sub_sub_sub_cancel_right, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hU : ∀ v : QV, WithLp.ofLp (toE S.m v) = (Rat.castHom ℝ) ∘ vq S.m v := fun v => rfl
  rw [hU, hU]
  have : (⇑(Rat.castHom ℝ) ∘ vq S.m (ucoord S a)) - (⇑(Rat.castHom ℝ) ∘ vq S.m (ucoord S b)) =
      ⇑(Rat.castHom ℝ) ∘ (vq S.m (ucoord S a) - vq S.m (ucoord S b)) := by
    funext i; simp
  rw [this]
  funext i
  have h2 := RingHom.map_mulVec (Rat.castHom ℝ) (toMQ S.m S.B)
    (vq S.m (ucoord S a) - vq S.m (ucoord S b)) i
  simp only [BR]
  rw [← h2, hq]
  simp [RV, vq_castV, vz]
noncomputable def Lmap (n : ℕ) (S : Sec) : EuclideanSpace ℝ (Fin S.m) →ₗ[ℝ] (Fin n → ℝ) :=
  (MR n S.m S.Mc).mulVecLin ∘ₗ (BR S.m S.B).mulVecLin ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin S.m → ℝ)).toLinearMap
theorem Lmap_diff (n : ℕ) (S : Sec) (hS : WF n S) (a b : ZV) (ha : a.length = S.m)
    (hb : b.length = S.m) :
    Lmap n S (toE S.m (ucoord S a) - toE S.m (ucoord S b)) = OV n S a - OV n S b := by
  obtain ⟨-, hX0, hMc, -, hB, hBi, hinv⟩ := hS
  rw [OV_sub n S a b hX0 ha hb hMc, ← BR_U S hB hBi hinv a b ha hb]
  simp [Lmap, Matrix.mulVecLin_apply]
theorem norm_toE_sq (m : ℕ) (v : QV) (hv : v.length = m) :
    ‖toE m v‖ ^ 2 = ((sqNormQ v : ℚ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, sqNormQ_eq v hv]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show ‖(((v.getD i 0 : ℚ)) : ℝ)‖ ^ 2 = (((v.getD i 0 : ℚ) : ℝ)) ^ 2
  rw [Real.norm_eq_abs, sq_abs]
theorem inner_toE (m : ℕ) (a b : QV) (ha : a.length = m) (hb : b.length = m) :
    inner ℝ (toE m a) (toE m b) = ((dotQ a b : ℚ) : ℝ) := by
  rw [dotQ_eq a b ha hb]
  simp [PiLp.inner_apply, toE, vq, mul_comm]
theorem rr_pos (m : ℕ) (hm : 0 < m) : 0 < rr m := by
  unfold rr
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  apply mul_pos (by positivity)
  rw [sub_pos, div_lt_one (by positivity)]
  nlinarith
theorem cmp_keep' {n ρ : ℕ} (f : ZV → ℤ) (S : Sec) (H Hi : ZM) (P : ℕ) (hS : WF n S)
    (hm : 0 < S.m) (hH : IsSqM S.m H) (hHi : IsSqM S.m Hi) (hinv : toMZ S.m H * toMZ S.m Hi = 1)
    (hdef : (tauSq S H).prod ≤ 2 ^ (2 * S.m ^ 2) * (toMQ S.m S.Bi).det ^ 2)
    (hfat : isThin S H = false) (hP : (2 * Ym S.m + 1) ^ S.m ≤ P)
    (hconv : DiscreteConvic (BallLattice n (ρ : ℝ)) (fun w => ((f (List.ofFn w) : ℤ) : ℝ)))
    (hdom : ∀ y ∈ enumPts P S H Hi, inDom ρ (toOrig n S y) = true)
    (y : ZV) (hy : y.length = S.m) (hE : InEll S y) (hyD : inDom ρ (toOrig n S y) = true)
    (hlt : f (toOrig n S y) < f (toOrig n S ((enumPts P S H Hi).getD
      (argmaxZ (((enumPts P S H Hi).map (toOrig n S)).map f)) []))) :
    (∃ x ∈ mvQ S.Bi (vsubQ (castV ((enumPts P S H Hi).getD
        (argmaxZ (((enumPts P S H Hi).map (toOrig n S)).map f)) [])) S.c), x ≠ 0) ∧
    InEll (cutUpd S (mvQ S.Bi (vsubQ (castV ((enumPts P S H Hi).getD
        (argmaxZ (((enumPts P S H Hi).map (toOrig n S)).map f)) [])) S.c))) y := by
  set pts := enumPts P S H Hi with hpts
  set vals := (pts.map (toOrig n S)).map f with hvals
  set xs := pts.getD (argmaxZ vals) [] with hxs
  have hX0 : S.X0.length = n := hS.2.1
  have hfh := fat_hull S H Hi P hS hm hH hHi hinv hdef hfat hP
  have hne : pts ≠ [] := by
    intro he
    have h0 := hfh.2 0 (by simpa using (rr_pos S.m hm).le)
    rw [← hpts, he] at h0
    simp at h0
  have hklt : argmaxZ vals < pts.length := by
    have := argmaxZ_lt vals (by simpa [hvals] using hne)
    simpa [hvals] using this
  have hxsm : xs ∈ pts := by
    rw [hxs, List.getD_eq_getElem _ _ hklt]; exact List.getElem_mem hklt
  have hxsl : xs.length = S.m := (hfh.1 xs hxsm).1
  have hxsR : sqNormQ (ucoord S xs) ≤ Rsq S.m := (hfh.1 xs hxsm).2
  have hmax : ∀ p ∈ pts, f (toOrig n S p) ≤ f (toOrig n S xs) := by
    intro p hp
    have h1 := argmaxZ_max vals (f (toOrig n S p))
      (by rw [hvals]; exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩)
    have h2 : vals.getD (argmaxZ vals) 0 = f (toOrig n S xs) := by
      rw [List.getD_eq_getElem _ _ (by simpa [hvals] using hklt), hxs,
        List.getD_eq_getElem _ _ hklt]
      simp [hvals]
    rwa [h2] at h1
  set D := BallLattice n (ρ : ℝ) with hD
  set h : ZVec n → ℝ := fun w => ((f (List.ofFn w) : ℤ) : ℝ) with hh
  have hpt : ∀ p : ZV, p.length = S.m → inDom ρ (toOrig n S p) = true →
      (fun i : Fin n => (toOrig n S p).getD i 0) ∈ D ∧
      h (fun i : Fin n => (toOrig n S p).getD i 0) = ((f (toOrig n S p) : ℤ) : ℝ) := by
    intro p _ hpD
    have hof := ofFn_getD (toOrig n S p) (length_toOrig n S p hX0)
    refine ⟨?_, ?_⟩
    · rw [hD, ← inDom_ofFn, hof]; exact hpD
    · simp only [hh, hof]
  set yh := fun i : Fin n => (toOrig n S xs).getD i 0 with hyh
  obtain ⟨hyhD, hyhv⟩ := hpt xs hxsl (hdom xs hxsm)
  set C := {u : RVec n | ∃ x ∈ D, h x ≤ h yh ∧ u = realVec yh - realVec x} with hC
  set xU := toE S.m (ucoord S xs) with hxU
  set zU := toE S.m (ucoord S y) with hzU
  have hnocone : ¬ ∃ w : EuclideanSpace ℝ (Fin S.m), ∃ t : ℝ,
      ‖w‖ ≤ rr S.m ∧ 0 ≤ t ∧ zU - xU = t • (xU - w) := by
    rintro ⟨w, t, hw, ht, heq⟩
    set T := {v : EuclideanSpace ℝ (Fin S.m) | InCone C (Lmap n S (xU - v))} with hT
    have hTc : Convex ℝ T := by
      intro v1 h1 v2 h2 a b ha hb hab
      have e : xU - (a • v1 + b • v2) = a • (xU - v1) + b • (xU - v2) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      show InCone C (Lmap n S (xU - (a • v1 + b • v2)))
      rw [e, map_add, map_smul, map_smul]
      exact incone_add (incone_smul h1 ha) (incone_smul h2 hb)
    have hsub : (fun y => toE S.m (ucoord S y)) '' {y | y ∈ pts} ⊆ T := by
      rintro _ ⟨p, hp, rfl⟩
      have hpl : p.length = S.m := (hfh.1 p hp).1
      show InCone C (Lmap n S (xU - toE S.m (ucoord S p)))
      rw [hxU, Lmap_diff n S hS xs p hxsl hpl]
      apply incone_single
      obtain ⟨hpD, hpv⟩ := hpt p hpl (hdom p hp)
      refine ⟨_, hpD, ?_, rfl⟩
      rw [hpv, hyhv]
      exact_mod_cast hmax p hp
    have hwT : w ∈ T := convexHull_min hsub hTc (hfh.2 w hw)
    have hcone : InCone C (Lmap n S (zU - xU)) := by
      rw [heq, map_smul]; exact incone_smul hwT ht
    rw [hzU, hxU, Lmap_diff n S hS y xs hy hxsl] at hcone
    have hyD' := hpt y hy hyD
    have := hconv yh hyhD _ hyD'.1 hcone
    rw [hyhv, hyD'.2] at this
    have : f (toOrig n S xs) ≤ f (toOrig n S y) := by exact_mod_cast this
    omega
  have hql : (ucoord S xs).length = S.m := by rw [length_ucoord, hS.2.2.2.2.2.1.1]
  have hul : (ucoord S y).length = S.m := by rw [length_ucoord, hS.2.2.2.2.2.1.1]
  have hq0 : ∃ x ∈ ucoord S xs, x ≠ 0 := by
    by_contra hc
    push Not at hc
    have hv0 : vq S.m (ucoord S xs) = 0 := (vq_eq_zero_iff _ hql).2 hc
    have hx0 : xU = 0 := by
      have : WithLp.ofLp xU = 0 := by
        funext i
        show (((ucoord S xs).getD i 0 : ℚ) : ℝ) = 0
        have := congrFun hv0 i
        simp only [vq, Pi.zero_apply] at this
        rw [this]; simp
      exact (WithLp.ofLp_eq_zero 2).1 this
    apply hnocone
    rw [hx0]
    by_cases hz : zU = 0
    · exact ⟨0, 0, by simpa using (rr_pos S.m hm).le, le_rfl, by simp [hz]⟩
    · have hzn : 0 < ‖zU‖ := norm_pos_iff.2 hz
      have hr := rr_pos S.m hm
      refine ⟨-(rr S.m / ‖zU‖) • zU, ‖zU‖ / rr S.m, ?_, by positivity, ?_⟩
      · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity),
          div_mul_cancel₀ _ hzn.ne']
      · rw [sub_zero, zero_sub, neg_smul, neg_neg, smul_smul, div_mul_div_comm, mul_comm (‖zU‖) (rr S.m),
          div_self (by positivity), one_smul]
  refine ⟨hq0, ?_⟩
  obtain ⟨-, -, -, hcont⟩ := cut_contain S (ucoord S xs) hS hm hql hq0
  apply hcont y hy hE
  have hm1 : (0 : ℝ) < S.m := by exact_mod_cast hm
  have hxn : ‖xU‖ ≤ 1 / (128 * (S.m : ℝ)) := by
    have h1 : ‖xU‖ ^ 2 ≤ (1 / (128 * (S.m : ℝ))) ^ 2 := by
      rw [hxU, norm_toE_sq _ _ hql]
      have : ((sqNormQ (ucoord S xs) : ℚ) : ℝ) ≤ ((Rsq S.m : ℚ) : ℝ) := by exact_mod_cast hxsR
      rw [div_pow, one_pow]
      unfold Rsq at this; push_cast at this; exact this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h1
  have hzn : ‖zU‖ ≤ 1 := by
    have h1 : ‖zU‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hzU, norm_toE_sq _ _ hul, one_pow]
      exact_mod_cast hE
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h1
  have hcc := cone_cut hm xU zU hxn hzn hnocone
  rw [hxU, hzU, inner_toE _ _ _ hql hul] at hcc
  by_cases ha : dotQ (ucoord S xs) (ucoord S y) ≤ 0
  · left; exact ha
  right
  push Not at ha
  have ha' : (0 : ℝ) < ((dotQ (ucoord S xs) (ucoord S y) : ℚ) : ℝ) := by exact_mod_cast ha
  have h2 : ((dotQ (ucoord S xs) (ucoord S y) : ℚ) : ℝ) ^ 2 ≤
      (‖toE S.m (ucoord S xs)‖ / (64 * (S.m : ℝ))) ^ 2 :=
    pow_le_pow_left₀ ha'.le hcc 2
  rw [div_pow, norm_toE_sq _ _ hql] at h2
  have : ((dotQ (ucoord S xs) (ucoord S y) ^ 2 : ℚ) : ℝ) ≤
      ((sqNormQ (ucoord S xs) / (64 * (S.m : ℚ)) ^ 2 : ℚ) : ℝ) := by
    push_cast; exact h2
  exact_mod_cast this
end FourBlockIP350.CV.C
end
namespace FourBlockIP350.CV
theorem cmp_keep : type_of% @FourBlockIP350.CV.C.cmp_keep' := @FourBlockIP350.CV.C.cmp_keep'
end FourBlockIP350.CV
section
namespace FourBlockIP350.CV.C
open FourBlockIP350.CV FourBlockIP350.Main Matrix
open scoped BigOperators
def IncOK (n ρ : ℕ) (f : ZV → ℤ) (a : Inc) : Prop :=
  a.1.length = n ∧ inDom ρ a.1 = true ∧ a.2 = f a.1
theorem better_ok {n ρ : ℕ} {f : ZV → ℤ} {a b : Inc} (ha : IncOK n ρ f a) (hb : IncOK n ρ f b) :
    IncOK n ρ f (better a b) ∧ (better a b).2 ≤ a.2 ∧ (better a b).2 ≤ b.2 := by
  unfold better
  split_ifs with h
  · exact ⟨hb, le_of_lt h, le_rfl⟩
  · exact ⟨ha, le_rfl, by omega⟩
theorem foldl_better {n ρ : ℕ} {f : ZV → ℤ} : ∀ (l : List Inc) (a : Inc), IncOK n ρ f a →
    (∀ p ∈ l, IncOK n ρ f p) →
    IncOK n ρ f (l.foldl better a) ∧ (l.foldl better a).2 ≤ a.2 ∧
      ∀ p ∈ l, (l.foldl better a).2 ≤ p.2
  | [], a, ha, _ => ⟨ha, le_rfl, by simp⟩
  | p :: l, a, ha, hl => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := better_ok ha (hl p (by simp))
    obtain ⟨k1, k2, k3⟩ := foldl_better l (better a p) h1 (fun q hq => hl q (by simp [hq]))
    refine ⟨k1, le_trans k2 h2, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact le_trans k2 h3
    · exact k3 q hq
theorem mem_zip_map_self {α γ : Type} (f : α → γ) : ∀ (xs : List α) (p : α × γ),
    p ∈ xs.zip (xs.map f) → p.1 ∈ xs ∧ p.2 = f p.1
  | [], p, h => by simp at h
  | x :: xs, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_zip_map_self f xs p h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
theorem dot_trQ_mv {m : ℕ} (B Bi : QM) (hB : IsSqM m B) (hBi : IsSqM m Bi)
    (hinv : toMQ m B * toMQ m Bi = 1) (g w : QV) (hg : g.length = m) (hw : w.length = m) :
    dotQ (mvQ (trQ m B) g) (mvQ Bi w) = dotQ g w := by
  rw [dotQ_eq (m := m) _ _ (by simp) (by simp [hBi.1]), dotQ_eq (m := m) _ _ hg hw]
  have e : ∀ a b : Fin m → ℚ, ∑ i, a i * b i = a ⬝ᵥ b := fun _ _ => rfl
  rw [e, e, vq_mvQ _ _ (isSq_trQ B hB.1) hg, vq_mvQ _ _ hBi hw, toMQ_trQ, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
theorem dotQ_sq_le {m : ℕ} (a b : QV) (ha : a.length = m) (hb : b.length = m) :
    dotQ a b ^ 2 ≤ sqNormQ a * sqNormQ b := by
  rw [dotQ_eq a b ha hb, sqNormQ_eq a ha, sqNormQ_eq b hb]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
theorem sqNormQ_nonneg {m : ℕ} (a : QV) (ha : a.length = m) : 0 ≤ sqNormQ a := by
  rw [sqNormQ_eq a ha]; positivity
theorem dot_castV_sub {m : ℕ} (g y : ZV) (c : QV) (hg : g.length = m) (hy : y.length = m)
    (hc : c.length = m) :
    dotQ (castV g) (vsubQ (castV y) c) = ((dotZ g y : ℤ) : ℚ) - dotQ (castV g) c := by
  rw [dotQ_eq (m := m) _ _ (by simp [hg]) (by simp [hy, hc]), dotQ_eq (m := m) _ _ (by simp [hg]) hc,
    dotZ_eq (m := m) g y hg hy, vq_vsubQ _ _ (by simp [hy]) hc, vq_castV, vq_castV]
  push_cast
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem dot_lt_of_out {n ρ : ℕ} (v z : ZV) (hv : v.length = n) (hz : z.length = n)
    (hzD : inDom ρ z = true) (hvD : inDom ρ v = false) : dotZ v z < sqNormZ v := by
  have hz2 : sqNormZ z ≤ (ρ : ℤ) ^ 2 := by simpa [inDom] using hzD
  have hv2 : (ρ : ℤ) ^ 2 < sqNormZ v := by simpa [inDom] using hvD
  have hcs : dotZ v z ^ 2 ≤ sqNormZ v * sqNormZ z := by
    unfold sqNormZ
    rw [dotZ_eq v z hv hz, dotZ_eq v v hv hv, dotZ_eq z z hz hz]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (vz n v) (vz n z)
    simpa [sq] using this
  have hρ : (0 : ℤ) ≤ (ρ : ℤ) ^ 2 := by positivity
  by_contra hc
  push Not at hc
  nlinarith
theorem dotZ_zero_left : ∀ (g y : ZV), (∀ x ∈ g, x = 0) → dotZ g y = 0
  | [], _, _ => by simp [dotZ]
  | _ :: _, [], _ => by simp [dotZ]
  | a :: g, b :: y, h => by
    have ha := h a (by simp)
    have := dotZ_zero_left g y (fun x hx => h x (by simp [hx]))
    simp only [dotZ, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    rw [ha, this]; simp
theorem toOrig_nil (n : ℕ) (S : Sec) (hX0 : S.X0.length = n) : toOrig n S [] = S.X0 := by
  apply ext_getD0 _ _ (by simp [toOrig, hX0])
  intro i hi
  simp only [toOrig, length_vaddZ, length_combZ, hX0, min_self] at hi
  simp only [toOrig]
  rw [getD_vaddZ _ _ _ (by omega) (by simp; omega), getD_combZ n _ _ i hi]
  simp [dotZ]
theorem cut_cond (m : ℕ) (hm : 0 < m) (a b Nq Nu : ℚ) (hab : a < b) (hb : b ^ 2 ≤ Nq * Nu)
    (hNu : Nu ≤ Rsq m) (hNq : 0 ≤ Nq) : a ≤ 0 ∨ a ^ 2 ≤ Nq / (64 * (m : ℚ)) ^ 2 := by
  by_cases ha : a ≤ 0
  · left; exact ha
  right
  push Not at ha
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have h1 : a ^ 2 ≤ b ^ 2 := by nlinarith
  have h2 : Nq * Nu ≤ Nq * Rsq m := mul_le_mul_of_nonneg_left hNu hNq
  have h3 : Rsq m ≤ 1 / (64 * (m : ℚ)) ^ 2 := by
    unfold Rsq
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h4 : Nq * Rsq m ≤ Nq * (1 / (64 * (m : ℚ)) ^ 2) := mul_le_mul_of_nonneg_left h3 hNq
  calc a ^ 2 ≤ Nq * (1 / (64 * (m : ℚ)) ^ 2) := by linarith
    _ = Nq / (64 * (m : ℚ)) ^ 2 := by ring
theorem mem_zip_map_self' {α γ : Type} (f : α → γ) : ∀ (xs : List α) (a : α), a ∈ xs →
    (a, f a) ∈ xs.zip (xs.map f)
  | [], a, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · left; rfl
    · right; exact mem_zip_map_self' f xs a h
theorem all_dom_of_not_lt (n ρ : ℕ) (S : Sec) (pts : List ZV)
    (hb : ¬ pts.findIdx (fun y => !inDom ρ (toOrig n S y)) < pts.length) :
    ∀ y ∈ pts, inDom ρ (toOrig n S y) = true := by
  have h := List.findIdx_eq_length.1 (le_antisymm List.findIdx_le_length (not_lt.1 hb))
  intro y hy
  have := h y hy
  simpa using this
theorem cmp_inc (n ρ : ℕ) (f : ZV → ℤ) (S : Sec) (pts : List ZV) (inc : Inc)
    (hinc : IncOK n ρ f inc) (hX0 : S.X0.length = n)
    (hall : ∀ y ∈ pts, inDom ρ (toOrig n S y) = true) (he : pts ≠ []) :
    IncOK n ρ f (((pts.map (toOrig n S)).zip ((pts.map (toOrig n S)).map f)).foldl better inc) ∧
    (((pts.map (toOrig n S)).zip ((pts.map (toOrig n S)).map f)).foldl better inc).2 ≤ inc.2 ∧
    pts.getD (argmaxZ ((pts.map (toOrig n S)).map f)) [] ∈ pts ∧
    (((pts.map (toOrig n S)).zip ((pts.map (toOrig n S)).map f)).foldl better inc).2 ≤
      f (toOrig n S (pts.getD (argmaxZ ((pts.map (toOrig n S)).map f)) [])) := by
  have hp : ∀ p ∈ (pts.map (toOrig n S)).zip ((pts.map (toOrig n S)).map f), IncOK n ρ f p := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_zip_map_self f _ p hp
    obtain ⟨y, hy, hyp⟩ := List.mem_map.1 h1
    exact ⟨by rw [← hyp]; exact length_toOrig n S y hX0, by rw [← hyp]; exact hall y hy, h2⟩
  obtain ⟨k1, k2, k3⟩ := foldl_better _ inc hinc hp
  have hlt : argmaxZ ((pts.map (toOrig n S)).map f) < pts.length := by
    have := argmaxZ_lt ((pts.map (toOrig n S)).map f) (by simpa using he)
    simpa using this
  have hmem : pts.getD (argmaxZ ((pts.map (toOrig n S)).map f)) [] ∈ pts := by
    rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  refine ⟨k1, k2, hmem, ?_⟩
  exact k3 _ (mem_zip_map_self' f _ _ (List.mem_map.2 ⟨_, hmem, rfl⟩))
theorem step_nil {β : Type} (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ)
    (J : β × List ℤ → ℤ) (e : β × List Unit) (inc : Inc) :
    step lll detL d ρ J e ([], inc) = ([], inc) := by
  unfold step; simp
theorem inv_mk {n ρ : ℕ} {f : ZV → ℤ} {zs : ZV} (L : List Sec) (a : Inc) (ha : IncOK n ρ f a)
    (hW : ∀ S ∈ L, WF n S)
    (hd : f a.1 ≤ f zs ∨ ∃ S ∈ L, ∃ y : ZV, y.length = S.m ∧ toOrig n S y = zs ∧ InEll S y) :
    Inv n ρ f zs (L, a) := ⟨ha.1, ha.2.1, ha.2.2, hW, hd⟩
theorem inv_step' {β : Type} (lll : ZM → ZM) (detL : ZM → ℤ) (hL : LLLSpec lll)
    (hD : DetSpec detL) (d ρ : β → ℕ) (J : β × List ℤ → ℤ) (e : β × List Unit) (hn : 0 < d e.1)
    (hP : convNeed (d e.1) ≤ e.2.length)
    (hconv : DiscreteConvic (BallLattice (d e.1) (ρ e.1)) (fun w => ((J (e.1, List.ofFn w) : ℤ) : ℝ)))
    (zs : ZV) (hzs : zs.length = d e.1) (hzD : inDom (ρ e.1) zs = true) (st : St)
    (h : Inv (d e.1) (ρ e.1) (fun x => J (e.1, x)) zs st) :
    Inv (d e.1) (ρ e.1) (fun x => J (e.1, x)) zs (clampStep lll detL d ρ J e st) := by
  unfold clampStep
  dsimp only
  split_ifs with hok
  swap
  · exact h
  obtain ⟨_ | ⟨S, rest⟩, inc⟩ := st
  · rw [step_nil]; exact h
  obtain ⟨hl, hdm, hval, hW, hdisj⟩ := h
  have hinc : IncOK (d e.1) (ρ e.1) (fun x => J (e.1, x)) inc := ⟨hl, hdm, hval⟩
  have hWS : WF (d e.1) S := hW S (by simp)
  have hWr : ∀ S' ∈ rest, WF (d e.1) S' := fun S' h => hW S' (by simp [h])
  have hsplit : J (e.1, inc.1) ≤ J (e.1, zs) ∨
      (∃ S' ∈ rest, ∃ y : ZV, y.length = S'.m ∧ toOrig (d e.1) S' y = zs ∧ InEll S' y) ∨
      (∃ y : ZV, y.length = S.m ∧ toOrig (d e.1) S y = zs ∧ InEll S y) := by
    rcases hdisj with h | ⟨S', hS', hy⟩
    · exact Or.inl h
    · rcases List.mem_cons.1 hS' with rfl | h
      · exact Or.inr (Or.inr hy)
      · exact Or.inr (Or.inl ⟨S', h, hy⟩)
  have hc := step_cases lll detL d ρ J e S rest inc
  dsimp only at hc
  obtain ⟨hmn, hX0, hMc, hcol, hB, hBi, hinv⟩ := hWS
  rcases hc with ⟨h0, hr⟩ | ⟨h0, hth, hr⟩ | ⟨h0, hth, hb, hg, hr⟩ | ⟨h0, hth, hb, hg, hr⟩ |
    ⟨h0, hth, hb, he, hr⟩ | ⟨h0, hth, hb, he, hq, hr⟩ | ⟨h0, hth, hb, he, hq, hr⟩
  · 
    rw [hr]
    have hXok : inDom (ρ e.1) S.X0 = true → IncOK (d e.1) (ρ e.1) (fun x => J (e.1, x))
        (S.X0, J (e.1, S.X0)) := fun h => ⟨hX0, h, rfl⟩
    have hnew : IncOK (d e.1) (ρ e.1) (fun x => J (e.1, x))
        (if inDom (ρ e.1) S.X0 = true then better inc (S.X0, J (e.1, S.X0)) else inc) ∧
        (if inDom (ρ e.1) S.X0 = true then better inc (S.X0, J (e.1, S.X0)) else inc).2 ≤ inc.2 := by
      split_ifs with hx
      · obtain ⟨a, b, -⟩ := better_ok hinc (hXok hx); exact ⟨a, b⟩
      · exact ⟨hinc, le_rfl⟩
    refine inv_mk _ _ hnew.1 hWr ?_
    have hv' : J (e.1, (if inDom (ρ e.1) S.X0 = true then better inc (S.X0, J (e.1, S.X0))
        else inc).1) = (if inDom (ρ e.1) S.X0 = true then better inc (S.X0, J (e.1, S.X0))
        else inc).2 := hnew.1.2.2.symm
    show J (e.1, _) ≤ J (e.1, zs) ∨ _
    rw [hv']
    rcases hsplit with h | h | ⟨y, hy, hyz, -⟩
    · left; exact le_trans hnew.2 (hinc.2.2.trans_le h)
    · right; exact h
    · left
      have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by rw [hy, h0])
      subst hy0
      rw [toOrig_nil _ S hX0] at hyz
      subst hyz
      rw [if_pos hzD]
      exact (better_ok hinc (hXok hzD)).2.2
  · 
    rw [hr]
    have hm : 0 < S.m := Nat.pos_of_ne_zero h0
    obtain ⟨hH, hHi, hinvH, -⟩ := lll_unimod lll detL hL hD S (hW S (by simp)) hm
    have hdef := tau_defect lll detL hL hD S (hW S (by simp)) hm
    have hbc := branch_count S _ _ (hW S (by simp)) hm hH hHi hinvH hdef hth
    have hnf := (need_facts hm hmn).2
    have hi0 : argmaxQ (tauSq S (basisH lll S)) < S.m := by
      have := argmaxQ_lt (tauSq S (basisH lll S)) (by
        intro h; have := congrArg List.length h; simp [tauSq] at this; omega)
      simpa [tauSq] using this
    obtain ⟨hcW, hcov⟩ := thin_cover (P := e.2.length) S _ _ _ (hW S (by simp)) hm hH hHi hinvH hi0
      (by omega)
    refine inv_mk _ _ hinc (fun S' hS' => ?_) ?_
    · rcases List.mem_append.1 hS' with h | h
      · exact (hcW S' h).1
      · exact hWr S' h
    rcases hsplit with h | ⟨S', hS', hy⟩ | ⟨y, hy, hyz, hE⟩
    · left; exact h
    · right; exact ⟨S', List.mem_append_right _ hS', hy⟩
    · right
      obtain ⟨S', hS', y', hy', hyo, hE'⟩ := hcov y hy hE
      exact ⟨S', List.mem_append_left _ hS', y', hy', hyo.trans hyz, hE'⟩
  · 
    rw [hr]
    refine inv_mk _ _ hinc hWr ?_
    rcases hsplit with h | h | ⟨y, hy, hyz, hE⟩
    · left; exact h
    · right; exact h
    · exfalso
      have hm : 0 < S.m := Nat.pos_of_ne_zero h0
      set pts := enumPts e.2.length S (basisH lll S) (hiOf detL S.m (basisH lll S)) with hpts
      set iB := pts.findIdx (fun y => !inDom (ρ e.1) (toOrig (d e.1) S y)) with hiB
      have hbad := List.findIdx_getElem (w := hb)
      have hyb : pts.getD iB [] = pts[iB] := List.getD_eq_getElem _ _ hb
      set yb := pts[iB] with hybd
      obtain ⟨hH, hHi, hinvH, -⟩ := lll_unimod lll detL hL hD S (hW S (by simp)) hm
      have hdef := tau_defect lll detL hL hD S (hW S (by simp)) hm
      have hfh := fat_hull S _ _ e.2.length (hW S (by simp)) hm hH hHi hinvH hdef hth
        (le_trans (need_facts hm hmn).1 hP)
      have hybl : yb.length = S.m := (hfh.1 yb (List.getElem_mem hb)).1
      set v := toOrig (d e.1) S yb with hv
      have hvl : v.length = d e.1 := length_toOrig _ S yb hX0
      have hvD : inDom (ρ e.1) v = false := by simpa using hbad
      have hlt := dot_lt_of_out v zs hvl hzs hzD hvD
      have e1 := dot_toOrig (d e.1) S v y hvl hX0 hcol (by rw [hy, hMc])
      have e2 := dot_toOrig (d e.1) S v yb hvl hX0 hcol (by rw [hybl, hMc])
      have hg0 : ∀ x ∈ S.Mc.map (fun col => dotZ col v), x = 0 := by
        have := hg
        simp only [gOf, List.all_eq_true, decide_eq_true_eq] at this
        rw [hyb] at this
        exact this
      have hz : dotZ (S.Mc.map (fun col => dotZ col v)) y = 0 ∧
          dotZ (S.Mc.map (fun col => dotZ col v)) yb = 0 := by
        exact ⟨dotZ_zero_left _ _ hg0, dotZ_zero_left _ _ hg0⟩
      rw [hyz] at e1
      rw [hz.1] at e1
      rw [hz.2] at e2
      have : dotZ v v = sqNormZ v := rfl
      rw [← hv] at e2
      omega
  · 
    rw [hr]
    have hm : 0 < S.m := Nat.pos_of_ne_zero h0
    set pts := enumPts e.2.length S (basisH lll S) (hiOf detL S.m (basisH lll S)) with hpts
    set iB := pts.findIdx (fun y => !inDom (ρ e.1) (toOrig (d e.1) S y)) with hiB
    have hbad := List.findIdx_getElem (w := hb)
    have hyb : pts.getD iB [] = pts[iB] := List.getD_eq_getElem _ _ hb
    set yb := pts[iB] with hybd
    obtain ⟨hH, hHi, hinvH, -⟩ := lll_unimod lll detL hL hD S (hW S (by simp)) hm
    have hdef := tau_defect lll detL hL hD S (hW S (by simp)) hm
    have hfh := fat_hull S _ _ e.2.length (hW S (by simp)) hm hH hHi hinvH hdef hth
      (le_trans (need_facts hm hmn).1 hP)
    have hybl : yb.length = S.m := (hfh.1 yb (List.getElem_mem hb)).1
    have hybR : sqNormQ (ucoord S yb) ≤ Rsq S.m := (hfh.1 yb (List.getElem_mem hb)).2
    set v := toOrig (d e.1) S yb with hv
    have hgdef : gOf (d e.1) (ρ e.1) S pts = S.Mc.map (fun col => dotZ col v) := by
      simp only [gOf]; rw [hyb]
    rw [hgdef] at hg ⊢
    set g := S.Mc.map (fun col => dotZ col v) with hgg
    have hgl : g.length = S.m := by simp [hgg, hMc]
    have hg0 := hg
    simp only [List.all_eq_false, decide_eq_true_eq] at hg0
    obtain ⟨x, hx, hx0⟩ := hg0
    have hq0 := trQ_ne_zero S.B S.Bi hB hBi hinv _ (by rw [length_castV, hgl])
      ⟨(x : ℚ), mem_castV hx, by exact_mod_cast hx0⟩
    have hql : (mvQ (trQ S.m S.B) (castV g)).length = S.m := by simp
    obtain ⟨hWc, -, -, hcont⟩ := cut_contain S _ (hW S (by simp)) hm hql hq0
    refine inv_mk _ _ hinc (fun S' hS' => ?_) ?_
    · rcases List.mem_cons.1 hS' with rfl | h
      · exact hWc
      · exact hWr S' h
    rcases hsplit with h | ⟨S', hS', hy⟩ | ⟨y, hy, hyz, hE⟩
    · left; exact h
    · right; exact ⟨S', List.mem_cons_of_mem _ hS', hy⟩
    · right
      refine ⟨cutUpd S (mvQ (trQ S.m S.B) (castV g)), List.mem_cons_self .., y, ?_, hyz, ?_⟩
      · rw [(cut_contain S _ (hW S (by simp)) hm hql hq0).2.1]; exact hy
      apply hcont y hy hE
      have hvl : v.length = d e.1 := length_toOrig _ S yb hX0
      have hvD : inDom (ρ e.1) v = false := by simpa using hbad
      have hlt := dot_lt_of_out v zs hvl hzs hzD hvD
      have e1 := dot_toOrig (d e.1) S v y hvl hX0 hcol (by rw [hy, hMc])
      have e2 := dot_toOrig (d e.1) S v yb hvl hX0 hcol (by rw [hybl, hMc])
      rw [hyz] at e1
      rw [← hv] at e2
      rw [← hgg] at e1 e2
      have hgy : dotZ g y < dotZ g yb := by
        have : dotZ v v = sqNormZ v := rfl
        omega
      have hcl : S.c.length = S.m := rfl
      have k1 : dotQ (mvQ (trQ S.m S.B) (castV g)) (ucoord S y) =
          ((dotZ g y : ℤ) : ℚ) - dotQ (castV g) S.c := by
        unfold ucoord
        rw [dot_trQ_mv S.B S.Bi hB hBi hinv _ _ (by simp [hgl]) (by simp [hy, hcl]),
          dot_castV_sub g y S.c hgl hy hcl]
      have k2 : dotQ (mvQ (trQ S.m S.B) (castV g)) (ucoord S yb) =
          ((dotZ g yb : ℤ) : ℚ) - dotQ (castV g) S.c := by
        unfold ucoord
        rw [dot_trQ_mv S.B S.Bi hB hBi hinv _ _ (by simp [hgl]) (by simp [hybl, hcl]),
          dot_castV_sub g yb S.c hgl hybl hcl]
      have hul : (ucoord S yb).length = S.m := by rw [length_ucoord, hBi.1]
      apply cut_cond S.m hm _ _ _ _ _ (dotQ_sq_le _ _ hql hul) hybR (sqNormQ_nonneg _ hql)
      rw [k1, k2]
      have : ((dotZ g y : ℤ) : ℚ) < ((dotZ g yb : ℤ) : ℚ) := by exact_mod_cast hgy
      linarith
  · 
    exfalso
    have hm : 0 < S.m := Nat.pos_of_ne_zero h0
    obtain ⟨hH, hHi, hinvH, -⟩ := lll_unimod lll detL hL hD S (hW S (by simp)) hm
    have hdef := tau_defect lll detL hL hD S (hW S (by simp)) hm
    have hfh := (fat_hull S _ _ e.2.length (hW S (by simp)) hm hH hHi hinvH hdef hth
      (le_trans (need_facts hm hmn).1 hP)).2 0 (by simpa using rr_nonneg S.m hm)
    rw [he] at hfh
    simp at hfh
  · 
    rw [hr]
    have hm : 0 < S.m := Nat.pos_of_ne_zero h0
    obtain ⟨hH, hHi, hinvH, -⟩ := lll_unimod lll detL hL hD S (hW S (by simp)) hm
    have hdef := tau_defect lll detL hL hD S (hW S (by simp)) hm
    have hPf := le_trans (need_facts hm hmn).1 hP
    set pts := enumPts e.2.length S (basisH lll S) (hiOf detL S.m (basisH lll S)) with hpts
    have hall := all_dom_of_not_lt (d e.1) (ρ e.1) S pts hb
    have hci := cmp_inc (d e.1) (ρ e.1) (fun x => J (e.1, x)) S pts inc hinc hX0 hall he
    generalize hI : List.foldl better inc ((List.map (toOrig (d e.1) S) pts).zip
      (List.map (fun x => J (e.1, x)) (List.map (toOrig (d e.1) S) pts))) = inc' at hci ⊢
    obtain ⟨hok', hle', hxm, hxle⟩ := hci
    set xstar := pts.getD (argmaxZ ((pts.map (toOrig (d e.1) S)).map (fun x => J (e.1, x)))) []
      with hxstar
    refine inv_mk _ _ hok' hWr ?_
    have hv' : J (e.1, inc'.1) = inc'.2 := hok'.2.2.symm
    show J (e.1, _) ≤ J (e.1, zs) ∨ _
    rw [hv']
    rcases hsplit with h | h | ⟨y, hy, hyz, hE⟩
    · left; exact le_trans hle' (hinc.2.2.trans_le h)
    · right; exact h
    · by_cases hlt : J (e.1, toOrig (d e.1) S y) < J (e.1, toOrig (d e.1) S xstar)
      · exfalso
        obtain ⟨hq0, -⟩ := cmp_keep' (n := d e.1) (ρ := ρ e.1) (fun x => J (e.1, x)) S _ _
          e.2.length (hW S (by simp)) hm hH hHi hinvH hdef hth hPf hconv hall y hy hE
          (by rw [hyz]; exact hzD) hlt
        obtain ⟨x, hx, hx0⟩ := hq0
        simp only [List.all_eq_true, decide_eq_true_eq] at hq
        exact hx0 (hq x hx)
      · left
        push Not at hlt
        rw [hyz] at hlt
        exact le_trans hxle hlt
  · 
    rw [hr]
    have hm : 0 < S.m := Nat.pos_of_ne_zero h0
    obtain ⟨hH, hHi, hinvH, -⟩ := lll_unimod lll detL hL hD S (hW S (by simp)) hm
    have hdef := tau_defect lll detL hL hD S (hW S (by simp)) hm
    have hPf := le_trans (need_facts hm hmn).1 hP
    set pts := enumPts e.2.length S (basisH lll S) (hiOf detL S.m (basisH lll S)) with hpts
    have hall := all_dom_of_not_lt (d e.1) (ρ e.1) S pts hb
    have hci := cmp_inc (d e.1) (ρ e.1) (fun x => J (e.1, x)) S pts inc hinc hX0 hall he
    generalize hI : List.foldl better inc ((List.map (toOrig (d e.1) S) pts).zip
      (List.map (fun x => J (e.1, x)) (List.map (toOrig (d e.1) S) pts))) = inc' at hci ⊢
    obtain ⟨hok', hle', hxm, hxle⟩ := hci
    set xstar := pts.getD (argmaxZ ((pts.map (toOrig (d e.1) S)).map (fun x => J (e.1, x)))) []
      with hxstar
    have hql : (mvQ S.Bi (vsubQ (castV xstar) S.c)).length = S.m := by simp [hBi.1]
    have hq0 := hq
    simp only [List.all_eq_false, decide_eq_true_eq] at hq0
    have hcc := cut_contain S _ (hW S (by simp)) hm hql hq0
    refine inv_mk _ _ hok' (fun S' hS' => ?_) ?_
    · rcases List.mem_cons.1 hS' with rfl | h
      · exact hcc.1
      · exact hWr S' h
    have hv' : J (e.1, inc'.1) = inc'.2 := hok'.2.2.symm
    show J (e.1, _) ≤ J (e.1, zs) ∨ _
    rw [hv']
    rcases hsplit with h | ⟨S', hS', hy⟩ | ⟨y, hy, hyz, hE⟩
    · left; exact le_trans hle' (hinc.2.2.trans_le h)
    · right; exact ⟨S', List.mem_cons_of_mem _ hS', hy⟩
    · by_cases hlt : J (e.1, toOrig (d e.1) S y) < J (e.1, toOrig (d e.1) S xstar)
      · right
        obtain ⟨-, hEc⟩ := cmp_keep' (n := d e.1) (ρ := ρ e.1) (fun x => J (e.1, x)) S _ _
          e.2.length (hW S (by simp)) hm hH hHi hinvH hdef hth hPf hconv hall y hy hE
          (by rw [hyz]; exact hzD) hlt
        refine ⟨cutUpd S (mvQ S.Bi (vsubQ (castV xstar) S.c)), List.mem_cons_self .., y,
          ?_, ?_, hEc⟩
        · rw [hcc.2.1]; exact hy
        · exact hyz
      · left
        push Not at hlt
        rw [hyz] at hlt
        exact le_trans hxle hlt
end FourBlockIP350.CV.C
end
namespace FourBlockIP350.CV
theorem inv_step : type_of% @FourBlockIP350.CV.C.inv_step' := @FourBlockIP350.CV.C.inv_step'
end FourBlockIP350.CV
section
namespace FourBlockIP350.CV.C
open FourBlockIP350.CV FourBlockIP350.Main Matrix
open scoped BigOperators
theorem Steps_succ_gt (k r kc : ℕ) (hk : kc ≤ cmax (k + 1) r + 1) (B : ℕ)
    (hB : B ≤ Kb (k + 1) * Steps k (Rch (k + 1) r)) : B < Steps (k + 1) r - kc := by
  simp only [Steps]; omega
theorem pop_lt {n L : ℕ} (S : Sec) (rest : List Sec) (hG : Good n L S) :
    rankL rest < rankL (S :: rest) := by
  have := rankS_pos S hG
  rw [rankL_cons]; omega
theorem cut_lt {n L : ℕ} (S : Sec) (q : QV) (hG : Good n L S) (hm : 0 < S.m)
    (hq : q.length = S.m) (hq0 : ∃ x ∈ q, x ≠ 0) (hk : S.kc ≤ cmax S.m S.r0) :
    Good n L (cutUpd S q) ∧ rankS (cutUpd S q) < rankS S := by
  refine ⟨good_cut S q hG hm hq hq0 hk, ?_⟩
  have hm' : (cutUpd S q).m = S.m := (cut_contain S q hG.1 hm hq hq0).2.1
  have hr : (cutUpd S q).r0 = S.r0 := rfl
  have hkc : (cutUpd S q).kc = S.kc + 1 := rfl
  unfold rankS
  rw [hm', hr, hkc]
  obtain ⟨k, hk'⟩ : ∃ k, S.m = k + 1 := ⟨S.m - 1, by omega⟩
  rw [hk'] at hk ⊢
  simp only [Steps]; omega
theorem length_children (n P : ℕ) (S : Sec) (H Hi : ZM) (i0 : ℕ) :
    (children n P S H Hi i0).length = min (2 * brW S Hi i0 + 2).toNat P := by
  unfold children; simp
theorem rank_step' {β : Type} (lll : ZM → ZM) (detL : ZM → ℤ) (hL : LLLSpec lll)
    (hD : DetSpec detL) (d ρ : β → ℕ) (J : β × List ℤ → ℤ) (e : β × List Unit) (hn : 0 < d e.1)
    (hP : convNeed (d e.1) ≤ e.2.length) (st : St)
    (hG : ∀ S ∈ st.1, Good (d e.1) (ρ e.1 + 1).size S) (hne : st.1 ≠ []) :
    (∀ S ∈ (step lll detL d ρ J e st).1, Good (d e.1) (ρ e.1 + 1).size S) ∧
    rankL (step lll detL d ρ J e st).1 < rankL st.1 := by
  obtain ⟨_ | ⟨S, rest⟩, inc⟩ := st
  · exact absurd rfl hne
  simp only at hG ⊢
  have hGS := hG S (by simp)
  have hGr : ∀ S' ∈ rest, Good (d e.1) (ρ e.1 + 1).size S' := fun S' h => hG S' (by simp [h])
  have hpop := pop_lt S rest hGS
  have hc := step_cases lll detL d ρ J e S rest inc
  dsimp only at hc
  rcases hc with ⟨h0, hr⟩ | ⟨h0, hth, hr⟩ | ⟨h0, hth, hb, hg, hr⟩ | ⟨h0, hth, hb, hg, hr⟩ |
    ⟨h0, hth, hb, he, hr⟩ | ⟨h0, hth, hb, he, hq, hr⟩ | ⟨h0, hth, hb, he, hq, hr⟩
  · rw [hr]; exact ⟨hGr, hpop⟩
  · 
    rw [hr]
    have hm : 0 < S.m := Nat.pos_of_ne_zero h0
    obtain ⟨hH, hHi, hinv, -⟩ := lll_unimod lll detL hL hD S hGS.1 hm
    have hdef := tau_defect lll detL hL hD S hGS.1 hm
    have hbc := branch_count S _ _ hGS.1 hm hH hHi hinv hdef hth
    have hch := good_children lll detL hL hD e.2.length S hGS hm hth
    have hlen0 := length_children (d e.1) e.2.length S (basisH lll S)
      (hiOf detL S.m (basisH lll S)) (argmaxQ (tauSq S (basisH lll S)))
    generalize children (d e.1) e.2.length S (basisH lll S) (hiOf detL S.m (basisH lll S))
      (argmaxQ (tauSq S (basisH lll S))) = C at hch hlen0 ⊢
    refine ⟨fun S' hS' => ?_, ?_⟩
    · rcases List.mem_append.1 hS' with h | h
      · exact (hch S' h).1
      · exact hGr S' h
    · rw [rankL_append, rankL_cons]
      have hlen : C.length ≤ Kb S.m := by rw [hlen0]; exact le_trans (min_le_left _ _) hbc
      have hkc : S.kc ≤ cmax S.m S.r0 + 1 := hGS.2.2.2.2.1
      have hrS : rankS S = Steps S.m S.r0 - S.kc := rfl
      have hm2 := hm
      generalize S.m = M at hlen hkc hrS hch hm2
      generalize S.r0 = R at hkc hrS hch
      obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
      have hle := rankL_le C (Steps k (Rch (k + 1) R)) (fun S' hS' => by
        obtain ⟨-, hm', hk', hr'⟩ := hch S' hS'
        unfold rankS
        rw [hm', hk', Nat.add_sub_cancel, Nat.sub_zero]
        exact Steps_mono k hr')
      have hlt := Steps_succ_gt k R S.kc hkc _
        (le_trans hle (Nat.mul_le_mul_right _ hlen))
      omega
  · rw [hr]; exact ⟨hGr, hpop⟩
  · 
    rw [hr]
    have hm : 0 < S.m := Nat.pos_of_ne_zero h0
    have hk := fat_k lll detL hL hD S hGS hm hth
    obtain ⟨hWm, -, hMc, -, hB, hBi, hinv⟩ := hGS.1
    have hglen : (gOf (d e.1) (ρ e.1) S (enumPts e.2.length S (basisH lll S)
        (hiOf detL S.m (basisH lll S)))).length = S.m := by
      simp [gOf, hMc]
    have hg0 := hg
    simp only [List.all_eq_false, decide_eq_true_eq] at hg0
    obtain ⟨x, hx, hx0⟩ := hg0
    have hq0 := trQ_ne_zero S.B S.Bi hB hBi hinv _ (by rw [length_castV, hglen])
      ⟨(x : ℚ), mem_castV hx, by exact_mod_cast hx0⟩
    obtain ⟨hGc, hlt⟩ := cut_lt S _ hGS hm (by simp) hq0 hk
    refine ⟨fun S' hS' => ?_, ?_⟩
    · rcases List.mem_cons.1 hS' with rfl | h
      · exact hGc
      · exact hGr S' h
    · rw [rankL_cons, rankL_cons]; omega
  · rw [hr]; exact ⟨hGr, hpop⟩
  · rw [hr]; exact ⟨hGr, hpop⟩
  · 
    rw [hr]
    have hm : 0 < S.m := Nat.pos_of_ne_zero h0
    have hk := fat_k lll detL hL hD S hGS hm hth
    have hq0 := hq
    simp only [List.all_eq_false, decide_eq_true_eq] at hq0
    obtain ⟨hGc, hlt⟩ := cut_lt S _ hGS hm (by simp [hGS.1.2.2.2.2.2.1.1]) hq0 hk
    refine ⟨fun S' hS' => ?_, ?_⟩
    · rcases List.mem_cons.1 hS' with rfl | h
      · exact hGc
      · exact hGr S' h
    · rw [rankL_cons, rankL_cons]; omega
end FourBlockIP350.CV.C
end
namespace FourBlockIP350.CV
theorem rank_step : type_of% @FourBlockIP350.CV.C.rank_step' := @FourBlockIP350.CV.C.rank_step'
end FourBlockIP350.CV
section
namespace FourBlockIP350.CV.C
open FourBlockIP350.CV FourBlockIP350.Main Matrix OAI.MetricKMedian.Binary
open scoped BigOperators
theorem getD_idQ (n : ℕ) (a : ℚ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    ((idQ n a).getD i []).getD j 0 = if i = j then a else 0 := by
  unfold idQ
  rw [getD_range_map n _ [] i hi, getD_range_map n _ 0 j hj]
theorem isSq_idQ (n : ℕ) (a : ℚ) : IsSqM n (idQ n a) := by
  refine ⟨by simp [idQ], fun r hr => ?_⟩
  simp only [idQ, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  simp
theorem isSq_idZ (n : ℕ) : IsSqM n (idZ n) := by
  refine ⟨by simp [idZ], fun r hr => ?_⟩
  simp only [idZ, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  simp
theorem toMQ_idQ (n : ℕ) (a : ℚ) : toMQ n (idQ n a) = a • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i j
  simp only [toMQ, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [getD_idQ n a i j i.2 j.2]
  by_cases h : i = j
  · subst h; simp
  · have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    simp [h, this]
theorem mem_idQ {n : ℕ} {a x : ℚ} {r : QV} (hr : r ∈ idQ n a) (hx : x ∈ r) : x = a ∨ x = 0 := by
  simp only [idQ, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨j, -, rfl⟩ := hx
  split_ifs <;> simp
theorem mem_idZ {n : ℕ} {x : ℤ} {r : ZV} (hr : r ∈ idZ n) (hx : x ∈ r) : x = 1 ∨ x = 0 := by
  simp only [idZ, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨j, -, rfl⟩ := hx
  split_ifs <;> simp
theorem combZ_idZ (n : ℕ) (y : ZV) (hy : y.length = n) : combZ n (idZ n) y = y := by
  apply ext_getD0 _ _ (by simp [hy])
  intro i hi
  simp only [length_combZ] at hi
  rw [getD_combZ n _ y i hi]
  have hrow : (idZ n).map (fun col => col.getD i 0) =
      (List.range n).map (fun r => if r = i then (1 : ℤ) else 0) := by
    unfold idZ
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [List.mem_range] at hr
    simp only [Function.comp_apply]
    rw [getD_range_map n _ 0 i hi]
  rw [hrow, dotZ_eq (m := n) _ _ (by simp) hy]
  simp only [vz]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · rw [getD_range_map n _ 0 i hi]; simp
  · intro b _ hb
    rw [getD_range_map n _ 0 b b.2]
    have : (b : ℕ) ≠ i := fun h => hb (Fin.ext h)
    simp [this]
  · simp
theorem vaddZ_zeros (n : ℕ) (v : ZV) (hv : v.length = n) : vaddZ (zerosZ n) v = v := by
  unfold vaddZ zerosZ
  apply ext_getD0 _ _ (by simp [hv])
  intro i hi
  simp only [List.length_zipWith, List.length_replicate] at hi
  rw [getD_zipWith_of_lt _ _ _ 0 i (by simp; omega) (by omega)]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
theorem root_m (n ρ : ℕ) : (root n ρ).m = n := by simp [root, Sec.m, Sec.c, zerosQ]
theorem root_good (n ρ : ℕ) : Good n (ρ + 1).size (root n ρ) := by
  have hL : ρ + 1 < 2 ^ (ρ + 1).size := Nat.lt_size_self _
  have hm : (root n ρ).m = n := root_m n ρ
  have hlev : levA n (ρ + 1).size n = (ρ + 1).size + 1 := by simp [levA]
  have h2 : (2 : ℕ) ^ (ρ + 1).size ≤ 2 ^ ((ρ + 1).size + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hρq : ((ρ : ℚ) + 1) ≤ 2 ^ ((ρ + 1).size + 1) := by
    have : ((ρ + 1 : ℕ) : ℚ) ≤ ((2 ^ ((ρ + 1).size + 1) : ℕ) : ℚ) := by exact_mod_cast (by omega)
    push_cast at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    refine ⟨by rw [hm], by simp [root, Sec.X0, zerosZ], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm]; simp [root, Sec.Mc, idZ]
    · intro col hcol
      exact (isSq_idZ n).2 col hcol
    · rw [hm]; exact isSq_idQ n _
    · rw [hm]; exact isSq_idQ n _
    · rw [hm]
      show toMQ n (idQ n ((ρ : ℚ) + 1)) * toMQ n (idQ n (1 / ((ρ : ℚ) + 1))) = 1
      rw [toMQ_idQ, toMQ_idQ, smul_mul_smul_comm, one_mul]
      have : ((ρ : ℚ) + 1) * (1 / ((ρ : ℚ) + 1)) = 1 := by
        field_simp
      rw [this, one_smul]
  · show 1 ≤ ρ + 1; omega
  · rw [hm, hlev]; show ρ + 1 ≤ 2 ^ ((ρ + 1).size + 1); omega
  · intro _; rfl
  · show 0 ≤ cmax _ _ + 1; omega
  · rw [hm]
    show (toMQ n (idQ n ((ρ : ℚ) + 1))).det = (((ρ + 1 : ℕ) : ℚ)) ^ n * gam n ^ 0
    rw [toMQ_idQ, Matrix.det_smul, Matrix.det_one]; push_cast; simp
  · intro x hx
    simp only [root, Sec.X0, zerosZ, List.mem_replicate] at hx
    rw [hx.2]; simp
  · intro col hcol x hx
    rcases mem_idZ hcol hx with h | h <;> subst h
    · rw [abs_one]; exact one_le_pow₀ (by norm_num)
    · rw [abs_zero]; positivity
  · refine ⟨1, by norm_num, by simp [denB, root, Sec.kc], ?_, ?_⟩
    · intro r hr x hx
      rcases mem_idQ hr hx with h | h
      · subst h
        refine ⟨by norm_cast, ?_⟩
        rw [hm, hlev, abs_of_nonneg (by positivity)]
        show ((ρ : ℚ) + 1) ≤ 2 ^ ((ρ + 1).size + 1 + 0)
        simpa using hρq
      · subst h; refine ⟨by simp, by simp⟩
    · intro x hx
      simp only [root, Sec.c, zerosQ, List.mem_replicate] at hx
      rw [hx.2]; refine ⟨by simp, by simp⟩
  · refine ⟨ρ + 1, by omega, by simp [denB, root, Sec.r0, Sec.kc], ?_⟩
    intro r hr x hx
    rcases mem_idQ hr hx with h | h
    · subst h
      refine ⟨?_, ?_⟩
      · have : (1 / ((ρ : ℚ) + 1)) = (((ρ + 1 : ℕ) : ℚ))⁻¹ := by push_cast; ring
        rw [this, Rat.inv_natCast_den_of_pos (by omega)]
      · show |1 / ((ρ : ℚ) + 1)| ≤ 2 ^ 0
        rw [abs_of_nonneg (by positivity)]
        rw [div_le_iff₀ (by positivity)]; simp
    · subst h; refine ⟨by simp, by simp⟩
  · 
    intro r hr x hx
    show |x| ≤ (((ρ + 1 : ℕ) : ℚ)) * 2 ^ 0
    rcases mem_idQ hr hx with h | h
    · subst h; push_cast; rw [abs_of_nonneg (by positivity)]; simp
    · subst h; simp; positivity
theorem toOrig_root (n ρ : ℕ) (y : ZV) (hy : y.length = n) : toOrig n (root n ρ) y = y := by
  unfold toOrig
  show vaddZ (zerosZ n) (combZ n (idZ n) y) = y
  rw [combZ_idZ n y hy, vaddZ_zeros n y hy]
theorem inEll_root (n ρ : ℕ) (y : ZV) (hy : y.length = n) (hD : inDom ρ y = true) :
    InEll (root n ρ) y := by
  unfold InEll ucoord
  have hBi : (root n ρ).Bi = idQ n (1 / ((ρ : ℚ) + 1)) := rfl
  have hc : (root n ρ).c = zerosQ n := rfl
  rw [hBi, hc]
  have hlen1 : (vsubQ (castV y) (zerosQ n)).length = n := by simp [hy, zerosQ]
  rw [sqNormQ_eq (m := n) _ (by simp [isSq_idQ n _ |>.1]), vq_mvQ _ _ (isSq_idQ n _) hlen1,
    toMQ_idQ, vq_vsubQ _ _ (by simp [hy]) (by simp [zerosQ]), vq_castV]
  have hz : vq n (zerosQ n) = 0 := by
    funext i; simp only [vq, zerosQ, Pi.zero_apply]
    rw [List.getD_eq_getElem _ _ (by simp)]; simp
  rw [hz, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum]
  have hsum : ∑ i : Fin n, (((vz n y i : ℤ) : ℚ)) ^ 2 ≤ (ρ : ℚ) ^ 2 := by
    have h1 : sqNormZ y ≤ (ρ : ℤ) ^ 2 := by simpa [inDom] using hD
    have h2 : sqNormZ y = ∑ i : Fin n, vz n y i ^ 2 := by
      unfold sqNormZ; rw [dotZ_eq y y hy hy]; simp [sq]
    rw [h2] at h1
    exact_mod_cast h1
  have hρ : (0 : ℚ) < (ρ : ℚ) + 1 := by positivity
  calc (1 / ((ρ : ℚ) + 1)) ^ 2 * ∑ i : Fin n, (((vz n y i : ℤ) : ℚ)) ^ 2
      ≤ (1 / ((ρ : ℚ) + 1)) ^ 2 * (ρ : ℚ) ^ 2 := by gcongr
    _ ≤ 1 := by
      rw [← mul_pow, one_div_mul_eq_div]
      apply pow_le_one₀ (by positivity)
      rw [div_le_one hρ]; linarith
section run
variable {β : Type} (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ) (J : β × List ℤ → ℤ)
  (e : β × List Unit)
theorem clampStep_nil (st : St) (h : st.1 = []) : clampStep lll detL d ρ J e st = st := by
  have hs : step lll detL d ρ J e st = st := by
    unfold step; simp [h]
  unfold clampStep; simp only [hs]; split_ifs <;> rfl
theorem iter (hL : LLLSpec lll) (hD : DetSpec detL) (hn : 0 < d e.1)
    (hP : convNeed (d e.1) ≤ e.2.length)
    (hconv : DiscreteConvic (BallLattice (d e.1) (ρ e.1))
      (fun w => ((J (e.1, List.ofFn w) : ℤ) : ℝ)))
    (zs : ZV) (hzs : zs.length = d e.1) (hzD : inDom (ρ e.1) zs = true) :
    ∀ (l : List Unit) (st : St), Inv (d e.1) (ρ e.1) (fun x => J (e.1, x)) zs st →
      (∀ S ∈ st.1, Good (d e.1) (ρ e.1 + 1).size S) → rankL st.1 ≤ l.length →
      rankL st.1 ≤ bud d ρ e →
      (l.foldl (fun st _ => clampStep lll detL d ρ J e st) st).1 = [] ∧
      Inv (d e.1) (ρ e.1) (fun x => J (e.1, x)) zs
        (l.foldl (fun st _ => clampStep lll detL d ρ J e st) st) := by
  intro l
  induction l with
  | nil =>
    intro st hI hG hr _
    simp only [List.length_nil, nonpos_iff_eq_zero] at hr
    refine ⟨?_, hI⟩
    by_contra hne
    have := rankL_pos st.1 hG hne
    omega
  | cons u l ih =>
    intro st hI hG hr hb
    simp only [List.foldl_cons]
    by_cases he : st.1 = []
    · rw [clampStep_nil lll detL d ρ J e st he]
      exact ih st hI hG (by rw [he]; simp [rankL]) hb
    · obtain ⟨hG', hlt⟩ := rank_step' lll detL hL hD d ρ J e hn hP st hG he
      have hok : okSt (bud d ρ e) (step lll detL d ρ J e st).1 = true :=
        (budget_ok d ρ e hn hP).2 _ hG' (by omega)
      have hcs : clampStep lll detL d ρ J e st = step lll detL d ρ J e st := by
        unfold clampStep; simp only [hok, if_true]
      have hI' := inv_step' lll detL hL hD d ρ J e hn hP hconv zs hzs hzD st hI
      rw [hcs] at hI' ⊢
      exact ih _ hI' hG' (by simp at hr; omega) (by omega)
end run
theorem fuel_length {β : Type} (d ρ : β → ℕ) (e : β × List Unit) :
    (fuel d ρ e).length = bud d ρ e := by
  simp [fuel, bud, List.length_flatMap, List.sum_replicate, List.map_const', sq]
  ring
theorem exists_min_ball (n ρ : ℕ) (f : ZVec n → ℤ) :
    ∃ z ∈ BallLattice n (ρ : ℝ), ∀ w ∈ BallLattice n (ρ : ℝ), f z ≤ f w := by
  have hsub : BallLattice n (ρ : ℝ) ⊆ Set.Icc (fun _ => -(ρ : ℤ)) (fun _ => (ρ : ℤ)) := by
    intro z hz
    simp only [BallLattice, Set.mem_setOf_eq] at hz
    have hi : ∀ i, (z i : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := fun i =>
      le_trans (Finset.single_le_sum (f := fun j => (z j : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hz
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := abs_le_of_sq_le_sq' (hi i) (by positivity)
      have h2 : -(ρ : ℝ) ≤ (z i : ℝ) := this.1
      exact_mod_cast h2
    · have := abs_le_of_sq_le_sq' (hi i) (by positivity)
      have h2 : (z i : ℝ) ≤ (ρ : ℝ) := this.2
      exact_mod_cast h2
  have hfin : (BallLattice n (ρ : ℝ)).Finite := (Set.finite_Icc _ _).subset hsub
  have hne : (BallLattice n (ρ : ℝ)).Nonempty := ⟨0, by simp [BallLattice]⟩
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image _ f hfin hne
  exact ⟨z, hz, hmin⟩
theorem run_correct' {β : Type} (lll : ZM → ZM) (detL : ZM → ℤ) (hL : LLLSpec lll)
    (hD : DetSpec detL) (d ρ : β → ℕ) (J : β × List ℤ → ℤ) (e : β × List Unit) (hn : 0 < d e.1)
    (hP : convNeed (d e.1) ≤ e.2.length)
    (hconv : DiscreteConvic (BallLattice (d e.1) (ρ e.1)) (fun w => ((J (e.1, List.ofFn w) : ℤ) : ℝ))) :
    ∃ z : ZVec (d e.1), cvMin lll detL d ρ J e = List.ofFn z ∧ z ∈ BallLattice (d e.1) (ρ e.1) ∧
      ∀ w ∈ BallLattice (d e.1) (ρ e.1), J (e.1, List.ofFn z) ≤ J (e.1, List.ofFn w) := by
  obtain ⟨zs, hzsB, hzsmin⟩ := exists_min_ball (d e.1) (ρ e.1) (fun z => J (e.1, List.ofFn z))
  set zsL := List.ofFn zs with hzsL
  have hzsl : zsL.length = (d e.1) := by simp [zsL]
  have hzD : inDom (ρ e.1) zsL = true := (inDom_ofFn zs).2 hzsB
  have hroot := root_good (d e.1) (ρ e.1)
  have hI0 : Inv (d e.1) (ρ e.1) (fun x => J (e.1, x)) zsL (init d ρ J e.1) := by
    refine ⟨by simp [init, zerosZ], ?_, rfl, ?_, ?_⟩
    · show inDom (ρ e.1) (zerosZ (d e.1)) = true
      simp [inDom, zerosZ, sqNormZ, dotZ]
    · intro S hS; simp only [init, List.mem_singleton] at hS; subst hS; exact hroot.1
    · right
      refine ⟨root (d e.1) (ρ e.1), by simp [init], zsL, by rw [root_m]; exact hzsl,
        toOrig_root (d e.1) _ zsL hzsl, inEll_root (d e.1) _ zsL hzsl hzD⟩
  have hG0 : ∀ S ∈ (init d ρ J e.1).1, Good (d e.1) (ρ e.1 + 1).size S := by
    intro S hS; simp only [init, List.mem_singleton] at hS; subst hS; exact hroot
  have hr0 : rankL (init d ρ J e.1).1 = Steps (d e.1) (ρ e.1 + 1) := by
    have h1 := root_m (d e.1) (ρ e.1)
    simp only [init, rankL, rankS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, h1]
    simp [root, Sec.r0, Sec.kc]
  have hbud := (budget_ok d ρ e hn hP).1
  obtain ⟨hemp, hI⟩ := iter lll detL d ρ J e hL hD hn hP hconv zsL hzsl hzD (fuel d ρ e)
    (init d ρ J e.1) hI0 hG0 (by rw [hr0, fuel_length]; exact hbud) (by rw [hr0]; exact hbud)
  set fin := (fuel d ρ e).foldl (fun st _ => clampStep lll detL d ρ J e st) (init d ρ J e.1)
    with hfin
  have hcv : cvMin lll detL d ρ J e = fin.2.1 := rfl
  obtain ⟨hlen, hdom, -, -, hbest⟩ := hI
  have hle : J (e.1, fin.2.1) ≤ J (e.1, zsL) := by
    rcases hbest with h | ⟨S, hS, -⟩
    · exact h
    · rw [hemp] at hS; simp at hS
  refine ⟨fun i => fin.2.1.getD i 0, ?_, ?_, ?_⟩
  · rw [hcv, ofFn_getD _ hlen]
  · rw [← inDom_ofFn, ofFn_getD _ hlen]; exact hdom
  · intro w hw
    rw [ofFn_getD _ hlen]
    exact le_trans hle (hzsmin w hw)
end FourBlockIP350.CV.C
end
namespace FourBlockIP350.CV
theorem run_correct : type_of% @FourBlockIP350.CV.C.run_correct' := @FourBlockIP350.CV.C.run_correct'
end FourBlockIP350.CV
section
namespace FourBlockIP350.CV.P
set_option linter.unusedSectionVars false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.NF.POLY FourBlockIP350.CV FourBlockIP350.Main
def cvMinC {β : Type} (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ) (J : β × List ℤ → ℤ)
    (e : β × List Unit) : List ℤ :=
  cvMin lll detL (fun c => min (d c) e.2.length) ρ J e
theorem run_congr {β : Type} (lll : ZM → ZM) (detL : ZM → ℤ) (d1 d2 ρ : β → ℕ)
    (J : β × List ℤ → ℤ) (e : β × List Unit) (h : d1 e.1 = d2 e.1) :
    run lll detL d1 ρ J e = run lll detL d2 ρ J e := by
  unfold run fuel clampStep init
  unfold bud uL step
  rw [h]
theorem cvMinC_eq {β : Type} (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ) (J : β × List ℤ → ℤ)
    (e : β × List Unit) (h : d e.1 ≤ e.2.length) :
    cvMinC lll detL d ρ J e = cvMin lll detL d ρ J e := by
  unfold cvMinC cvMin
  rw [run_congr lll detL _ d ρ J e (by simp [h])]
section ok
variable {α : Type} [Coding α]
@[fun_prop] theorem okZ_c {b : α → ℕ} {f : α → ℤ} (hb : Poly b) (hf : Poly f) :
    Poly (fun x => okZ (b x) (f x)) := by unfold okZ; fun_prop
@[fun_prop] theorem okQ_c {b : α → ℕ} {f : α → ℚ} (hb : Poly b) (hf : Poly f) :
    Poly (fun x => okQ (b x) (f x)) := by unfold okQ; fun_prop
@[fun_prop] theorem okZV_c {b : α → ℕ} {f : α → ZV} (hb : Poly b) (hf : Poly f) :
    Poly (fun x => okZV (b x) (f x)) := by
  unfold okZV
  have : Poly (fun y : α × ℤ => okZ (b y.1) y.2) := by fun_prop
  have := list_all_c (p := fun x z => okZ (b x) z) this hf
  fun_prop
@[fun_prop] theorem okQV_c {b : α → ℕ} {f : α → QV} (hb : Poly b) (hf : Poly f) :
    Poly (fun x => okQV (b x) (f x)) := by
  unfold okQV
  have : Poly (fun y : α × ℚ => okQ (b y.1) y.2) := by fun_prop
  have := list_all_c (p := fun x z => okQ (b x) z) this hf
  fun_prop
@[fun_prop] theorem okZM_c {b : α → ℕ} {f : α → ZM} (hb : Poly b) (hf : Poly f) :
    Poly (fun x => okZM (b x) (f x)) := by
  unfold okZM
  have : Poly (fun y : α × ZV => okZV (b y.1) y.2) := by fun_prop
  have := list_all_c (p := fun x z => okZV (b x) z) this hf
  fun_prop
@[fun_prop] theorem okQM_c {b : α → ℕ} {f : α → QM} (hb : Poly b) (hf : Poly f) :
    Poly (fun x => okQM (b x) (f x)) := by
  unfold okQM
  have : Poly (fun y : α × QV => okQV (b y.1) y.2) := by fun_prop
  have := list_all_c (p := fun x z => okQV (b x) z) this hf
  fun_prop
@[fun_prop] theorem okSec_c {b : α → ℕ} {f : α → Sec} (hb : Poly b) (hf : Poly f) :
    Poly (fun x => okSec (b x) (f x)) := by
  unfold okSec; fun_prop
@[fun_prop] theorem okSt_c {b : α → ℕ} {f : α → List Sec} (hb : Poly b) (hf : Poly f) :
    Poly (fun x => okSt (b x) (f x)) := by
  unfold okSt
  have : Poly (fun y : α × Sec => okSec (b y.1) y.2) := by fun_prop
  have := list_all_c (p := fun x z => okSec (b x) z) this hf
  fun_prop
def s0 (b : ℕ) : ℕ := 7 + 3 * b
def s1 (b : ℕ) : ℕ := b * (2 * s0 b + 1)
def s2 (b : ℕ) : ℕ := b * (2 * s1 b + 1)
def sSec (b : ℕ) : ℕ := 2 * (2 * s2 b + 2 * s1 b + 2 * s0 b) + 20 + 4 * (s2 b + s1 b + s0 b) * 3
def sSt (b : ℕ) : ℕ := b * (2 * sSec b + 1)
theorem okZ_enc (b : ℕ) (x : ℤ) (h : okZ b x = true) : (enc x).length ≤ s0 b := by
  unfold okZ at h; rw [decide_eq_true_eq] at h
  rw [enc_int_len]; unfold s0; omega
theorem okN_enc (b : ℕ) (x : ℕ) (h : okZ b (x : ℤ) = true) : (enc x).length ≤ s0 b := by
  unfold okZ at h; rw [decide_eq_true_eq, Int.natAbs_natCast] at h
  rw [enc_nat_len]; unfold s0; omega
theorem okQ_enc (b : ℕ) (x : ℚ) (h : okQ b x = true) : (enc x).length ≤ s0 b := by
  unfold okQ okZ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have e : (enc x).length = 7 + 2 * x.num.natAbs.bits.length + x.den.bits.length :=
    Ratio.encode_length x
  rw [e]; simp only [Nat.size_eq_bits_len]; unfold s0; omega
theorem okZV_enc (b : ℕ) (v : ZV) (h : okZV b v = true) : (enc v).length ≤ s1 b := by
  unfold okZV at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (enc_list_le v _ (fun y hy => okZ_enc b y (h.2 y hy))).trans
    (Nat.mul_le_mul_right _ h.1)
theorem okQV_enc (b : ℕ) (v : QV) (h : okQV b v = true) : (enc v).length ≤ s1 b := by
  unfold okQV at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (enc_list_le v _ (fun y hy => okQ_enc b y (h.2 y hy))).trans
    (Nat.mul_le_mul_right _ h.1)
theorem okZM_enc (b : ℕ) (v : ZM) (h : okZM b v = true) : (enc v).length ≤ s2 b := by
  unfold okZM at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (enc_list_le v _ (fun y hy => okZV_enc b y (h.2 y hy))).trans
    (Nat.mul_le_mul_right _ h.1)
theorem okQM_enc (b : ℕ) (v : QM) (h : okQM b v = true) : (enc v).length ≤ s2 b := by
  unfold okQM at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (enc_list_le v _ (fun y hy => okQV_enc b y (h.2 y hy))).trans
    (Nat.mul_le_mul_right _ h.1)
theorem okSec_enc (b : ℕ) (S : Sec) (h : okSec b S = true) : (enc S).length ≤ sSec b := by
  unfold okSec at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have e1 := okZV_enc b _ h1
  have e2 := okZM_enc b _ h2
  have e3 := okQV_enc b _ h3
  have e4 := okQM_enc b _ h4
  have e5 := okQM_enc b _ h5
  have e6 := okN_enc b _ h6
  have e7 := okN_enc b _ h7
  obtain ⟨X0, Mc, c, B, Bi, r0, kc⟩ := S
  simp only [Sec.X0, Sec.Mc, Sec.c, Sec.B, Sec.Bi, Sec.r0, Sec.kc] at e1 e2 e3 e4 e5 e6 e7
  simp only [enc_pair_len]
  unfold sSec
  omega
theorem okSt_enc (b : ℕ) (L : List Sec) (h : okSt b L = true) : (enc L).length ≤ sSt b := by
  unfold okSt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (enc_list_le L _ (fun y hy => okSec_enc b y (h.2 y hy))).trans
    (Nat.mul_le_mul_right _ h.1)
noncomputable def PsSt : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  let p0 := 7 + 3 * X
  let p1 := X * (2 * p0 + 1)
  let p2 := X * (2 * p1 + 1)
  X * (2 * (2 * (2 * p2 + 2 * p1 + 2 * p0) + 20 + 4 * (p2 + p1 + p0) * 3) + 1)
theorem PsSt_eval (b : ℕ) : PsSt.eval b = sSt b := by
  simp [PsSt, sSt, sSec, s2, s1, s0]
end ok
section run
variable {β : Type} [Coding β]
theorem uLC_c {d ρ : β → ℕ} (hd : Poly d) (hρ : Poly ρ) :
    Poly (fun e : β × List Unit => uL (fun c => min (d c) e.2.length) ρ e.1) := by
  have hr : Poly (fun e : β × List Unit => List.range (min (d e.1) e.2.length)) :=
    range_cap_c (by fun_prop) (by fun_prop)
  have h : Poly (fun e : β × List Unit => () :: ((ρ e.1).bits.map (fun _ => ()) ++
      (List.range (min (d e.1) e.2.length)).map (fun _ => ()))) := by fun_prop
  exact pcongr h (fun e => rfl)
theorem budC_c {d ρ : β → ℕ} (hd : Poly d) (hρ : Poly ρ) :
    Poly (fun e : β × List Unit => bud (fun c => min (d c) e.2.length) ρ e) := by
  have h1 := uLC_c hd hρ
  have h : Poly (fun e : β × List Unit => e.2.length ^ 2 *
      (uL (fun c => min (d c) e.2.length) ρ e.1).length ^ 2) :=
    nat_mul_c (nat_pow_c 2 (by fun_prop)) (nat_pow_c 2 (list_length_c h1))
  exact pcongr h (fun e => rfl)
theorem flatMapK_c {α γ δ : Type} [Coding α] [Coding γ] [Coding δ] [Inhabited γ] [Inhabited δ]
    {w : α → List γ} {u : α → List δ} (hw : Poly w) (hu : Poly u) :
    Poly (fun x => (w x).flatMap (fun _ => u x)) :=
  Automatic.Poly.list_flatMap (f := fun x (_ : γ) => u x) (lift1 hu) hw
theorem fuelC_c {d ρ : β → ℕ} (hd : Poly d) (hρ : Poly ρ) :
    Poly (fun e : β × List Unit => fuel (fun c => min (d c) e.2.length) ρ e) := by
  have h1 := uLC_c hd hρ
  have hU := flatMapK_c h1 h1
  have hp : Poly (fun e : β × List Unit => e.2) := Automatic.Poly.snd
  have hU2 := flatMapK_c hp hU
  have hU3 := flatMapK_c hp hU2
  exact pcongr hU3 (fun e => rfl)
theorem initC_c {d ρ : β → ℕ} (hd : Poly d) (hρ : Poly ρ) {J : β × List ℤ → ℤ} (hJ : Poly J) :
    Poly (fun e : β × List Unit => init (fun c => min (d c) e.2.length) ρ J e.1) := by
  have hr : Poly (fun e : β × List Unit => List.range (min (d e.1) e.2.length)) :=
    range_cap_c (by fun_prop) (by fun_prop)
  have hrho : Poly (fun e : β × List Unit => ρ e.1) := Automatic.Poly.comp hρ (by fun_prop)
  have hz := zerosZ_c hr
  have hroot : Poly (fun e : β × List Unit => root (min (d e.1) e.2.length) (ρ e.1)) := by
    unfold root
    exact Automatic.Poly.pair hz (Automatic.Poly.pair (idZ_c hr) (Automatic.Poly.pair (zerosQ_c hr)
      (Automatic.Poly.pair (idQ_c hr (by fun_prop)) (Automatic.Poly.pair (idQ_c hr (by fun_prop))
      (Automatic.Poly.pair (by fun_prop) (Automatic.Poly.const 0))))))
  have hJ0 : Poly (fun e : β × List Unit => J (e.1, zerosZ (min (d e.1) e.2.length))) :=
    Automatic.Poly.comp hJ (by fun_prop)
  have h : Poly (fun e : β × List Unit => ([root (min (d e.1) e.2.length) (ρ e.1)],
      (zerosZ (min (d e.1) e.2.length), J (e.1, zerosZ (min (d e.1) e.2.length))))) := by
    fun_prop
  exact pcongr h (fun e => rfl)
def cand (lll : ZM → ZM) (detL : ZM → ℤ) (d : β → ℕ) (J : β × List ℤ → ℤ)
    (p : (β × List Unit) × List Sec) : List Inc :=
  let S := p.2.headD default
  let xs := (enumPts p.1.2.length S (basisH lll S) (hiOf detL S.m (basisH lll S))).map
    (toOrig (min (d p.1.1) p.1.2.length) S)
  (S.X0, J (p.1.1, S.X0)) :: xs.zip (xs.map (fun x => J (p.1.1, x)))
theorem cand_c (lll : ZM → ZM) (detL : ZM → ℤ) (hl : Poly lll) (hdt : Poly detL) {d : β → ℕ}
    (hd : Poly d) {J : β × List ℤ → ℤ} (hJ : Poly J) : Poly (cand lll detL d J) := by
  have hr : Poly (fun p : (β × List Unit) × List Sec => List.range (min (d p.1.1) p.1.2.length)) :=
    range_cap_c (by fun_prop) (by fun_prop)
  have hS : Poly (fun p : (β × List Unit) × List Sec => p.2.headD default) := by fun_prop
  have hH := basisH_c hl hS
  have hHi := hiOf_c hdt (srange_m_c hS) hH
  have hpts := enumPts_c (pad := fun p : (β × List Unit) × List Sec => p.1.2) (by fun_prop) hS hH hHi
  have hxs : Poly (fun p : (β × List Unit) × List Sec =>
      (enumPts p.1.2.length (p.2.headD default) (basisH lll (p.2.headD default))
        (hiOf detL (p.2.headD default).m (basisH lll (p.2.headD default)))).map
        (toOrig (min (d p.1.1) p.1.2.length) (p.2.headD default))) := by
    have : Poly (fun q : ((β × List Unit) × List Sec) × ZV =>
        toOrig (min (d q.1.1.1) q.1.1.2.length) (q.1.2.headD default) q.2) :=
      toOrig_c (range_fst hr) (lift1 hS) Automatic.Poly.snd
    exact Automatic.Poly.list_map
      (f := fun p (y : ZV) => toOrig (min (d p.1.1) p.1.2.length) (p.2.headD default) y) this hpts
  have hvals : Poly (fun p : (β × List Unit) × List Sec =>
      ((enumPts p.1.2.length (p.2.headD default) (basisH lll (p.2.headD default))
        (hiOf detL (p.2.headD default).m (basisH lll (p.2.headD default)))).map
        (toOrig (min (d p.1.1) p.1.2.length) (p.2.headD default))).map (fun x => J (p.1.1, x))) := by
    have : Poly (fun q : ((β × List Unit) × List Sec) × ZV => J (q.1.1.1, q.2)) :=
      Automatic.Poly.comp hJ (by fun_prop)
    exact Automatic.Poly.list_map (f := fun p (x : ZV) => J (p.1.1, x)) this hxs
  have hJ0 : Poly (fun p : (β × List Unit) × List Sec => J (p.1.1, (p.2.headD default).X0)) :=
    Automatic.Poly.comp hJ (by fun_prop)
  have h := list_cons_c (Automatic.Poly.pair (sX0_c hS) hJ0) (list_zip_c hxs hvals)
  exact pcongr h (fun p => rfl)
theorem foldl_better_mem (l : List Inc) (a : Inc) : l.foldl better a = a ∨ l.foldl better a ∈ l := by
  induction l generalizing a with
  | nil => left; rfl
  | cons b l ih =>
    rw [List.foldl_cons]
    rcases ih (better a b) with h | h
    · rw [h]; unfold better; split_ifs
      · right; exact List.mem_cons_self
      · left; rfl
    · right; exact List.mem_cons_of_mem _ h
theorem step_inc (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ) (J : β × List ℤ → ℤ)
    (e : β × List Unit) (st : St) :
    (step lll detL (fun c => min (d c) e.2.length) ρ J e st).2 = st.2 ∨
      (step lll detL (fun c => min (d c) e.2.length) ρ J e st).2 ∈ cand lll detL d J (e, st.1) := by
  unfold step cand
  simp only []
  split_ifs
  all_goals first
    | exact Or.inl (by with_reducible rfl)
    | (rcases foldl_better_mem _ st.2 with h | h
       · exact Or.inl h
       · exact Or.inr (List.mem_cons_of_mem _ h))
    | (unfold better; split_ifs
       · exact Or.inr List.mem_cons_self
       · exact Or.inl (by with_reducible rfl))
end run
theorem run_polyC {β : Type} [Coding β] (lll : ZM → ZM) (detL : ZM → ℤ) (hl : Poly lll)
    (hdt : Poly detL) (d ρ : β → ℕ) (hd : Poly d) (hρ : Poly ρ) (J : β × List ℤ → ℤ)
    (hJ : Poly J) :
    Poly (cvMinC lll detL d ρ J) := by
  have hstep := stepC_poly lll detL hl hdt d ρ hd hρ J hJ
  have hbud := budC_c hd hρ
  have hinit := initC_c hd hρ hJ
  have hcand := cand_c lll detL hl hdt hd hJ
  have hop : Poly (fun p : (β × List Unit) × (St × Unit) =>
      clampStep lll detL (fun c => min (d c) p.1.2.length) ρ J p.1 p.2.1) := by
    have h1 : Poly (fun p : (β × List Unit) × (St × Unit) =>
        step lll detL (fun c => min (d c) p.1.2.length) ρ J p.1 p.2.1) :=
      Automatic.Poly.comp (f := fun p : (β × List Unit) × St =>
        step lll detL (fun c => min (d c) p.1.2.length) ρ J p.1 p.2)
        (g := fun p : (β × List Unit) × (St × Unit) => (p.1, p.2.1)) hstep (by fun_prop)
    have h2 : Poly (fun p : (β × List Unit) × (St × Unit) =>
        bud (fun c => min (d c) p.1.2.length) ρ p.1) := lift1 hbud
    have h : Poly (fun p : (β × List Unit) × (St × Unit) =>
        if okSt (bud (fun c => min (d c) p.1.2.length) ρ p.1)
          (step lll detL (fun c => min (d c) p.1.2.length) ρ J p.1 p.2.1).1
        then step lll detL (fun c => min (d c) p.1.2.length) ρ J p.1 p.2.1 else p.2.1) :=
      Automatic.Poly.ite (okSt_c h2 (by fun_prop)) h1 (by fun_prop)
    exact pcongr h (fun p => rfl)
  obtain ⟨Pi, hPi⟩ := out_bound hinit
  obtain ⟨Pr, hPr⟩ := out_bound (Automatic.Poly.comp hρ (Automatic.Poly.fst (α := β) (β := List Unit)))
  obtain ⟨Pc, hPc⟩ := out_bound hcand
  have hbudv : ∀ e : β × List Unit, bud (fun c => min (d c) e.2.length) ρ e ≤
      (enc e).length ^ 2 * (1 + Pr.eval (enc e).length + (enc e).length) ^ 2 := by
    intro e
    have hP : e.2.length ≤ (enc e).length := by
      have := len_le_enc e.2; rw [enc_pair_len] at *; omega
    have hU : (uL (fun c => min (d c) e.2.length) ρ e.1).length ≤
        1 + Pr.eval (enc e).length + (enc e).length := by
      have h1 : (uL (fun c => min (d c) e.2.length) ρ e.1).length =
          1 + (ρ e.1).bits.length + min (d e.1) e.2.length := by
        simp [uL]; omega
      have h2 : (ρ e.1).bits.length ≤ Pr.eval (enc e).length := by
        have := hPr e; simp only [enc_nat_len] at this; rw [Nat.size_eq_bits_len]; exact this
      omega
    unfold bud
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hP 2) (Nat.pow_le_pow_left hU 2)
  set Pb : Polynomial ℕ := Polynomial.X ^ 2 * (1 + Pr + Polynomial.X) ^ 2 with hPb
  have hPbe : ∀ N, Pb.eval N = N ^ 2 * (1 + Pr.eval N + N) ^ 2 := by
    intro N; simp [hPb]
  set A : Polynomial ℕ := Pi + PsSt.comp Pb with hA
  have hAe : ∀ N, A.eval N = Pi.eval N + sSt (Pb.eval N) := by
    intro N; simp [hA, PsSt_eval]
  have hsSt_mono : ∀ a b, a ≤ b → sSt a ≤ sSt b := by
    intro a b h; rw [← PsSt_eval, ← PsSt_eval]; exact pmono _ h
  have key : ∀ (e : β × List Unit) (pre : List Unit) (st : St),
      ((st.1 = (init (fun c => min (d c) e.2.length) ρ J e.1).1 ∨
          okSt (bud (fun c => min (d c) e.2.length) ρ e) st.1 = true) ∧
        (st.2 = (init (fun c => min (d c) e.2.length) ρ J e.1).2 ∨
          ∃ L : List Sec, (L = (init (fun c => min (d c) e.2.length) ρ J e.1).1 ∨
            okSt (bud (fun c => min (d c) e.2.length) ρ e) L = true) ∧
            st.2 ∈ cand lll detL d J (e, L))) →
      let st' := pre.foldl (fun s _ => clampStep lll detL (fun c => min (d c) e.2.length) ρ J e s) st
      ((st'.1 = (init (fun c => min (d c) e.2.length) ρ J e.1).1 ∨
          okSt (bud (fun c => min (d c) e.2.length) ρ e) st'.1 = true) ∧
        (st'.2 = (init (fun c => min (d c) e.2.length) ρ J e.1).2 ∨
          ∃ L : List Sec, (L = (init (fun c => min (d c) e.2.length) ρ J e.1).1 ∨
            okSt (bud (fun c => min (d c) e.2.length) ρ e) L = true) ∧
            st'.2 ∈ cand lll detL d J (e, L))) := by
    intro e pre
    induction pre with
    | nil => intro st h; exact h
    | cons u pre ih =>
      intro st h
      simp only [List.foldl_cons]
      apply ih
      unfold clampStep
      simp only []
      split_ifs with hok
      · refine ⟨Or.inr hok, ?_⟩
        rcases step_inc lll detL d ρ J e st with h2 | h2
        · rw [h2]; exact h.2
        · exact Or.inr ⟨st.1, h.1, h2⟩
      · exact h
  refine FptBridge.poly_foldl
    (op := fun (e : β × List Unit) (s : St) (_ : Unit) =>
      clampStep lll detL (fun c => min (d c) e.2.length) ρ J e s)
    (xs := fun e => fuel (fun c => min (d c) e.2.length) ρ e)
    (g0 := fun e => init (fun c => min (d c) e.2.length) ρ J e.1) hop (fuelC_c hd hρ) hinit
    (2 * A + 1 + Pi + Pc.comp (2 * Polynomial.X + 1 + A)) ?_ |> fun h =>
      (show Poly (cvMinC lll detL d ρ J) from
        pcongr (Automatic.Poly.comp (f := fun s : St => s.2.1) (by fun_prop) h) (fun e => rfl))
  intro e pre suf _
  set N := (enc e).length with hN
  have hPiN : (enc (init (fun c => min (d c) e.2.length) ρ J e.1)).length ≤ Pi.eval N := hPi e
  have hinv := key e pre (init (fun c => min (d c) e.2.length) ρ J e.1) ⟨Or.inl rfl, Or.inl rfl⟩
  simp only [] at hinv
  set st' := pre.foldl (fun s _ => clampStep lll detL (fun c => min (d c) e.2.length) ρ J e s)
    (init (fun c => min (d c) e.2.length) ρ J e.1) with hst'
  have hi1 : (enc (init (fun c => min (d c) e.2.length) ρ J e.1).1).length ≤ Pi.eval N := by
    have := hPiN; rw [enc_pair_len] at this; omega
  have hi2 : (enc (init (fun c => min (d c) e.2.length) ρ J e.1).2).length ≤ Pi.eval N := by
    have := hPiN; rw [enc_pair_len] at this; omega
  have hbudN : bud (fun c => min (d c) e.2.length) ρ e ≤ Pb.eval N := by
    rw [hPbe]; exact hbudv e
  have hL : ∀ L : List Sec, (L = (init (fun c => min (d c) e.2.length) ρ J e.1).1 ∨
      okSt (bud (fun c => min (d c) e.2.length) ρ e) L = true) → (enc L).length ≤ A.eval N := by
    intro L hL
    rw [hAe]
    rcases hL with hL | hL
    · rw [hL]; omega
    · have := (okSt_enc _ L hL).trans (hsSt_mono _ _ hbudN); omega
  have h1 : (enc st'.1).length ≤ A.eval N := hL _ hinv.1
  have h2 : (enc st'.2).length ≤ Pi.eval N + Pc.eval (2 * N + 1 + A.eval N) := by
    rcases hinv.2 with h | ⟨L, hL1, hL2⟩
    · rw [h]; omega
    · have h3 := (enc_mem_len _ _ hL2).trans (hPc (e, L))
      rw [enc_pair_len e L, ← hN] at h3
      have h4 := pmono Pc (show 2 * N + 1 + (enc L).length ≤ 2 * N + 1 + A.eval N by
        have := hL L hL1; omega)
      omega
  have h5 : (enc st').length = 2 * (enc st'.1).length + 1 + (enc st'.2).length := enc_pair_len _ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  omega
theorem le_convNeed (n : ℕ) : n ≤ convNeed n := by
  unfold convNeed
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : n ≤ 2 ^ (4 * n + 16) := by
    have : n < 2 ^ (4 * n + 16) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have h3 : 2 ^ n ≤ 2 ^ (2 ^ (4 * n + 16)) := Nat.pow_le_pow_right (by norm_num) h2
  omega
theorem convic_poly' {β : Type} [Coding β] (d ρ : β → ℕ) (hd : Poly d) (hρ : Poly ρ)
    (J : β × List ℤ → ℤ) (hJ : Poly J) :
    ∃ m : β × List Unit → List ℤ, Poly m ∧ CMSpec d ρ J m := by
  obtain ⟨lll, hlP, hlS⟩ := InfoLossLAR.WorstCase.NativeLLL.Uniform.exists_reduce
  obtain ⟨detL, hdP, hdS⟩ := InfoLossLAR.WorstCase.RegevSketch.native_integer_determinant
  refine ⟨cvMinC lll detL d ρ J, run_polyC lll detL hlP hdP d ρ hd hρ J hJ, ?_⟩
  intro ctx pad hn hP hconv
  have hle : d (ctx, pad).1 ≤ (ctx, pad).2.length := (le_convNeed _).trans hP
  rw [cvMinC_eq lll detL d ρ J (ctx, pad) hle]
  exact run_correct lll detL (fun A hA => hlS A hA) hdS d ρ J (ctx, pad) hn hP hconv
end FourBlockIP350.CV.P
end


