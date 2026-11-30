-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_brute
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:14.306752+00:00
-- url     : https://prove2.me/submissions/3dfbb83d-7ee4-4235-b8d7-0fec98982a21

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RS3_PR1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

variable {w : ℕ} {E : Env}

abbrev nv (w : ℕ) (a : ℕ) : BitVec w := iv w (a : ℤ)

theorem nv_toInt {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toInt = a :=
  toInt_iv_nat (by positivity) h

theorem nv_toNat {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toNat = a := by
  have hw : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  rw [toNat_iv (by positivity) (by linarith)]; simp

theorem nv_nonneg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : 0 ≤ (nv w a).toInt := by
  rw [nv_toInt ha]; positivity

theorem natv {A : St w} {x : Fin NV} {a : ℕ} (h : A.v x = nv w a) (ha : (a : ℤ) < 2 ^ (w - 1)) :
    A.nat x = a := by
  unfold St.nat; rw [h, nv_toInt ha]; simp

theorem r_setc (x : Fin NV) (k : ℤ) (A : St w) (c : ℕ) :
    Runs E (.setc x k) A c (cC k) (fun B d => B = A.setv x (BitVec.ofInt w k) ∧ d = c) :=
  Runs.prim (HExec.setc x k A c)

theorem r_add (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.add x y z) A c 1 (fun B d => B = A.setv x (A.v y + A.v z) ∧ d = c) :=
  Runs.prim (HExec.add x y z A c)

theorem r_sub (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.sub x y z) A c 1 (fun B d => B = A.setv x (A.v y - A.v z) ∧ d = c) :=
  Runs.prim (HExec.sub x y z A c)

theorem r_mul (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.mul x y z) A c 1 (fun B d => B = A.setv x (A.v y * A.v z) ∧ d = c) :=
  Runs.prim (HExec.mul x y z A c)

theorem r_aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aget x t i) A c 30 (fun B d => B = A.setv x (A.a t k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aget (E := E) x t i A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_aset (t : Fin NA) (i y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aset t i y) A c 30 (fun B d => B = A.seta t k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aset (E := E) t i y A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_eget (x p : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eget x p) A c 1 (fun B d => B = A.setv x (A.e k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eget (E := E) x p A c h0
  rw [hn] at this
  exact Runs.prim this

theorem r_eset (p y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eset p y) A c 1 (fun B d => B = A.sete k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eset (E := E) p y A c h0
  rw [hn] at this
  exact Runs.prim this

theorem Runs.bind' {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P)
    (hk : k1 + k2 ≤ k) : Runs E (.seq s1 s2) A c k P :=
  (Runs.seq h1 (fun _ _ h => h.1 ▸ h.2 ▸ h2)).mono hk (fun _ _ h => h)

theorem Runs.last {s : HS} {A A1 : St w} {c c1 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s A c k (fun B d => B = A1 ∧ d = c1)) (hP : P A1 c1) : Runs E s A c k P :=
  h1.mono le_rfl (fun _ _ h => h.1 ▸ h.2 ▸ hP)

theorem w_lt {w : ℕ} (h : 16 ≤ w) : (w : ℤ) < 2 ^ (w - 1) := by
  have h1 := Nat.lt_two_pow_self (n := w - 2)
  have h2 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    rw [← pow_succ']; congr 1; omega
  exact_mod_cast (show w < 2 ^ (w - 1) by omega)

theorem vi_eq {A : St w} {x : Fin NV} {z : ℤ} (h : (A.v x).toInt = z) : A.v x = iv w z := by
  rw [← h, iv_toInt]

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

def outArr (t : Fin NA) (i n cv one x p base : Fin NV) : HS :=
  forLoop i n cv one (.seq (.aget x t i) (.seq (.add p base i) (.eset p x)))

theorem outArr_free (t : Fin NA) (i n cv one x p base : Fin NV) :
    (outArr t i n cv one x p base).EvalFree := by
  simp [outArr, forLoop, HS.EvalFree]

theorem outArr_runs {w : ℕ} {E : Env} (t : Fin NA) (i n cv one x p base : Fin NV)
    (hd : [i, n, cv, one, x, p, base].Nodup)
    (N B0 : ℕ) (hN : ((B0 + N : ℕ) : ℤ) < 2 ^ (w - 1)) (hW : Win w N) (A : St w) (c : ℕ)
    (hn : (A.v n).toInt = N) (hb : A.v base = nv w B0) :
    Runs E (outArr t i n cv one x p base) A c (N * 39 + 12) (fun A' c' =>
      c' = c ∧ A'.a = A.a ∧ (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → z ≠ p → A'.v z = A.v z) ∧
      (∀ m, A'.e m = if B0 ≤ m ∧ m < B0 + N then A.a t (m - B0) else A.e m)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hin, hicv, hione, hix, hip, hib⟩, ⟨hncv, hnone, hnx, hnp, hnb⟩, ⟨hcvone, hcvx, hcvp, hcvb⟩,
    ⟨honex, honep, honeb⟩, ⟨hxp, hxb⟩, hpb, -⟩ := hd
  let Inv : ℕ → St w → ℕ → Prop := fun k B d =>
    d = c ∧ B.a = A.a ∧ (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → z ≠ p → B.v z = A.v z) ∧
      (∀ m, B.e m = if B0 ≤ m ∧ m < B0 + k then A.a t (m - B0) else A.e m)
  have hN' : (N : ℤ) < 2 ^ (w - 1) := lt_of_le_of_lt (by push_cast; omega) hN
  have H := forLoop_runs (E := E) i n cv one hin hicv hione hncv hnone hcvone
    (.seq (.aget x t i) (.seq (.add p base i) (.eset p x))) N 32 hN' Inv ?_ ?_ A c
    ⟨rfl, rfl, fun _ _ _ _ _ _ => rfl, fun m => by simp⟩ hn
  · refine H.mono (by omega) ?_
    rintro B d ⟨hI, -⟩; exact hI
  · rintro k B d y u hy ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun z a b e f g => ?_, h4⟩
    simp only [St.setv_v]
    rw [if_neg (by rintro rfl; rcases hy with rfl | rfl | rfl <;> contradiction)]
    exact h3 z a b e f g
  · intro k hk B d ⟨h1, h2, h3, h4⟩ hi _ _
    have hki : B.v i = nv w k := vi_eq hi
    have hk' : (k : ℤ) < 2 ^ (w - 1) := by omega
    have hWk : Win w k := hW.mono hk.le
    have hB2p : ((B.setv x (B.a t k)).setv p ((B.setv x (B.a t k)).v base +
        (B.setv x (B.a t k)).v i)).v p = nv w (B0 + k) := by
      simp only [St.setv_v, if_true, if_neg (Ne.symm hxb), if_neg hix, hki]
      rw [h3 base (Ne.symm hib) (Ne.symm hcvb) (Ne.symm honeb) (Ne.symm hxb) (Ne.symm hpb), hb]
      simp only [nv, ← iv_add]; push_cast; rfl
    have hBk : (B0 + k : ℕ) < (2 : ℤ) ^ (w - 1) := lt_of_le_of_lt (by push_cast; omega) hN
    refine Runs.bind' (r_aget x t i B d hki hk' hWk) (Runs.bind' (r_add p base i _ d)
      (Runs.last (r_eset p x _ d hB2p hBk) ?_) le_rfl) (by omega)
    refine ⟨⟨h1, h2, fun z a b e f g => ?_, fun m => ?_⟩, ?_, ?_, ?_⟩
    · simp only [St.sete_v, St.setv_v, if_neg g, if_neg f]; exact h3 z a b e f g
    · simp only [St.sete_e, St.setv_e, St.setv_v, if_neg hxp, if_true, h4]
      by_cases hm : m = B0 + k
      · rw [if_pos hm, if_pos (by omega), h2, hm]; congr 1; omega
      · rw [if_neg hm]
        by_cases hm2 : B0 ≤ m ∧ m < B0 + k
        · rw [if_pos hm2, if_pos (by omega)]
        · rw [if_neg hm2, if_neg (by omega)]
    · simp only [St.sete_v, St.setv_v, if_neg hip, if_neg hix]
    · simp only [St.sete_v, St.setv_v, if_neg hnp, if_neg hnx]
    · simp only [St.sete_v, St.setv_v, if_neg honep, if_neg honex]

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

theorem getD_L (a b : ℤ) (as bs : List ℤ) (j : ℕ) : ([a,b] ++ as ++ bs).getD (j + 2) 0 =
    if j < as.length then as.getD j 0 else bs.getD (j - as.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append]
  split_ifs with h1
  · rfl
  · rfl

def bruteTail : HS :=
  .seq (.add 27 vN vN) (.seq (.setc 28 2) (.seq (.add 27 27 28) (.seq (.mul 27 27 vWH)
    (.seq (.setc 28 0) (.eset 28 27)))))

def brutePre : HS :=
  .seq (.setc 16 1) (.seq (.setc 17 2) (.seq (.eset 17 vN) (.seq (.setc 18 0)
      (.seq (.eset 16 18) (.setc 25 3)))))

def bruteHS : HS :=
  .seq brutePre (.seq (outArr aAS 20 vN 21 22 23 24 25)
  (.seq (.add 26 25 vN) (.seq (outArr aBS 20 vN 21 22 23 24 26) bruteTail)))

theorem bruteHS_free : bruteHS.EvalFree := by
  simp [bruteHS, brutePre, bruteTail, outArr, forLoop, HS.EvalFree]

theorem bruteTail_runs {w : ℕ} {E : Env} (n : ℕ) (A : St w) (c : ℕ)
    (h0 : A.v 0 = nv w n) (h1 : A.v 1 = nv w w) (hfit : ((2 * n + 2) * w : ℕ) < (2 : ℤ) ^ (w - 1)) :
    Runs E bruteTail A c 20 (fun A' c' => c' = c ∧ (A'.e 0).toNat = (2 * n + 2) * w ∧
      ∀ m, m ≠ 0 → A'.e m = A.e m) := by
  have hz : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  unfold bruteTail
  refine Runs.bind' (r_add _ _ _ _ _) (Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_add _ _ _ _ _)
    (Runs.bind' (r_mul _ _ _ _ _) (Runs.bind' (r_setc _ _ _ _)
    (Runs.last (r_eset 28 27 _ _ (k := 0) (by simp) hz) ?_) le_rfl) le_rfl) le_rfl) le_rfl)
    (by simp only [cC_0]; have : cC 2 ≤ 10 := by decide
        omega)
  refine ⟨rfl, ?_, fun m hm => by simp [hm]⟩
  simp only [St.sete_e, if_true, St.setv_v, vN, vWH, Fin.isValue, Fin.reduceEq, if_false, h0, h1]
  have : (nv w n + nv w n + BitVec.ofInt w 2) * nv w w = nv w ((2 * n + 2) * w) := by
    simp only [nv, ← iv_add, ← iv_mul]; push_cast; ring_nf
  rw [this]; exact nv_toNat hfit

theorem bruteHS_runs {w : ℕ} {E : Env} (hw : 16 ≤ w) (as bs : List ℤ) (A : St w) (c : ℕ)
    (hbl : bs.length = as.length)
    (hW : Win w as.length)
    (h0 : A.v 0 = nv w as.length) (h1 : A.v 1 = nv w w)
    (hAS : ALo A aAS 0 as) (hBS : ALo A aBS 0 bs)
    (hfit : (([0, (as.length : ℤ)] ++ as ++ bs).length + 2) * w < 2 ^ (w - 2)) :
    Runs E bruteHS A c (200 * (as.length + 1))
      (fun A' c' => OutOK A' ([0, (as.length : ℤ)] ++ as ++ bs) ∧ c' = c) := by
  set n := as.length with hn
  have hW' : (100 + 32 * n + 32 : ℤ) ≤ 2 ^ (w - 1) := by unfold Win at hW; exact_mod_cast hW
  have hpos : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  have hn3 : ((3 + n + n : ℕ) : ℤ) < 2 ^ (w - 1) := by push_cast; omega
  have hLl : ([0, (n : ℤ)] ++ as ++ bs).length = 2 * n + 2 := by simp [hbl]; omega
  rw [hLl] at hfit
  have hfit' : ((2 * n + 2) * w : ℕ) < (2 : ℤ) ^ (w - 1) := by
    have : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (2 * n + 2) * w < 2 ^ (w - 1) := by nlinarith
    exact_mod_cast this
  -- prefix states
  set A1 : St w := ((((A.setv 16 (BitVec.ofInt w 1)).setv 17 (BitVec.ofInt w 2)).sete 2 (A.v 0)).setv
    18 (BitVec.ofInt w 0)).sete 1 (BitVec.ofInt w 0) with hA1
  set A1' := A1.setv 25 (BitVec.ofInt w 3) with hA1'
  have hpre : Runs E brutePre A c 30 (fun B d => B = A1' ∧ d = c) := by
    unfold brutePre
    refine Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_setc _ _ _ _)
      (Runs.bind' (r_eset 17 vN _ _ (k := 2) (by simp) (by omega)) (Runs.bind' (r_setc _ _ _ _)
      (Runs.bind' (r_eset 16 18 _ _ (k := 1) (by simp) (by omega)) (r_setc _ _ _ _) le_rfl)
      le_rfl) le_rfl) le_rfl) ?_
    · have : cC 2 ≤ 10 ∧ cC 3 ≤ 10 := by decide
      simp only [cC_0, cC_1]; omega
  have hA1'0 : (A1'.v vN).toInt = n := by
    simp only [hA1', hA1, St.setv_v, St.sete_v, vN, Fin.isValue, Fin.reduceEq, if_false, h0]
    exact nv_toInt (by omega)
  have hA1'25 : A1'.v 25 = nv w 3 := by simp [hA1']
  have L1 := outArr_runs (E := E) aAS 20 vN 21 22 23 24 25 (by decide) n 3 (by omega) hW A1' c
    hA1'0 hA1'25
  have hAS' : ∀ i, i < n → A.a aAS i = iv w (as.getD i 0) := fun i hi => by
    rw [← hAS i hi, zero_add, iv_toInt]
  have hBS' : ∀ i, i < n → A.a aBS i = iv w (bs.getD i 0) := fun i hi => by
    rw [← hBS i (by omega), zero_add, iv_toInt]
  unfold bruteHS
  refine Runs.bind' hpre (Runs.seq' (k2 := 1 + ((n * 39 + 12) + 20)) L1 ?_ le_rfl) (by omega)
  rintro A2 d2 ⟨hd2, ha2, hv2, he2⟩
  have hA2_0 : A2.v 0 = nv w n := by
    rw [hv2 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [hA1', hA1, h0]
  have hA2_1 : A2.v 1 = nv w w := by
    rw [hv2 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [hA1', hA1, h1]
  have hA2_25 : A2.v 25 = nv w 3 := by
    rw [hv2 25 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hA1'25
  set A3 := A2.setv 26 (A2.v 25 + A2.v vN) with hA3
  have hA3_0 : (A3.v vN).toInt = n := by
    simp only [hA3, St.setv_v, vN, Fin.isValue, Fin.reduceEq, if_false, hA2_0]
    exact nv_toInt (by omega)
  have hA3_26 : A3.v 26 = nv w (3 + n) := by
    simp only [hA3, St.setv_v, if_true, vN, hA2_0, hA2_25, nv, ← iv_add]; push_cast; rfl
  have L2 := outArr_runs (E := E) aBS 20 vN 21 22 23 24 26 (by decide) n (3 + n) (by omega) hW A3
    d2 hA3_0 hA3_26
  refine Runs.bind' (r_add 26 25 vN A2 d2) (Runs.seq' (k2 := 20) L2 ?_ le_rfl) le_rfl
  rintro A4 d4 ⟨hd4, ha4, hv4, he4⟩
  have hA4_0 : A4.v 0 = nv w n := by
    rw [hv4 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [hA3, hA2_0]
  have hA4_1 : A4.v 1 = nv w w := by
    rw [hv4 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [hA3, hA2_1]
  refine Runs.mono (bruteTail_runs n A4 d4 hA4_0 hA4_1 hfit') le_rfl ?_
  rintro A5 d5 ⟨hd5, h5e0, h5e⟩
  refine ⟨⟨by rw [h5e0, hLl], fun j hj => ?_⟩, by omega⟩
  rw [hLl] at hj
  have ha3 : A3.a = A.a := by rw [hA3, St.setv_a, ha2, hA1']; rfl
  rw [h5e (1 + j) (by omega), he4, ha3, hA3, St.setv_e, he2]
  rcases j with _ | _ | j
  · rw [if_neg (by omega), if_neg (by omega)]; simp [hA1', hA1]
  · rw [if_neg (by omega), if_neg (by omega)]; simp [hA1', hA1, h0]
  · rw [getD_L]
    by_cases hjn : j < n
    · rw [if_neg (by omega), if_pos (by omega), if_pos hjn, hA1', St.setv_a, hA1]
      simp only [St.sete_a, St.setv_a]
      rw [hAS' _ (by omega)]; congr 2; omega
    · rw [if_pos (by omega), if_neg hjn, hBS' _ (by omega)]; congr 2; omega

end RS3_PR1

namespace RS3_PR1
open RecoveryStorage3SUM.PR

theorem le_bigI (cfg : VCfg) (n : ℕ) : n + 2 ≤ bigI cfg n := by
  unfold bigI
  have h1 : 1 ≤ (cfg.cJ + cfg.cK + cfg.cA + 12) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h2 : n + 2 ≤ (n + 2) ^ 10 := Nat.le_self_pow (by norm_num) _
  nlinarith

end RS3_PR1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR

theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.n ≤ X.cfg.n0 → (([0, (X.n : ℤ)] ++ X.as ++ X.bs).length + 2) * X.w < 2 ^ (X.w - 2) →
    ∀ (A : St X.w) c, X.S_in A → X.ExtInit A →
    Runs X.E ph A c (κ * X.sh0)
      (fun A' c' => OutOK A' ([0, (X.n : ℤ)] ++ X.as ++ X.bs) ∧ c' = c) := by
  refine ⟨RS3_PR1.bruteHS, RS3_PR1.bruteHS_free, 200, fun X _ hG _ hfit A c hS _ => ?_⟩
  obtain ⟨hN, hWH, hAS, hBS, -⟩ := hS
  have hW : Win X.w X.n := hG.2.1.2.2.1.mono (by have := RS3_PR1.le_bigI X.cfg X.n; omega)
  exact RS3_PR1.bruteHS_runs hG.2.1.1 X.as X.bs A c hG.1.bs_length hW (RS3_PR1.vi_eq hN)
    (RS3_PR1.vi_eq hWH) hAS hBS hfit
