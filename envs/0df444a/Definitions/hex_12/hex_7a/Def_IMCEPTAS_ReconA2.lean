-- Prove2me | Definitions.hex_12.hex_7a.Def_IMCEPTAS_ReconA2
-- name    : IMCEPTAS_ReconA2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:17:57.717436+00:00
-- url     : https://prove2.me/theorems/127a8b35-eedd-4c99-be5a-862fdfcdfd34
-- title:
--   EPTAS for interval Max-Cut: reconstruction Ia
-- statement:
--   Reconstruction for the program of Theorem 1.1, part 1: the arithmetic of allowed counts and table indices used to read the tables (digits of $D_g$, congruence of table entries under agreement of the boundary vectors, bounds), the summation procedure, and the **argmax** procedure that returns a best finite entry $t^\ast$ of the root table.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_de.hex_4e.Def_IMCEPTAS_ReconA

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

def chkAcc : Stmt :=
  .set 26 (v 9 +' v 23) ;;
  .set 27 (v 13 -' v 14) ;; .set 27 (v 21 *' v 27) ;; .set 26 (v 26 +' v 27) ;;
  .set 27 (v 17 -' v 21) ;; .set 27 (v 27 *' v 14) ;; .set 26 (v 26 +' v 27) ;;
  .set 26 (v 26 +' v 24) ;;
  .set 27 (v 15 -' v 16) ;; .set 27 (v 22 *' v 27) ;; .set 26 (v 26 +' v 27) ;;
  .set 27 (v 18 -' v 22) ;; .set 27 (v 27 *' v 16) ;; .set 26 (v 26 +' v 27)

def chkSt : Stmt :=
  .ite (v 26 =' v 6)
    (.set 10 (k 1) ;; .set 28 (aC 7 (v 25)) ;; .store (v 28) (v 21) ;;
     .set 28 (aC 7 (v 25 +' k 1)) ;; .store (v 28) (v 22))
    .skip

def chk : Stmt :=
  .set 22 (v 7 -' v 8 -' v 21) ;;
  .ite (v 22 <' k 0) .skip
   (.ite (v 18 <' v 22) .skip
    (.set 28 (v 19 +' v 21) ;; .set 23 (M (v 28)) ;;
     .set 28 (v 20 +' v 22) ;; .set 24 (M (v 28)) ;;
     .ite (v 23 <' k 0) .skip
      (.ite (v 24 <' k 0) .skip (.seq chkAcc chkSt))))

def Cnd (m : ℕ → ℤ) (z t ys lc u0 r0 u1 r1 W0 W1 : ℤ) (a0 a1 j t1 : ℕ) : Prop :=
  (t1 : ℤ) = t - ys - j ∧ (t1 : ℤ) ≤ W1 ∧ 0 ≤ m (a0 + j) ∧ 0 ≤ m (a1 + t1) ∧
  lc + m (a0 + j) + j * (u0 - r0) + (W0 - j) * r0 + m (a1 + t1) + t1 * (u1 - r1) +
    (W1 - t1) * r1 = z

def ChkLoc (x : ℕ) : Prop := x = 10 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 26 ∨ x = 27 ∨ x = 28

theorem setOp {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x y z : ℕ} {o : Op} {s : Stmt} {a b : ℤ} (c : ℤ) (hy : σ.loc y = a) (hz : σ.loc z = b)
    (hc : o.eval a b = c) (hb : |c| ≤ lim.word) (hT : 4 ≤ T)
    (h : Ends lim P d s (σ.setv x c) (T - 4) Q) :
    Ends lim P d (.seq (.set x (.op o (.var y) (.var z))) s) σ T Q := by
  have e1 : Expr.val σ (.op o (.var y) (.var z)) = c := by simp only [Expr.val, hy, hz]; exact hc
  refine Ends.setB (by simp only [Expr.Safe, Expr.val, hy, hz, hc]; exact ⟨trivial, trivial, hb⟩) (by simp [Expr.cost]; omega) ?_
  rw [e1]; exact h

theorem setOpL {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x y z : ℕ} {o : Op} {a b : ℤ} (c : ℤ) (hy : σ.loc y = a) (hz : σ.loc z = b)
    (hc : o.eval a b = c) (hb : |c| ≤ lim.word) (hT : 4 ≤ T) (h : Q (σ.setv x c)) :
    Ends lim P d (.set x (.op o (.var y) (.var z))) σ T Q := by
  have e1 : Expr.val σ (.op o (.var y) (.var z)) = c := by simp only [Expr.val, hy, hz]; exact hc
  refine Ends.setL (by simp only [Expr.Safe, Expr.val, hy, hz, hc]; exact ⟨trivial, trivial, hb⟩) (by simp [Expr.cost]; omega) ?_
  rw [e1]; exact h

theorem acc_run (lim : Limits) (P : Program) (d : ℕ) (τ : State)
    (B lc u0 r0 u1 r1 W0 W1 j t1 e0 e1 : ℤ)
    (h9 : τ.loc 9 = lc) (h13 : τ.loc 13 = u0) (h14 : τ.loc 14 = r0) (h15 : τ.loc 15 = u1)
    (h16 : τ.loc 16 = r1) (h17 : τ.loc 17 = W0) (h18 : τ.loc 18 = W1) (h21 : τ.loc 21 = j)
    (h22 : τ.loc 22 = t1) (h23 : τ.loc 23 = e0) (h24 : τ.loc 24 = e1)
    (hW : 100 * B ≤ lim.word)
    (blc : |lc| ≤ 5 * B) (be0 : |e0| ≤ 2 * B) (be1 : |e1| ≤ 2 * B)
    (q1 : |u0 - r0| ≤ B) (q2 : |W0 - j| ≤ B) (q3 : |u1 - r1| ≤ B) (q4 : |W1 - t1| ≤ B)
    (p1 : |j * (u0 - r0)| ≤ B) (p2 : |(W0 - j) * r0| ≤ B) (p3 : |t1 * (u1 - r1)| ≤ B)
    (p4 : |(W1 - t1) * r1| ≤ B) :
    Ends lim P d chkAcc τ 60 (fun σ' =>
      σ'.loc 26 = lc + e0 + j * (u0 - r0) + (W0 - j) * r0 + e1 + t1 * (u1 - r1) + (W1 - t1) * r1 ∧
      σ'.mem = τ.mem ∧ ∀ x, x ≠ 26 → x ≠ 27 → σ'.loc x = τ.loc x) := by
  rw [abs_le] at blc be0 be1 q1 q2 q3 q4 p1 p2 p3 p4
  unfold chkAcc
  refine setOp (lc + e0) h9 h23 rfl (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (u0 - r0) (by simp [h13]) (by simp [h14]) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (j * (u0 - r0)) (by simp [h21]) (by simp) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (lc + e0 + j * (u0 - r0)) (by simp) (by simp) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (W0 - j) (by simp [h17]) (by simp [h21]) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp ((W0 - j) * r0) (by simp) (by simp [h14]) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (lc + e0 + j * (u0 - r0) + (W0 - j) * r0) (by simp) (by simp) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (lc + e0 + j * (u0 - r0) + (W0 - j) * r0 + e1) (by simp) (by simp [h24]) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (u1 - r1) (by simp [h15]) (by simp [h16]) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (t1 * (u1 - r1)) (by simp [h22]) (by simp) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (lc + e0 + j * (u0 - r0) + (W0 - j) * r0 + e1 + t1 * (u1 - r1)) (by simp) (by simp) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp (W1 - t1) (by simp [h18]) (by simp [h22]) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOp ((W1 - t1) * r1) (by simp) (by simp [h16]) rfl
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine setOpL (lc + e0 + j * (u0 - r0) + (W0 - j) * r0 + e1 + t1 * (u1 - r1) + (W1 - t1) * r1)
    (by simp) (by simp) rfl (by rw [abs_le]; constructor <;> linarith) (by norm_num) ?_
  refine ⟨by simp, rfl, fun x hx1 hx2 => ?_⟩
  simp [Function.update_apply, hx1, hx2]

theorem st_run (lim : Limits) (P : Program) (d : ℕ) (τ : State) (n K c2 j t1 : ℕ) (z cand : ℤ)
    (h0 : τ.loc 0 = n) (h1 : τ.loc 1 = K) (h6 : τ.loc 6 = z) (h21 : τ.loc 21 = j)
    (h22 : τ.loc 22 = t1) (h25 : τ.loc 25 = c2) (h26 : τ.loc 26 = cand)
    (hw : 2 ^ 20 * ((n : ℤ) + 1) ^ 4 + 4 * (lim.space : ℤ) ≤ lim.word)
    (hts : cb n K 7 + c2 + 1 < lim.space) :
    Ends lim P d chkSt τ 60 (fun σ' => (∀ x, x ≠ 10 → x ≠ 28 → σ'.loc x = τ.loc x) ∧
      ((cand = z ∧ σ'.loc 10 = 1 ∧ σ'.mem = Function.update (Function.update τ.mem
          (cb n K 7 + c2) j) (cb n K 7 + c2 + 1) t1) ∨
       (cand ≠ z ∧ σ'.loc 10 = τ.loc 10 ∧ σ'.mem = τ.mem))) := by
  have hN4 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hN1 : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hcw : ((cb n K 7 : ℕ) : ℤ) + ((c2 : ℤ) + 1) + 30 ≤ lim.word := by
    have : ((cb n K 7 + c2 + 1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hts
    push_cast at this; linarith
  unfold chkSt
  refine Ends.iteL (by simp) (by simp) ?_ ?_
  · intro heq
    simp [h6, h26] at heq
    have hcb0 : (0 : ℤ) ≤ ((cb n K 7 : ℕ) : ℤ) := by positivity
    have hc20 : (0 : ℤ) ≤ (c2 : ℤ) := by positivity
    refine Ends.setB (by simp [hw1]) (by simp) ?_
    refine setC n K 7 (v 25) (c2 : ℤ) (by simp [h0]) (by simp [h1]) trivial (by simp [h25])
      (by positivity) (by norm_num) (by linarith) (by simp) ?_
    refine Ends.storeB (by simp) (by simp) (by simp [Limits.Addr]; constructor <;> omega) (by simp) ?_
    refine setC n K 7 (v 25 +' k 1) ((c2 : ℤ) + 1) (by simp [h0]) (by simp [h1])
      (by simp [h25, abs_le]; constructorm* _ ∧ _ <;> linarith) (by simp [h25])
      (by positivity) (by norm_num) hcw (by simp) ?_
    refine Ends.storeL (by simp) (by simp) (by simp [Limits.Addr]; constructor <;> omega) (by simp) ?_
    refine ⟨fun x hx1 hx2 => by simp [Function.update_apply, hx1, hx2], Or.inl ⟨heq, by simp, ?_⟩⟩
    have ta1 : (((cb n K 7 : ℕ) : ℤ) + (c2 : ℤ)).toNat = cb n K 7 + c2 := by omega
    have ta2 : (((cb n K 7 : ℕ) : ℤ) + ((c2 : ℤ) + 1)).toNat = cb n K 7 + c2 + 1 := by omega
    simp [h21, h22, ta1, ta2]
  · intro hne
    simp [h6, h26] at hne
    exact Ends.skip' ⟨fun _ _ _ => rfl, Or.inr ⟨hne, rfl, rfl⟩⟩

theorem chk_frame {σ τ : State}
    (h : ∀ x, x ≠ 10 → x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 26 → x ≠ 27 → x ≠ 28 → τ.loc x = σ.loc x) :
    ∀ x, ¬ ChkLoc x → τ.loc x = σ.loc x := by
  intro x hx
  simp only [ChkLoc, not_or] at hx
  exact h x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1 hx.2.2.2.2.2.2

theorem tail_run (lim : Limits) (P : Program) (d : ℕ) (σ τ : State) (n K c2 j t1 : ℕ)
    (B z t ys lc u0 r0 u1 r1 W0 W1 : ℤ) (a0 a1 : ℕ)
    (h0 : τ.loc 0 = n) (h1 : τ.loc 1 = K) (h6 : τ.loc 6 = z) (h9 : τ.loc 9 = lc)
    (h13 : τ.loc 13 = u0) (h14 : τ.loc 14 = r0) (h15 : τ.loc 15 = u1) (h16 : τ.loc 16 = r1)
    (h17 : τ.loc 17 = W0) (h18 : τ.loc 18 = W1) (h21 : τ.loc 21 = j) (h22 : τ.loc 22 = t1)
    (h23 : τ.loc 23 = σ.mem (a0 + j)) (h24 : τ.loc 24 = σ.mem (a1 + t1)) (h25 : τ.loc 25 = c2)
    (hτm : τ.mem = σ.mem) (hτfr : ∀ x, ¬ ChkLoc x → τ.loc x = σ.loc x)
    (hτ10 : τ.loc 10 = σ.loc 10)
    (ht1 : (t1 : ℤ) = t - ys - j) (ht1W : (t1 : ℤ) ≤ W1)
    (hge0 : 0 ≤ σ.mem (a0 + j)) (hge1 : 0 ≤ σ.mem (a1 + t1))
    (hw : 2 ^ 20 * ((n : ℤ) + 1) ^ 4 + 4 * (lim.space : ℤ) ≤ lim.word)
    (hts : cb n K 7 + c2 + 1 < lim.space)
    (hW : 100 * B ≤ lim.word)
    (blc : |lc| ≤ 5 * B) (be0 : |σ.mem (a0 + j)| ≤ 2 * B) (be1 : |σ.mem (a1 + t1)| ≤ 2 * B)
    (q1 : |u0 - r0| ≤ B) (q2 : |W0 - j| ≤ B) (q3 : |u1 - r1| ≤ B) (q4 : |W1 - t1| ≤ B)
    (p1 : |(j : ℤ) * (u0 - r0)| ≤ B) (p2 : |(W0 - j) * r0| ≤ B) (p3 : |(t1 : ℤ) * (u1 - r1)| ≤ B)
    (p4 : |(W1 - t1) * r1| ≤ B) :
    Ends lim P d (.seq chkAcc chkSt) τ 120 (fun σ' => (∀ x, ¬ ChkLoc x → σ'.loc x = σ.loc x) ∧
      ((σ'.loc 10 = 1 ∧ ∃ t1 : ℕ, Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j t1 ∧
          σ'.mem = Function.update (Function.update σ.mem (cb n K 7 + c2) j)
            (cb n K 7 + c2 + 1) t1) ∨
       (σ'.loc 10 = σ.loc 10 ∧ σ'.mem = σ.mem ∧
          ∀ t1 : ℕ, ¬ Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j t1))) := by
  refine Ends.seqB (T₁ := 60) (by norm_num) (Ends.mono (acc_run lim P d τ B lc u0 r0 u1 r1 W0 W1 j t1
    (σ.mem (a0 + j)) (σ.mem (a1 + t1)) h9 h13 h14 h15 h16 h17 h18 h21 h22 h23 h24 hW blc be0 be1
    q1 q2 q3 q4 p1 p2 p3 p4) le_rfl ?_)
  rintro σ1 ⟨a26, am, afr⟩
  refine Ends.mono (st_run lim P d σ1 n K c2 j t1 z _
    (by rw [afr 0 (by norm_num) (by norm_num), h0]) (by rw [afr 1 (by norm_num) (by norm_num), h1])
    (by rw [afr 6 (by norm_num) (by norm_num), h6]) (by rw [afr 21 (by norm_num) (by norm_num), h21])
    (by rw [afr 22 (by norm_num) (by norm_num), h22]) (by rw [afr 25 (by norm_num) (by norm_num), h25])
    a26 hw hts) (by norm_num) ?_
  rintro σ2 ⟨sfr, hcase⟩
  have hfr : ∀ x, ¬ ChkLoc x → σ2.loc x = σ.loc x := by
    intro x hx
    have hx' := hx
    simp only [ChkLoc, not_or] at hx'
    rw [sfr x hx'.1 hx'.2.2.2.2.2.2, afr x hx'.2.2.2.2.1 hx'.2.2.2.2.2.1, hτfr x hx]
  rcases hcase with ⟨heq, h10, hm⟩ | ⟨hne, h10, hm⟩
  · refine ⟨hfr, Or.inl ⟨h10, t1, ⟨ht1, ht1W, hge0, hge1, heq⟩, ?_⟩⟩
    rw [hm, am, hτm]
  · refine ⟨hfr, Or.inr ⟨?_, by rw [hm, am, hτm], ?_⟩⟩
    · rw [h10, afr 10 (by norm_num) (by norm_num), hτ10]
    · rintro t1' ⟨e1', e2', e3', e4', e5'⟩
      have : t1' = t1 := by omega
      subst this
      exact hne e5'

set_option maxHeartbeats 1000000 in
theorem chk_run (lim : Limits) (P : Program) (d : ℕ) (σ : State) (n K : ℕ)
    (z t ys lc u0 r0 u1 r1 W0 W1 : ℤ) (a0 a1 j c2 : ℕ)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h6 : σ.loc 6 = z) (h7 : σ.loc 7 = t)
    (h8 : σ.loc 8 = ys) (h9 : σ.loc 9 = lc) (h13 : σ.loc 13 = u0)
    (h14 : σ.loc 14 = r0) (h15 : σ.loc 15 = u1) (h16 : σ.loc 16 = r1) (h17 : σ.loc 17 = W0)
    (h18 : σ.loc 18 = W1) (h19 : σ.loc 19 = a0) (h20 : σ.loc 20 = a1) (h21 : σ.loc 21 = j)
    (h25 : σ.loc 25 = c2)
    (hw : 2 ^ 20 * ((n : ℤ) + 1) ^ 4 + 4 * (lim.space : ℤ) ≤ lim.word)
    (bt : 0 ≤ t ∧ t ≤ n) (bys : 0 ≤ ys ∧ ys ≤ ((n : ℤ) + 1) ^ 2) (bj : (j : ℤ) ≤ W0)
    (bW0 : W0 ≤ n) (bW1 : 0 ≤ W1 ∧ W1 ≤ n) (blc : 0 ≤ lc ∧ lc ≤ 5 * ((n : ℤ) + 1) ^ 4)
    (bu0 : 0 ≤ u0 ∧ u0 ≤ ((n : ℤ) + 1) ^ 2) (br0 : 0 ≤ r0 ∧ r0 ≤ ((n : ℤ) + 1) ^ 2)
    (bu1 : 0 ≤ u1 ∧ u1 ≤ ((n : ℤ) + 1) ^ 2) (br1 : 0 ≤ r1 ∧ r1 ≤ ((n : ℤ) + 1) ^ 2)
    (ha0 : a0 + j < lim.space) (ha1 : ∀ t1 : ℕ, (t1 : ℤ) ≤ W1 → a1 + t1 < lim.space)
    (be0 : -1 ≤ σ.mem (a0 + j) ∧ σ.mem (a0 + j) ≤ ((n : ℤ) + 1) ^ 3)
    (be1 : ∀ t1 : ℕ, (t1 : ℤ) ≤ W1 → -1 ≤ σ.mem (a1 + t1) ∧ σ.mem (a1 + t1) ≤ ((n : ℤ) + 1) ^ 3)
    (hts : cb n K 7 + c2 + 1 < lim.space) :
    Ends lim P d chk σ 200 (fun σ' => (∀ x, ¬ ChkLoc x → σ'.loc x = σ.loc x) ∧
      ((σ'.loc 10 = 1 ∧ ∃ t1 : ℕ, Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j t1 ∧
          σ'.mem = Function.update (Function.update σ.mem (cb n K 7 + c2) j)
            (cb n K 7 + c2 + 1) t1) ∨
       (σ'.loc 10 = σ.loc 10 ∧ σ'.mem = σ.mem ∧
          ∀ t1 : ℕ, ¬ Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j t1))) := by
  obtain ⟨hN1, hN2, hN3⟩ := pow4_ge n
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hN4 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hw0 : (0 : ℤ) ≤ lim.word := by nlinarith
  have hspw : (lim.space : ℤ) ≤ lim.word := by nlinarith
  have hW4 : ((n : ℤ) + 1) ^ 4 * 1000 ≤ lim.word := by nlinarith

  have nochg : ∀ τ : State, (∀ x, ¬ ChkLoc x → τ.loc x = σ.loc x) → τ.loc 10 = σ.loc 10 →
      τ.mem = σ.mem → (∀ t1 : ℕ, ¬ Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j t1) →
      (∀ x, ¬ ChkLoc x → τ.loc x = σ.loc x) ∧
      ((τ.loc 10 = 1 ∧ ∃ t1 : ℕ, Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j t1 ∧
          τ.mem = Function.update (Function.update σ.mem (cb n K 7 + c2) j)
            (cb n K 7 + c2 + 1) t1) ∨
       (τ.loc 10 = σ.loc 10 ∧ τ.mem = σ.mem ∧
          ∀ t1 : ℕ, ¬ Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j t1)) :=
    fun τ h1 h2 h3 h4 => ⟨h1, Or.inr ⟨h2, h3, h4⟩⟩
  unfold chk
  set t1z : ℤ := t - ys - j with ht1z
  refine setV t1z (by simp [h7, h8, h21, abs_le]; constructorm* _ ∧ _ <;> nlinarith)
    (by simp [h7, h8, h21, ht1z]) (by simp) ?_
  refine Ends.iteL (by simp [hw0]) (by simp) ?_ ?_
  · intro hlt
    simp at hlt
    refine Ends.skip' (nochg _ (chk_frame fun x a1 a2 a3 a4 a5 a6 a7 => by simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7]) (by simp) (by simp) ?_)
    rintro t1 ⟨e1, -⟩; have : (0 : ℤ) ≤ t1 := by positivity
    omega
  intro hge
  simp at hge
  refine Ends.iteL (by simp) (by simp) ?_ ?_
  · intro hlt
    simp [h18] at hlt
    refine Ends.skip' (nochg _ (chk_frame fun x a1 a2 a3 a4 a5 a6 a7 => by simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7]) (by simp) (by simp) ?_)
    rintro t1 ⟨e1, e2, -⟩; omega
  intro hle
  simp [h18] at hle
  set t1 : ℕ := t1z.toNat with ht1
  have ht1e : (t1 : ℤ) = t1z := by omega
  have ht1W : (t1 : ℤ) ≤ W1 := by omega
  have ha1' := ha1 t1 ht1W
  obtain ⟨e1lo, e1hi⟩ := be1 t1 ht1W
  obtain ⟨e0lo, e0hi⟩ := be0
  refine setV ((a0 + j : ℕ) : ℤ) (by simp [h19, h21, abs_le]; constructor <;> omega)
    (by simp [h19, h21]) (by simp) ?_
  refine ldB (a0 + j) (by simp) ha0 (by simp) ?_
  refine setV ((a1 + t1 : ℕ) : ℤ) (by simp [h20, abs_le, ← ht1e]; constructor <;> omega)
    (by simp [h20, ← ht1e]) (by simp) ?_
  refine ldB (a1 + t1) (by simp) ha1' (by simp) ?_
  refine Ends.iteL (by simp [hw0]) (by simp) ?_ ?_
  · intro hlt
    simp at hlt
    refine Ends.skip' (nochg _ (chk_frame fun x a1 a2 a3 a4 a5 a6 a7 => by simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7]) (by simp) (by simp) ?_)
    rintro t1' ⟨-, -, e3, -⟩; omega
  intro hge0
  simp at hge0
  refine Ends.iteL (by simp [hw0]) (by simp) ?_ ?_
  · intro hlt
    simp at hlt
    refine Ends.skip' (nochg _ (chk_frame fun x a1 a2 a3 a4 a5 a6 a7 => by simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7]) (by simp) (by simp) ?_)
    rintro t1' ⟨e1, -, -, e4, -⟩
    have : t1' = t1 := by omega
    subst this; omega
  intro hge1
  simp at hge1
  have bt1 : (0 : ℤ) ≤ t1 ∧ (t1 : ℤ) ≤ n := ⟨by positivity, by omega⟩
  obtain ⟨blc0, blc1⟩ := blc
  obtain ⟨bu00, bu01⟩ := bu0
  obtain ⟨br00, br01⟩ := br0
  obtain ⟨bu10, bu11⟩ := bu1
  obtain ⟨br10, br11⟩ := br1
  set B : ℤ := ((n : ℤ) + 1) ^ 4 with hB
  have hNB3 : ((n : ℤ) + 1) ^ 3 ≤ B := hN3
  have hNB2 : ((n : ℤ) + 1) ^ 2 ≤ B := hN2
  have hNB1 : ((n : ℤ) + 1) ≤ B := hN1
  have mb : ∀ x y : ℤ, |x| ≤ (n : ℤ) + 1 → 0 ≤ y → y ≤ ((n : ℤ) + 1) ^ 2 → |x * y| ≤ B := by
    intro x y hx hy0 hy1
    rw [abs_mul]
    calc |x| * |y| ≤ ((n : ℤ) + 1) * ((n : ℤ) + 1) ^ 2 :=
          mul_le_mul hx (by rw [abs_of_nonneg hy0]; exact hy1) (abs_nonneg _) (by positivity)
      _ = ((n : ℤ) + 1) ^ 3 := by ring
      _ ≤ B := hNB3
  have mb' : ∀ x y : ℤ, |x| ≤ (n : ℤ) + 1 → |y| ≤ ((n : ℤ) + 1) ^ 2 → |x * y| ≤ B := by
    intro x y hx hy
    rw [abs_mul]
    calc |x| * |y| ≤ ((n : ℤ) + 1) * ((n : ℤ) + 1) ^ 2 :=
          mul_le_mul hx hy (abs_nonneg _) (by positivity)
      _ = ((n : ℤ) + 1) ^ 3 := by ring
      _ ≤ B := hNB3
  have hjb : |(j : ℤ)| ≤ (n : ℤ) + 1 := by rw [abs_le]; constructor <;> omega
  have ht1b : |(t1 : ℤ)| ≤ (n : ℤ) + 1 := by rw [abs_le]; constructor <;> omega
  have hW0j : |W0 - j| ≤ (n : ℤ) + 1 := by rw [abs_le]; constructor <;> omega
  have hW1t : |W1 - t1| ≤ (n : ℤ) + 1 := by rw [abs_le]; constructor <;> omega
  have hu0r : |u0 - r0| ≤ ((n : ℤ) + 1) ^ 2 := by rw [abs_le]; constructor <;> linarith
  have hu1r : |u1 - r1| ≤ ((n : ℤ) + 1) ^ 2 := by rw [abs_le]; constructor <;> linarith
  refine Ends.mono (tail_run lim P d σ _ n K c2 j t1 B z t ys lc u0 r0 u1 r1 W0 W1 a0 a1
    (by simp [h0]) (by simp [h1]) (by simp [h6]) (by simp [h9]) (by simp [h13]) (by simp [h14])
    (by simp [h15]) (by simp [h16]) (by simp [h17]) (by simp [h18]) (by simp [h21])
    (by simp [ht1e]) (by simp) (by simp) (by simp [h25]) (by simp)
    (chk_frame fun x a1 a2 a3 a4 a5 a6 a7 => by simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7])
    (by simp) (by omega) ht1W hge0 hge1 hw hts (by linarith)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
    (le_trans hu0r hNB2) (le_trans hW0j hNB1) (le_trans hu1r hNB2) (le_trans hW1t hNB1)
    (mb' _ _ hjb hu0r) (mb _ _ hW0j br00 br01) (mb' _ _ ht1b hu1r) (mb _ _ hW1t br10 br11))
    (by simp [Expr.cost, Cond.cost]) (fun _ h => h)

end IntervalMaxCutEPTAS.Impl.F6
end


