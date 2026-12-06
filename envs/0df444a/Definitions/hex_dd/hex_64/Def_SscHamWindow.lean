-- Prove2me | Definitions.hex_dd.hex_64.Def_SscHamWindow
-- name    : SscHamWindow
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:45:32.672948+00:00
-- url     : https://prove2.me/theorems/dd64cb52-1f54-5f9b-b65f-980ecaf8483a
-- title:
--   Integer budgets for the graph algorithm
-- statement:
--   Bound the number of sparse outputs, oracle bits, guesses at high-degree vertices and quota bits.

import Definitions.hex_b1.hex_2e.Def_SscTourLogRoom
import Definitions.hex_08.hex_a5.Def_SscHamOriginal

namespace Ssc.HamWindow

open CoverGrowth
abbrev P := CoverGuess.precision
abbrev width (n : ℕ) := HamStream.ell n * P n

theorem four {n : ℕ} (hn : 2≤n) (big : 4096≤H n) : 4≤P n := by
  have h := (precision hn).1
  have sq : H n^2=L n := Real.sq_sqrt (logNonneg hn)
  change L n≤(P n:ℝ) at h
  exact_mod_cast (show (4:ℝ)≤P n by nlinarith [mul_nonneg (show 0≤H n-4 by linarith) (show 0≤H n by linarith)])

theorem enough {n : ℕ} (hn : 2≤n) (big : 4096≤H n) : (P n)^2≤n := by
  have h := TourGeometry.room hn big
  have z := (groupBounds hn big).2.1
  have f := four hn big
  calc
    _ ≤ (4*P n)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (4*P n)^20 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := h.trans ((Nat.le_self_pow (by decide : 2≠0) _).trans z)

theorem product {n : ℕ} (hn : 2≤n) (big : 4096≤H n) :
    HamStream.ell n*(P n)^2≤n ∧ n≤2*(HamStream.ell n*(P n)^2) := by
  have cap := enough hn big
  have f := four hn big
  have two : 2≤(P n)^2 := (by decide : 2≤4^2).trans (Nat.pow_le_pow_left f _)
  have pos : 0<(P n)^2 := by omega
  have one : 1≤n/(P n)^2 := (Nat.one_le_div_iff pos).2 cap
  have eq : HamStream.ell n=n/(P n)^2 := by simp only [HamStream.ell,Nat.max_eq_right two,Nat.max_eq_right one,P]
  rw [eq]
  have low := Nat.div_mul_le_self n ((P n)^2)
  have rem := Nat.mod_lt n pos
  have sum := Nat.mod_add_div n ((P n)^2)
  rw [Nat.mul_comm ((P n)^2)] at sum
  have lower : (P n)^2≤n/(P n)^2*(P n)^2 := by simpa only [one_mul] using Nat.mul_le_mul_right ((P n)^2) one
  omega

theorem radix {n : ℕ} (hn : 2≤n) (big : 4096≤H n) : HamStream.radix n≤13*(P n)^2 := by
  let e := HamStream.ell n
  have pos : 0<e := HamStream.ellPos _
  have up := (product hn big).2
  have h : 6*n≤(12*(P n)^2)*e := (Nat.mul_le_mul_left 6 up).trans_eq (by dsimp only [e];ring)
  have div := Nat.div_le_div_right (c:=e) h
  rw [Nat.mul_div_cancel _ pos] at div
  have one : 0<(P n)^2 := Nat.pow_pos (by have := four hn big;omega)
  change 6*n/e+1≤_;omega

theorem arcs {n m : ℕ} (hn : 2≤n) (big : 4096≤H n) : 2*HamStream.ell n*HamStream.d n m≤338*n*(P n)^2 := by
  rw [HamStream.d,if_pos hn]
  calc
    _ ≤ 2*HamStream.ell n*(13*(P n)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (radix hn big) 2)
    _ = 338*(HamStream.ell n*(P n)^2)*(P n)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (product hn big).1)

theorem population {n m : ℕ} (hn : 2≤n) (big : 4096≤H n) :
    (HamStream.d n m)^(HamStream.ell n)≤2^(6*width n) := by
  have f := four hn big
  have r : HamStream.radix n≤2^(3*P n) := calc
    _ ≤ 13*(P n)^2 := radix hn big
    _ ≤ 2^4*(2^(P n))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 2)
    _ = 2^(4+P n*2) := by rw [pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [HamStream.d,if_pos hn]
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left r 2) _).trans_eq (by rw [←pow_mul,←pow_mul];congr 1;unfold width;ring)

theorem oracleBits (n : ℕ) : HamStream.costBits n (n*n) (HamStream.ell n)≤4*width n := by
  have nBound : n≤2^(P n) := (Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1<2) _)
  have small : Nat.clog 2 (n*n)≤2*P n := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
    ((Nat.mul_le_mul nBound nBound).trans_eq (by rw [two_mul,pow_add]))
  unfold HamStream.costBits width
  change 2*HamStream.ell n*P n+HamStream.ell n*Nat.clog 2 (n*n)≤_
  have := Nat.mul_le_mul_left (HamStream.ell n) small
  nlinarith only [this]

theorem heavyBits {n : ℕ} (E : Arcs n) (hn : 2≤n) (big : 4096≤H n) (sparse : E.card≤338*n*(P n)^2) :
    TourPlan.guessWidth (HamOriginal.env E)*P n≤338*n := by
  have pos : 0<P n := by have := four hn big;omega
  have delta : TourPlan.delta n=(P n)^4 := Nat.max_eq_right (Nat.pow_pos pos)
  have h := (TourTrim.heavyCost E (TourPlan.delta n)).trans sparse
  rw [show HamOriginal.env E=TourPlan.env n (TourReach.word E) from rfl,TourPlan.widthEq]
  apply Nat.le_of_mul_le_mul_right (c:=(P n)^2) _ (Nat.pow_pos pos)
  change (TourTrim.heavy E (TourPlan.delta n)).card*P n*P n*(P n)^2≤_
  calc
    _ = (TourTrim.heavy E (TourPlan.delta n)).card*TourPlan.delta n := by rw [delta];ring
    _ ≤ _ := h

theorem padded {n : ℕ} (hn : 2≤n) : n≤TourPlan.size n ∧ TourPlan.size n≤4*n :=
  ⟨(Nat.le_succ n).trans (TourPlan.sizeLow n),(TourPlan.sizeHigh n).trans (by omega)⟩

theorem quota {n : ℕ} (hn : 2≤n) (big : 4096≤H (TourPlan.size n)) : TourSearch.quotaBits n*P n≤4*n := by
  let N := TourPlan.size n
  let z := CoverParameters.groups N
  have nN : n≤N := (padded hn).1
  have pN : P n≤P N := Nat.clog_monotone 2 (Nat.add_le_add_right nN 1)
  have wide := TourGeometry.room (hn.trans nN) big
  have f := four (hn.trans nN) big
  have cube : (P N)^3≤z := (Nat.pow_le_pow_left (show P N≤4*P N by omega) 3).trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 3≤20)).trans wide)
  have z4 : 4≤z := (groupBounds (hn.trans nN) big).1
  have zpower : z^4≤2*(N+1) := (groupPowers N).1
  have zsmall : z^3≤N := by
    have zz := Nat.mul_le_mul_right (z^3) z4
    nlinarith only [zz,zpower]
  have h : TourPlan.height n+1=P n := by
    have := TourPlan.levelPos (n:=n) (by omega)
    change TourPlan.levels n-1+1=TourPlan.levels n;omega
  change ((TourPlan.height n+1)*z*z*P N)*P n≤_
  rw [h]
  calc
    _ ≤ P N*z*z*P N*P N := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ pN))) pN
    _ = (P N)^3*z^2 := by ring
    _ ≤ z*z^2 := Nat.mul_le_mul_right _ cube
    _ = z^3 := by ring
    _ ≤ _ := zsmall.trans (padded hn).2

end Ssc.HamWindow


