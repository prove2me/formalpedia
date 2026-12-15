-- Prove2me | Definitions.hex_2f.hex_c4.Def_YuQ9_E708
-- name    : YuQ9_E708
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T01:15:19.873837+00:00
-- url     : https://prove2.me/theorems/2fc4c9f0-7a84-5d41-b2ea-48370fd03129

import Definitions.hex_7b.hex_a3.Def_YuQ9_E707
import Definitions.hex_4a.hex_f4.Def_YuQ9_E706
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Poly3DExpandSound`: Soundness of Fast Kronecker `expandF2DHom`

Proves that the fast Kronecker-packed `expandF2DHom` in `Poly3DKernel` produces the exact same
2D polynomial coefficients as the reference list-Horner `expandF2DHomRef` for every `degLe2D F 8`
and `0 < T.den`, yielding `expandF2DHom_spec` with zero changes to downstream soundness modules.
-/

namespace YuQ9.Cert.Poly3D

private lemma nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b :=
  Nat.shiftLeft_eq a b

private lemma nat_shiftRight_eq (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

private lemma intShiftL_eq_mul_pow (z : ℤ) (k : ℕ) :
    intShiftL z k = z * (2 : ℤ) ^ k := by
  cases z with
  | ofNat n =>
    simp only [intShiftL, nat_shiftLeft_eq, Int.ofNat_eq_natCast]
    push_cast; rfl
  | negSucc n =>
    simp only [intShiftL, nat_shiftLeft_eq, nat_add_eq, Int.negOfNat_eq, Int.negSucc_eq,
      Int.ofNat_eq_natCast]
    push_cast; ring

private lemma mulLinKron_eq (W : ℕ) (x c0 cv cw : ℤ) :
    mulLinKron W (Nat.mul 9 W) x c0 cv cw =
      x * (c0 + cv * (2 : ℤ) ^ W + cw * (2 : ℤ) ^ (9 * W)) := by
  unfold mulLinKron
  simp only [int_add_eq, int_mul_eq, nat_mul_eq, intShiftL_eq_mul_pow]
  ring

/-! ### Exact `ℤ` Evaluation of Dense 1D & 2D Polynomials -/

private def evalPoly1DInt : Poly1DInt → ℤ → ℤ
  | [], _     => 0
  | a :: p, x => a + x * evalPoly1DInt p x

private def evalPoly2DInt : Poly2DInt → ℤ → ℤ → ℤ
  | [], _, _      => 0
  | r :: rs, x, y => evalPoly1DInt r x + y * evalPoly2DInt rs x y

private lemma evalPoly1DInt_add1D : ∀ (p q : Poly1DInt) (x : ℤ),
    evalPoly1DInt (add1D p q) x = evalPoly1DInt p x + evalPoly1DInt q x
  | [], q, x => by simp [add1D, evalPoly1DInt]
  | a :: p, [], x => by simp [add1D, evalPoly1DInt]
  | a :: p, b :: q, x => by
    simp only [add1D, evalPoly1DInt, int_add_eq, evalPoly1DInt_add1D p q x]; ring

private lemma evalPoly1DInt_scale1D (c : ℤ) : ∀ (p : Poly1DInt) (x : ℤ),
    evalPoly1DInt (scale1D c p) x = c * evalPoly1DInt p x
  | [], x => by simp [scale1D, evalPoly1DInt]
  | a :: p, x => by
    simp only [scale1D, evalPoly1DInt, int_mul_eq, evalPoly1DInt_scale1D c p x]; ring

private lemma evalPoly1DInt_mulLin1D (p : Poly1DInt) (c0 c1 x : ℤ) :
    evalPoly1DInt (mulLin1D p c0 c1) x = evalPoly1DInt p x * (c0 + c1 * x) := by
  simp only [mulLin1D, evalPoly1DInt_add1D, evalPoly1DInt, evalPoly1DInt_scale1D]; ring

private lemma evalPoly1DInt_addConst1D (p : Poly1DInt) (c x : ℤ) :
    evalPoly1DInt (addConst1D p c) x = evalPoly1DInt p x + c := by
  cases p with
  | nil => simp [addConst1D, evalPoly1DInt]
  | cons a r => simp only [addConst1D, evalPoly1DInt, int_add_eq]; ring

private lemma evalPoly2DInt_add2D : ∀ (P Q : Poly2DInt) (x y : ℤ),
    evalPoly2DInt (add2D P Q) x y = evalPoly2DInt P x y + evalPoly2DInt Q x y
  | [], Q, x, y => by simp [add2D, evalPoly2DInt]
  | r :: P, [], x, y => by simp [add2D, evalPoly2DInt]
  | r1 :: P, r2 :: Q, x, y => by
    simp only [add2D, evalPoly2DInt, evalPoly1DInt_add1D, evalPoly2DInt_add2D P Q x y]; ring

private lemma evalPoly2DInt_addConst2D (P : Poly2DInt) (c x y : ℤ) :
    evalPoly2DInt (addConst2D P c) x y = evalPoly2DInt P x y + c := by
  cases P with
  | nil => simp [addConst2D, evalPoly2DInt, evalPoly1DInt]
  | cons r rs => simp only [addConst2D, evalPoly2DInt, evalPoly1DInt_addConst1D]; ring

private lemma evalPoly2DInt_mulLin2D (P : Poly2DInt) (c0 cv cw x y : ℤ) :
    evalPoly2DInt (mulLin2D P c0 cv cw) x y = evalPoly2DInt P x y * (c0 + cv * x + cw * y) := by
  have hgo : ∀ (Q : Poly2DInt) (prev : Poly1DInt),
      evalPoly2DInt (mulLin2D.go c0 cv cw Q prev) x y =
        evalPoly2DInt Q x y * (c0 + cv * x + cw * y) + cw * evalPoly1DInt prev x := by
    intro Q; induction Q with
    | nil =>
      intro prev; cases prev with
      | nil => simp [mulLin2D.go, evalPoly2DInt, evalPoly1DInt]
      | cons a r => simp only [mulLin2D.go, evalPoly2DInt, evalPoly1DInt_scale1D]; ring
    | cons r rs ih =>
      intro prev
      simp only [mulLin2D.go, evalPoly2DInt, evalPoly1DInt_add1D, evalPoly1DInt_mulLin1D,
        evalPoly1DInt_scale1D, ih r]
      ring
  simpa [mulLin2D, evalPoly1DInt] using hgo P []

private lemma evalPoly1DInt_eq_sum {p : Poly1DInt} {d : ℕ} (hd : degLe1D p d) (x : ℤ) :
    evalPoly1DInt p x = ∑ k ∈ Finset.range (d + 1), get1D p k * x ^ k := by
  induction p generalizing d with
  | nil => simp [evalPoly1DInt, get1D]
  | cons a r ih =>
    cases d with
    | zero =>
      have hr0 : evalPoly1DInt r x = 0 := by
        have hzero : ∀ (q : Poly1DInt), (∀ k, get1D q k = 0) → evalPoly1DInt q x = 0 := by
          intro q; induction q with
          | nil => intro _; rfl
          | cons b q' ihq =>
            intro h; have hb : b = 0 := h 0
            simp [evalPoly1DInt, hb, ihq (fun k => h (k + 1))]
        exact hzero r fun k => hd (k + 1) (by omega)
      simp [evalPoly1DInt, get1D, hr0]
    | succ d' =>
      have hdr : degLe1D r d' := fun k hk => hd (k + 1) (by omega)
      rw [evalPoly1DInt, ih hdr]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [get1D, pow_zero, mul_one, pow_succ, Finset.mul_sum]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun k _ => by ring

private lemma evalPoly2DInt_eq_sum {P : Poly2DInt} (hP : degLe2D P 8) (W : ℕ) :
    evalPoly2DInt P ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) =
      ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9,
        get2D P i j * (2 : ℤ) ^ (W * (i + 9 * j)) := by
  have hrow_sum : ∀ (Q : Poly2DInt) (d : ℕ), degLe2D Q d →
      evalPoly2DInt Q ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) =
        ∑ j ∈ Finset.range (d + 1),
          evalPoly1DInt (match listGet? Q j with | none => [] | some r => r) ((2 : ℤ) ^ W) *
            ((2 : ℤ) ^ (9 * W)) ^ j := by
    intro Q; induction Q with
    | nil => intro d _; simp [evalPoly2DInt, listGet?, evalPoly1DInt]
    | cons r rs ih =>
      intro d hd; cases d with
      | zero =>
        have hrs0 : evalPoly2DInt rs ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) = 0 := by
          have hz : ∀ (Q' : Poly2DInt), (∀ i j, get2D Q' i j = 0) →
              evalPoly2DInt Q' ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) = 0 := by
            intro Q'; induction Q' with
            | nil => intro _; rfl
            | cons r' rs' ihq =>
              intro h
              have hr'0 : evalPoly1DInt r' ((2 : ℤ) ^ W) = 0 := by
                have h1 : ∀ (l : Poly1DInt), (∀ k, get1D l k = 0) →
                    evalPoly1DInt l ((2 : ℤ) ^ W) = 0 := by
                  intro l; induction l with
                  | nil => intro _; rfl
                  | cons c l' ihl =>
                    intro hl; have hc0 : c = 0 := hl 0
                    simp [evalPoly1DInt, hc0, ihl (fun k => hl (k + 1))]
                exact h1 r' fun k => h k 0
              simp [evalPoly2DInt, hr'0, ihq (fun i j => h i (j + 1))]
          exact hz rs fun i j => hd i (j + 1) (by omega)
        simp [evalPoly2DInt, listGet?, hrs0]
      | succ d' =>
        have hdrs : degLe2D rs d' := fun i j h => hd i (j + 1) (by omega)
        rw [evalPoly2DInt, ih d' hdrs]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [listGet?, pow_zero, mul_one, pow_succ, Finset.mul_sum]
        rw [add_comm]; congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrow_sum P 8 hP]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hd1 : degLe1D (match listGet? P j with | none => [] | some r => r) 8 := by
    intro i hi; have := hP i j (by omega)
    unfold get2D at this
    cases hg : listGet? P j with
    | none => rfl
    | some r => rw [hg] at this; exact this
  rw [evalPoly1DInt_eq_sum hd1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : get1D (match listGet? P j with | none => [] | some r => r) i = get2D P i j := by
    unfold get2D; cases listGet? P j <;> rfl
  rw [hget, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2; ring

/-! ### Kronecker Homomorphism for `expandRowKron` & `expandF2DHom.go` -/

private lemma expandRowKron_eq (W : ℕ) (row : Poly1DInt) (a0 da1 da2 : ℤ) (denV deg : ℕ) :
    expandRowKron W (Nat.mul 9 W) row a0 da1 da2 denV deg =
      evalPoly2DInt (expandRow2DHom row a0 da1 da2 denV deg) ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
  have hgo : ∀ (k : ℕ) (accK : ℤ) (acc : Poly2DInt) (dPow : ℤ),
      accK = evalPoly2DInt acc ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) →
      expandRowKron.go W (Nat.mul 9 W) row a0 da1 da2 (Int.ofNat denV) k accK dPow =
        evalPoly2DInt (expandRow2DHom.go row a0 da1 da2 (Int.ofNat denV) k acc dPow)
          ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
    intro k; induction k with
    | zero => intro accK acc dPow h; simpa [expandRowKron.go, expandRow2DHom.go] using h
    | succ k ih =>
      intro accK acc dPow h
      unfold expandRowKron.go expandRow2DHom.go
      dsimp only
      refine ih _ _ _ ?_
      have hstepK :
          (if intIsZero accK = true then
            if intIsZero (get1D row k) = true then 0 else Int.mul (get1D row k) dPow
           else Int.add (mulLinKron W (Nat.mul 9 W) accK a0 da1 da2) (Int.mul (get1D row k) dPow)) =
          accK * (a0 + da1 * (2 : ℤ) ^ W + da2 * (2 : ℤ) ^ (9 * W)) + get1D row k * dPow := by
        by_cases h0 : intIsZero accK = true
        · rw [if_pos h0, (intIsZero_iff _).mp h0, zero_mul, zero_add]
          by_cases hc : intIsZero (get1D row k) = true
          · rw [if_pos hc, (intIsZero_iff _).mp hc, zero_mul]
          · rw [if_neg hc, int_mul_eq]
        · rw [if_neg h0, int_add_eq, int_mul_eq, mulLinKron_eq]
      rw [hstepK, h]
      cases acc with
      | nil =>
        simp only [evalPoly2DInt, zero_mul, zero_add]
        by_cases hc : intIsZero (get1D row k) = true
        · rw [if_pos hc, (intIsZero_iff _).mp hc, zero_mul]; rfl
        · rw [if_neg hc]; simp [evalPoly2DInt, evalPoly1DInt]
      | cons r rs =>
        rw [evalPoly2DInt_addConst2D, evalPoly2DInt_mulLin2D, int_mul_eq]
  unfold expandRowKron expandRow2DHom
  dsimp only
  refine hgo deg _ _ _ ?_
  by_cases hc : intIsZero (get1D row deg) = true
  · rw [if_pos hc, (intIsZero_iff _).mp hc]; rfl
  · rw [if_neg hc]; simp [evalPoly2DInt, evalPoly1DInt]

private lemma expandF2DHom_go_eq (F : Poly2DInt) (T : TriI) (W : ℕ) :
    ∀ (q : ℕ) (accK : ℤ) (acc : Poly2DInt),
      accK = evalPoly2DInt acc ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) →
      expandF2DHom.go F T (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0)
          (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0) W (Nat.mul 9 W) q accK =
        evalPoly2DInt (expandF2DHomRef.go F T (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0)
          (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0) q acc) ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
  intro q; induction q with
  | zero => intro accK acc h; simpa [expandF2DHom.go, expandF2DHomRef.go] using h
  | succ q ih =>
    intro accK acc h
    unfold expandF2DHom.go expandF2DHomRef.go
    dsimp only
    refine ih _ _ ?_
    cases hfg : listGet? F q with
    | none =>
      have hQq := expandRowKron_eq W [] T.a0 (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0) T.den (Nat.sub 8 q)
      by_cases h0 : intIsZero accK = true
      · rw [if_pos h0, hQq]
        have hz : accK = 0 := (intIsZero_iff _).mp h0
        rw [hz] at h
        cases acc with
        | nil => rfl
        | cons r rs => rw [evalPoly2DInt_add2D, evalPoly2DInt_mulLin2D, ← h, zero_mul, zero_add]
      · rw [if_neg h0, int_add_eq, mulLinKron_eq, hQq, h]
        cases acc with
        | nil => simp [evalPoly2DInt]
        | cons r rs => rw [evalPoly2DInt_add2D, evalPoly2DInt_mulLin2D]
    | some row =>
      have hQq := expandRowKron_eq W row T.a0 (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0) T.den (Nat.sub 8 q)
      by_cases h0 : intIsZero accK = true
      · rw [if_pos h0, hQq]
        have hz : accK = 0 := (intIsZero_iff _).mp h0
        rw [hz] at h
        cases acc with
        | nil => rfl
        | cons r rs => rw [evalPoly2DInt_add2D, evalPoly2DInt_mulLin2D, ← h, zero_mul, zero_add]
      · rw [if_neg h0, int_add_eq, mulLinKron_eq, hQq, h]
        cases acc with
        | nil => simp [evalPoly2DInt]
        | cons r rs => rw [evalPoly2DInt_add2D, evalPoly2DInt_mulLin2D]

/-! ### `l1Poly2D` Bound on `expandF2DHomRef F T` -/

private lemma l1Row_add1D : ∀ (p q : Poly1DInt), l1Row (add1D p q) ≤ l1Row p + l1Row q
  | [], q => by simp [add1D, l1Row]
  | a :: p, [] => by simp [add1D, l1Row]
  | a :: p, b :: q => by
    simp only [add1D, l1Row, nat_add_eq, int_add_eq]
    have h1 := Int.natAbs_add_le a b
    have h2 := l1Row_add1D p q
    omega

private lemma l1Row_scale1D (c : ℤ) : ∀ (p : Poly1DInt), l1Row (scale1D c p) = c.natAbs * l1Row p
  | [] => by simp [scale1D, l1Row]
  | a :: p => by
    simp only [scale1D, l1Row, nat_add_eq, int_mul_eq, Int.natAbs_mul, l1Row_scale1D c p]
    ring

private lemma l1Row_mulLin1D (p : Poly1DInt) (c0 cv : ℤ) :
    l1Row (mulLin1D p c0 cv) ≤ (c0.natAbs + cv.natAbs) * l1Row p := by
  unfold mulLin1D
  calc l1Row (add1D (scale1D c0 p) (0 :: scale1D cv p))
      ≤ l1Row (scale1D c0 p) + l1Row (0 :: scale1D cv p) := l1Row_add1D _ _
    _ = c0.natAbs * l1Row p + cv.natAbs * l1Row p := by
        simp [l1Row, l1Row_scale1D]
    _ = (c0.natAbs + cv.natAbs) * l1Row p := by ring

private lemma l1Row_addConst1D (p : Poly1DInt) (c : ℤ) :
    l1Row (addConst1D p c) ≤ l1Row p + c.natAbs := by
  cases p with
  | nil => simp [addConst1D, l1Row]
  | cons a r =>
    simp only [addConst1D, l1Row, nat_add_eq, int_add_eq]
    have := Int.natAbs_add_le a c; omega

private lemma l1Poly2D_add2D : ∀ (P Q : Poly2DInt), l1Poly2D (add2D P Q) ≤ l1Poly2D P + l1Poly2D Q
  | [], Q => by simp [add2D, l1Poly2D]
  | r :: P, [] => by simp [add2D, l1Poly2D]
  | r1 :: P, r2 :: Q => by
    simp only [add2D, l1Poly2D, nat_add_eq]
    have h1 := l1Row_add1D r1 r2
    have h2 := l1Poly2D_add2D P Q
    omega

private lemma l1Poly2D_addConst2D (P : Poly2DInt) (c : ℤ) :
    l1Poly2D (addConst2D P c) ≤ l1Poly2D P + c.natAbs := by
  cases P with
  | nil => simp [addConst2D, l1Poly2D, l1Row]
  | cons r rs =>
    simp only [addConst2D, l1Poly2D, nat_add_eq]
    have := l1Row_addConst1D r c; omega

private lemma l1Poly2D_mulLin2D (P : Poly2DInt) (c0 cv cw : ℤ) :
    l1Poly2D (mulLin2D P c0 cv cw) ≤ (c0.natAbs + cv.natAbs + cw.natAbs) * l1Poly2D P := by
  have hgo : ∀ (Q : Poly2DInt) (prev : Poly1DInt),
      l1Poly2D (mulLin2D.go c0 cv cw Q prev) ≤
        (c0.natAbs + cv.natAbs + cw.natAbs) * l1Poly2D Q + cw.natAbs * l1Row prev := by
    intro Q; induction Q with
    | nil =>
      intro prev; cases prev with
      | nil => simp [mulLin2D.go, l1Poly2D, l1Row]
      | cons a r => simp [mulLin2D.go, l1Poly2D, l1Row_scale1D]
    | cons r rs ih =>
      intro prev
      simp only [mulLin2D.go, l1Poly2D, nat_add_eq]
      have hcur : l1Row (add1D (mulLin1D r c0 cv) (scale1D cw prev)) ≤
          (c0.natAbs + cv.natAbs) * l1Row r + cw.natAbs * l1Row prev := by
        calc l1Row (add1D (mulLin1D r c0 cv) (scale1D cw prev))
            ≤ l1Row (mulLin1D r c0 cv) + l1Row (scale1D cw prev) := l1Row_add1D _ _
          _ ≤ (c0.natAbs + cv.natAbs) * l1Row r + cw.natAbs * l1Row prev := by
              rw [l1Row_scale1D]; exact Nat.add_le_add_right (l1Row_mulLin1D r c0 cv) _
      have htail := ih r
      calc l1Row (add1D (mulLin1D r c0 cv) (scale1D cw prev)) + l1Poly2D (mulLin2D.go c0 cv cw rs r)
          ≤ ((c0.natAbs + cv.natAbs) * l1Row r + cw.natAbs * l1Row prev) +
            ((c0.natAbs + cv.natAbs + cw.natAbs) * l1Poly2D rs + cw.natAbs * l1Row r) :=
            Nat.add_le_add hcur htail
        _ = (c0.natAbs + cv.natAbs + cw.natAbs) * (l1Row r + l1Poly2D rs) + cw.natAbs * l1Row prev := by
            ring
  simpa [mulLin2D, l1Row] using hgo P []

private lemma sum_natAbs_get1D_le_l1Row : ∀ (r : Poly1DInt) (n : ℕ),
    ∑ k ∈ Finset.range n, (get1D r k).natAbs ≤ l1Row r
  | [], n => by simp [get1D, l1Row]
  | a :: r, 0 => by simp
  | a :: r, n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [get1D, l1Row, nat_add_eq]
    have := sum_natAbs_get1D_le_l1Row r n
    omega

private lemma sum_l1Row_listGet_le_l1Poly2D : ∀ (F : Poly2DInt) (n : ℕ),
    ∑ q ∈ Finset.range n, l1Row (match listGet? F q with | none => [] | some r => r) ≤ l1Poly2D F
  | [], n => by simp [listGet?, l1Row, l1Poly2D]
  | r :: rs, 0 => by simp
  | r :: rs, n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [listGet?, l1Poly2D, nat_add_eq]
    have := sum_l1Row_listGet_le_l1Poly2D rs n
    omega

private lemma natAbs_get1D_le_l1Row : ∀ (r : Poly1DInt) (i : ℕ), (get1D r i).natAbs ≤ l1Row r
  | [], _ => by simp [get1D, l1Row]
  | a :: r, 0 => by simp [get1D, l1Row]
  | a :: r, i + 1 => by
    simp only [get1D, l1Row, nat_add_eq]
    exact le_trans (natAbs_get1D_le_l1Row r i) (Nat.le_add_left _ _)

private lemma natAbs_get2D_le_l1Poly2D : ∀ (P : Poly2DInt) (i j : ℕ), (get2D P i j).natAbs ≤ l1Poly2D P
  | [], _, _ => by simp [get2D, listGet?, l1Poly2D]
  | r :: rs, i, 0 => by
    simp only [get2D, listGet?, l1Poly2D, nat_add_eq]
    exact le_trans (natAbs_get1D_le_l1Row r i) (Nat.le_add_right _ _)
  | r :: rs, i, j + 1 => by
    simp only [get2D, listGet?, l1Poly2D, nat_add_eq]
    exact le_trans (natAbs_get2D_le_l1Poly2D rs i j) (Nat.le_add_left _ _)

private lemma l1Poly2D_expandRow2DHom (row : Poly1DInt) (a0 da1 da2 : ℤ) (denV deg M : ℕ)
    (hA : a0.natAbs + da1.natAbs + da2.natAbs ≤ M) (hD : denV ≤ M) :
    l1Poly2D (expandRow2DHom row a0 da1 da2 denV deg) ≤ l1Row row * M ^ deg := by
  have hgo : ∀ (k : ℕ) (acc : Poly2DInt) (dPow : ℤ) (m : ℕ),
      dPow.natAbs ≤ M ^ m →
      l1Poly2D (expandRow2DHom.go row a0 da1 da2 (Int.ofNat denV) k acc dPow) ≤
        l1Poly2D acc * M ^ k +
        (∑ j ∈ Finset.range k, (get1D row j).natAbs) * M ^ (m + k - 1) := by
    intro k; induction k with
    | zero => intro acc dPow m _; simp [expandRow2DHom.go]
    | succ k ih =>
      intro acc dPow m hm
      unfold expandRow2DHom.go
      dsimp only
      have hdPow' : (Int.mul dPow (Int.ofNat denV)).natAbs ≤ M ^ (m + 1) := by
        rw [int_mul_eq, Int.natAbs_mul, pow_succ]
        exact Nat.mul_le_mul hm hD
      have hacc' : l1Poly2D (match acc with
            | [] => if intIsZero (get1D row k) = true then [] else [[Int.mul (get1D row k) dPow]]
            | _ => addConst2D (mulLin2D acc a0 da1 da2) (Int.mul (get1D row k) dPow)) ≤
          l1Poly2D acc * M + (get1D row k).natAbs * M ^ m := by
        cases acc with
        | nil =>
          simp only [l1Poly2D, zero_mul, zero_add]
          split_ifs
          · simp [l1Poly2D]
          · simp only [l1Poly2D, l1Row, nat_add_eq, add_zero, int_mul_eq, Int.natAbs_mul]
            exact Nat.mul_le_mul_left _ hm
        | cons r rs =>
          calc l1Poly2D (addConst2D (mulLin2D (r :: rs) a0 da1 da2) (Int.mul (get1D row k) dPow))
              ≤ l1Poly2D (mulLin2D (r :: rs) a0 da1 da2) + (Int.mul (get1D row k) dPow).natAbs :=
                l1Poly2D_addConst2D _ _
            _ ≤ (a0.natAbs + da1.natAbs + da2.natAbs) * l1Poly2D (r :: rs) +
                (get1D row k).natAbs * M ^ m := by
                refine Nat.add_le_add (l1Poly2D_mulLin2D _ _ _ _) ?_
                rw [int_mul_eq, Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hm
            _ ≤ l1Poly2D (r :: rs) * M + (get1D row k).natAbs * M ^ m := by
                rw [mul_comm (l1Poly2D _)]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) _
      refine le_trans (ih _ _ (m + 1) hdPow') ?_
      have h1 := Nat.mul_le_mul_right (M ^ k) hacc'
      rw [add_mul, mul_assoc, ← pow_succ', mul_assoc, ← pow_add] at h1
      refine le_trans (Nat.add_le_add_right h1 _) ?_
      rw [show m + 1 + k - 1 = m + k by omega, show m + (k + 1) - 1 = m + k by omega,
        Finset.sum_range_succ, add_mul, add_assoc]
      exact Nat.add_le_add_left (le_of_eq (add_comm _ _)) _
  unfold expandRow2DHom
  dsimp only
  have h1 : (Int.ofNat denV).natAbs ≤ M ^ 1 := by simp [hD]
  refine le_trans (hgo deg _ _ 1 h1) ?_
  have hinit : l1Poly2D (if intIsZero (get1D row deg) = true then [] else [[get1D row deg]]) ≤
      (get1D row deg).natAbs := by
    split_ifs <;> simp [l1Poly2D, l1Row]
  have hsum : l1Poly2D (if intIsZero (get1D row deg) = true then [] else [[get1D row deg]]) * M ^ deg +
      (∑ j ∈ Finset.range deg, (get1D row j).natAbs) * M ^ (1 + deg - 1) ≤
      (∑ j ∈ Finset.range (deg + 1), (get1D row j).natAbs) * M ^ deg := by
    rw [show 1 + deg - 1 = deg by omega, Finset.sum_range_succ, add_mul, add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hinit) _
  exact le_trans hsum (Nat.mul_le_mul_right _ (sum_natAbs_get1D_le_l1Row row (deg + 1)))

private lemma l1Poly2D_expandF2DHomRef (F : Poly2DInt) (T : TriI) :
    let da1 := Int.sub T.a1 T.a0
    let da2 := Int.sub T.a2 T.a0
    let db1 := Int.sub T.b1 T.b0
    let db2 := Int.sub T.b2 T.b0
    let mA := Nat.add (Nat.add (Int.natAbs T.a0) (Int.natAbs da1)) (Int.natAbs da2)
    let mB := Nat.add (Nat.add (Int.natAbs T.b0) (Int.natAbs db1)) (Int.natAbs db2)
    let mMax := Nat.max (Nat.max mA mB) T.den
    l1Poly2D (expandF2DHomRef F T) ≤ l1Poly2D F * mMax ^ 8 := by
  dsimp only
  set da1 := Int.sub T.a1 T.a0
  set da2 := Int.sub T.a2 T.a0
  set db1 := Int.sub T.b1 T.b0
  set db2 := Int.sub T.b2 T.b0
  set mA := Nat.add (Nat.add (Int.natAbs T.a0) (Int.natAbs da1)) (Int.natAbs da2)
  set mB := Nat.add (Nat.add (Int.natAbs T.b0) (Int.natAbs db1)) (Int.natAbs db2)
  set mMax := Nat.max (Nat.max mA mB) T.den
  have hA : T.a0.natAbs + da1.natAbs + da2.natAbs ≤ mMax := by
    change mA ≤ mMax; exact le_trans (Nat.le_max_left mA mB) (Nat.le_max_left _ _)
  have hB : T.b0.natAbs + db1.natAbs + db2.natAbs ≤ mMax := by
    change mB ≤ mMax; exact le_trans (Nat.le_max_right mA mB) (Nat.le_max_left _ _)
  have hD : T.den ≤ mMax := Nat.le_max_right _ _
  have hgo : ∀ (q : ℕ) (hq : q ≤ 8) (acc : Poly2DInt),
      l1Poly2D (expandF2DHomRef.go F T da1 da2 db1 db2 q acc) ≤
        l1Poly2D acc * mMax ^ q +
        (∑ j ∈ Finset.range q, l1Row (match listGet? F j with | none => [] | some r => r)) * mMax ^ 8 := by
    intro q; induction q with
    | zero => intro _ acc; simp [expandF2DHomRef.go]
    | succ q ih =>
      intro hq acc
      unfold expandF2DHomRef.go; dsimp only
      set row := match listGet? F q with | none => [] | some r => r
      have hQq := l1Poly2D_expandRow2DHom row T.a0 da1 da2 T.den (8 - q) mMax hA hD
      have hacc' : l1Poly2D (match acc with
            | [] => expandRow2DHom row T.a0 da1 da2 T.den (Nat.sub 8 q)
            | _ => add2D (mulLin2D acc T.b0 db1 db2)
                (expandRow2DHom row T.a0 da1 da2 T.den (Nat.sub 8 q))) ≤
          l1Poly2D acc * mMax + l1Row row * mMax ^ (8 - q) := by
        cases acc with
        | nil => simpa [l1Poly2D] using hQq
        | cons r rs =>
          calc l1Poly2D (add2D (mulLin2D (r :: rs) T.b0 db1 db2) _)
              ≤ l1Poly2D (mulLin2D (r :: rs) T.b0 db1 db2) + l1Poly2D (expandRow2DHom _ _ _ _ _ _) :=
                l1Poly2D_add2D _ _
            _ ≤ (T.b0.natAbs + db1.natAbs + db2.natAbs) * l1Poly2D (r :: rs) +
                l1Row row * mMax ^ (8 - q) := Nat.add_le_add (l1Poly2D_mulLin2D _ _ _ _) hQq
            _ ≤ l1Poly2D (r :: rs) * mMax + l1Row row * mMax ^ (8 - q) := by
                rw [mul_comm (l1Poly2D _)]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hB) _
      refine le_trans (ih (by omega) _) ?_
      have h1 := Nat.mul_le_mul_right (mMax ^ q) hacc'
      rw [add_mul, mul_assoc, ← pow_succ', mul_assoc, ← pow_add,
        show 8 - q + q = 8 by omega] at h1
      refine le_trans (Nat.add_le_add_right h1 _) ?_
      rw [Finset.sum_range_succ, add_mul, add_assoc]
      exact Nat.add_le_add_left (le_of_eq (add_comm _ _)) _
  unfold expandF2DHomRef; dsimp only
  refine le_trans (hgo 8 (le_refl 8) _) ?_
  set row8 := match listGet? F 8 with | none => [] | some r => r
  have hinit : l1Poly2D (if intIsZero (get1D row8 0) = true then [] else [[get1D row8 0]]) ≤
      l1Row row8 := by
    split_ifs
    · simp [l1Poly2D]
    · simp only [l1Poly2D, l1Row, nat_add_eq, add_zero]; exact natAbs_get1D_le_l1Row row8 0
  calc _ ≤ l1Row row8 * mMax ^ 8 +
          (∑ j ∈ Finset.range 8, l1Row (match listGet? F j with | none => [] | some r => r)) * mMax ^ 8 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hinit) _
    _ = (∑ j ∈ Finset.range 9, l1Row (match listGet? F j with | none => [] | some r => r)) * mMax ^ 8 := by
        conv_rhs => rw [Finset.sum_range_succ, add_mul, add_comm]
    _ ≤ l1Poly2D F * mMax ^ 8 :=
        Nat.mul_le_mul_right _ (sum_l1Row_listGet_le_l1Poly2D F 9)

/-! ### Base-`2^K` Packing & Binary-Tree Unpacking Soundness -/

private lemma mkOne81_eq (W : ℕ) : mkOne81 W = ∑ k ∈ Finset.range 81, 2 ^ (W * k) := by
  have hstep : ∀ (a b : ℕ),
      (∑ k ∈ Finset.range a, 2 ^ (W * k)) +
        Nat.shiftLeft (∑ k ∈ Finset.range b, 2 ^ (W * k)) (W * a) =
      ∑ k ∈ Finset.range (a + b), 2 ^ (W * k) := by
    intro a b
    rw [Finset.sum_range_add, nat_shiftLeft_eq, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_add]; congr 1; ring
  unfold mkOne81
  simp only [nat_add_eq, nat_mul_eq]
  have ho2 : 1 + Nat.shiftLeft 1 W = ∑ k ∈ Finset.range 2, 2 ^ (W * k) := by
    have := hstep 1 1; rw [mul_one] at this; simpa using this
  have ho4 : (1 + Nat.shiftLeft 1 W) + Nat.shiftLeft (1 + Nat.shiftLeft 1 W) (W + W) =
      ∑ k ∈ Finset.range 4, 2 ^ (W * k) := by
    rw [ho2, show W + W = W * 2 by ring]; exact hstep 2 2
  set o4 := (1 + Nat.shiftLeft 1 W) + Nat.shiftLeft (1 + Nat.shiftLeft 1 W) (W + W)
  have ho8 : o4 + Nat.shiftLeft o4 (W + W + (W + W)) = ∑ k ∈ Finset.range 8, 2 ^ (W * k) := by
    rw [ho4, show W + W + (W + W) = W * 4 by ring]; exact hstep 4 4
  set o8 := o4 + Nat.shiftLeft o4 (W + W + (W + W))
  have ho9 : 1 + Nat.shiftLeft o8 W = ∑ k ∈ Finset.range 9, 2 ^ (W * k) := by
    rw [ho8]; have := hstep 1 8; rw [mul_one] at this; simpa using this
  set o9 := 1 + Nat.shiftLeft o8 W
  have ho18 : o9 + Nat.shiftLeft o9 (9 * W) = ∑ k ∈ Finset.range 18, 2 ^ (W * k) := by
    rw [ho9, show 9 * W = W * 9 by ring]; exact hstep 9 9
  set o18 := o9 + Nat.shiftLeft o9 (9 * W)
  have ho36 : o18 + Nat.shiftLeft o18 (9 * W + 9 * W) = ∑ k ∈ Finset.range 36, 2 ^ (W * k) := by
    rw [ho18, show 9 * W + 9 * W = W * 18 by ring]; exact hstep 18 18
  set o36 := o18 + Nat.shiftLeft o18 (9 * W + 9 * W)
  have ho72 : o36 + Nat.shiftLeft o36 (9 * W + 9 * W + (9 * W + 9 * W)) =
      ∑ k ∈ Finset.range 72, 2 ^ (W * k) := by
    rw [ho36, show 9 * W + 9 * W + (9 * W + 9 * W) = W * 36 by ring]; exact hstep 36 36
  set o72 := o36 + Nat.shiftLeft o36 (9 * W + 9 * W + (9 * W + 9 * W))
  rw [ho9, ho72, show 9 * W = W * 9 by ring]
  exact hstep 9 72

private lemma sum_base_lt (K : ℕ) (f : ℕ → ℕ) : ∀ (n : ℕ),
    (∀ t < n, f t < 2 ^ K) → ∑ t ∈ Finset.range n, f t * 2 ^ (K * t) < 2 ^ (K * n)
  | 0, _ => by simp
  | n + 1, hf => by
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hlt := sum_base_lt K f n (fun t ht => hf t (by omega))
    have hfn : f n + 1 ≤ 2 ^ K := hf n (Nat.lt_succ_self n)
    calc ∑ t ∈ Finset.range n, f t * 2 ^ (K * t) + f n * 2 ^ (K * n)
        < 2 ^ (K * n) + f n * 2 ^ (K * n) := Nat.add_lt_add_right hlt _
      _ = (f n + 1) * 2 ^ (K * n) := by ring
      _ ≤ 2 ^ K * 2 ^ (K * n) := Nat.mul_le_mul_right _ hfn
      _ = 2 ^ (K * n) * 2 ^ K := by ring

private lemma sum_base_split_mod (K a b : ℕ) (f : ℕ → ℕ) (hf : ∀ t < a, f t < 2 ^ K) :
    (∑ t ∈ Finset.range (a + b), f t * 2 ^ (K * t)) % 2 ^ (K * a) =
      ∑ t ∈ Finset.range a, f t * 2 ^ (K * t) := by
  rw [Finset.sum_range_add]
  have hhi : ∑ x ∈ Finset.range b, f (a + x) * 2 ^ (K * (a + x)) =
      2 ^ (K * a) * ∑ x ∈ Finset.range b, f (a + x) * 2 ^ (K * x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.mul_add, pow_add]; ring
  rw [hhi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sum_base_lt K f a hf)]

private lemma sum_base_split_div (K a b : ℕ) (f : ℕ → ℕ) (hf : ∀ t < a, f t < 2 ^ K) :
    (∑ t ∈ Finset.range (a + b), f t * 2 ^ (K * t)) / 2 ^ (K * a) =
      ∑ t ∈ Finset.range b, f (a + t) * 2 ^ (K * t) := by
  rw [Finset.sum_range_add]
  have hhi : ∑ x ∈ Finset.range b, f (a + x) * 2 ^ (K * (a + x)) =
      2 ^ (K * a) * ∑ x ∈ Finset.range b, f (a + x) * 2 ^ (K * x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.mul_add, pow_add]; ring
  rw [hhi, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (sum_base_lt K f a hf), zero_add]

private lemma land_mask_eq_mod (x m : ℕ) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 m) 1) = x % 2 ^ m := by
  change x &&& (1 <<< m - 1) = x % 2 ^ m
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma get1D_unpackRowLin (W : ℕ) (half : ℤ) :
    ∀ (k m : ℕ) (f : ℕ → ℕ), (∀ t < m, f t < 2 ^ W) → k ≤ m → ∀ i,
      get1D (unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) half
        (∑ t ∈ Finset.range m, f t * 2 ^ (W * t)) k) i =
        if i < k then (f i : ℤ) - half else 0 := by
  intro k; induction k with
  | zero => intro m f _ _ i; simp [unpackRowLin, get1D]
  | succ k ih =>
    intro m f hf hkm i
    obtain ⟨m', rfl⟩ : ∃ m', m = 1 + m' := ⟨m - 1, by omega⟩
    unfold unpackRowLin
    have hmod := sum_base_split_mod W 1 m' f (fun t ht => hf t (by omega))
    have hdiv := sum_base_split_div W 1 m' f (fun t ht => hf t (by omega))
    rw [mul_one] at hmod hdiv
    cases i with
    | zero =>
      simp only [get1D, int_sub_eq, land_mask_eq_mod, hmod, Finset.sum_range_one, mul_zero,
        pow_zero, mul_one, Int.ofNat_eq_natCast, Nat.zero_lt_succ, ↓reduceIte]
    | succ i' =>
      simp only [get1D, nat_shiftRight_eq, hdiv]
      rw [ih m' (fun t => f (1 + t)) (fun t ht => hf (1 + t) (by omega)) (by omega) i']
      by_cases hi : i' < k
      · rw [if_pos hi, if_pos (by omega), show 1 + i' = i' + 1 by omega]
      · rw [if_neg hi, if_neg (by omega)]

/-- Every `(ia, ib)` coefficient of fast Kronecker `expandF2DHom F T` equals the corresponding
coefficient of `expandF2DHomRef F T`. -/
theorem get2D_expandF2DHom_eq_ref {F : Poly2DInt} (hF : degLe2D F 8) {T : TriI} (hd : 0 < T.den) :
    ∀ ia ib : ℕ, get2D (expandF2DHom F T) ia ib = get2D (expandF2DHomRef F T) ia ib := by
  set P := expandF2DHomRef F T
  have hPdeg : degLe2D P 8 := (expandF2DHomRef_spec hF hd).1
  unfold expandF2DHom
  dsimp only
  set da1 := Int.sub T.a1 T.a0
  set da2 := Int.sub T.a2 T.a0
  set db1 := Int.sub T.b1 T.b0
  set db2 := Int.sub T.b2 T.b0
  set mA := Nat.add (Nat.add (Int.natAbs T.a0) (Int.natAbs da1)) (Int.natAbs da2)
  set mB := Nat.add (Nat.add (Int.natAbs T.b0) (Int.natAbs db1)) (Int.natAbs db2)
  set mMax := Nat.max (Nat.max mA mB) T.den
  set bound := Nat.mul (l1Poly2D F) (natPow mMax 8)
  set W := Nat.add (Nat.log2 bound) 4
  set W9 := Nat.mul 9 W
  have hW_eq : W = Nat.log2 bound + 4 := rfl
  have hW_ge : 4 ≤ W := by omega
  -- 1) packed = evalPoly2DInt P (2^W) (2^(9*W))
  have hpacked :
      expandF2DHom.go F T da1 da2 db1 db2 W W9 8
        (get1D (match listGet? F 8 with | none => [] | some r => r) 0) =
      evalPoly2DInt P ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
    have hinit :
        get1D (match listGet? F 8 with | none => [] | some r => r) 0 =
        evalPoly2DInt
          (if intIsZero (get1D (match listGet? F 8 with | none => [] | some r => r) 0) = true
           then [] else [[get1D (match listGet? F 8 with | none => [] | some r => r) 0]])
          ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
      by_cases h0 : intIsZero (get1D (match listGet? F 8 with | none => [] | some r => r) 0) = true
      · rw [if_pos h0, (intIsZero_iff _).mp h0]; rfl
      · rw [if_neg h0]; simp [evalPoly2DInt, evalPoly1DInt]
    exact expandF2DHom_go_eq F T W 8 _ _ hinit
  -- 2) Every coefficient of P satisfies natAbs < 2^(W - 1)
  have hbound_lt : bound < 2 ^ (W - 1) := by
    have hW1 : W - 1 = Nat.log2 bound + 3 := by omega
    rw [hW1]
    by_cases hb0 : bound = 0
    · rw [hb0]; positivity
    · have hlog : bound < 2 ^ (Nat.log2 bound + 1) := (Nat.log2_lt hb0).mp (Nat.lt_succ_self _)
      exact lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by omega) (by omega))
  have hnatPow : natPow mMax 8 = mMax ^ 8 := by
    simp [natPow]; ring
  have hl1P : l1Poly2D P ≤ bound := by
    have := l1Poly2D_expandF2DHomRef F T
    simpa only [P, bound, nat_mul_eq, hnatPow] using this
  have hcoeff_lt : ∀ i j, (get2D P i j).natAbs < 2 ^ (W - 1) := fun i j =>
    lt_of_le_of_lt (le_trans (natAbs_get2D_le_l1Poly2D P i j) hl1P) hbound_lt
  -- 3) Biased digits d i j = (get2D P i j + 2^(W-1)).toNat < 2^W
  let halfNat := 2 ^ (W - 1)
  let d : ℕ → ℕ → ℕ := fun j i => (get2D P i j + (halfNat : ℤ)).toNat
  have hd_cast : ∀ j i, ((d j i : ℕ) : ℤ) = get2D P i j + (halfNat : ℤ) := by
    intro j i
    have hlt := hcoeff_lt i j
    have hnn : 0 ≤ get2D P i j + (halfNat : ℤ) := by
      have : -((get2D P i j).natAbs : ℤ) ≤ get2D P i j := by
        cases get2D P i j with
        | ofNat n => simp
        | negSucc n => simp; omega
      omega
    exact Int.toNat_of_nonneg hnn
  have hd_lt : ∀ j i, d j i < 2 ^ W := by
    intro j i
    have hlt := hcoeff_lt i j
    have h2 : 2 ^ W = 2 * halfNat := by
      show 2 ^ W = 2 * 2 ^ (W - 1)
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hle : get2D P i j ≤ ((get2D P i j).natAbs : ℤ) := Int.le_natAbs
    have hcast := hd_cast j i
    omega
  -- 4) shifted = ∑ j ∈ range 9, R j * 2^(W9 * j) where R j = ∑ i ∈ range 9, d j i * 2^(W * i)
  let R : ℕ → ℕ := fun j => ∑ i ∈ Finset.range 9, d j i * 2 ^ (W * i)
  have hR_lt : ∀ j, R j < 2 ^ W9 := by
    intro j
    have : W9 = W * 9 := by simp [W9, mul_comm]
    rw [this]; exact sum_base_lt W (d j) 9 (fun i _ => hd_lt j i)
  have hbias_eq : ((Nat.shiftLeft (mkOne81 W) (Nat.sub W 1) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9,
        (halfNat : ℤ) * (2 : ℤ) ^ (W * (i + 9 * j)) := by
    rw [nat_shiftLeft_eq, nat_sub_eq, mkOne81_eq, Finset.sum_mul]
    push_cast
    have hsplit : ∀ n, ∑ k ∈ Finset.range (9 * n), (2 : ℤ) ^ (W * k) * (2 : ℤ) ^ (W - 1) =
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range 9,
          (halfNat : ℤ) * (2 : ℤ) ^ (W * (i + 9 * j)) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Nat.mul_succ, Finset.sum_range_add, ihn]
        conv_rhs => rw [Finset.sum_range_succ]
        have htail : ∑ i ∈ Finset.range 9, (2 : ℤ) ^ (W * (9 * n + i)) * (2 : ℤ) ^ (W - 1) =
            ∑ i ∈ Finset.range 9, (halfNat : ℤ) * (2 : ℤ) ^ (W * (i + 9 * n)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [halfNat]
          push_cast
          rw [show W * (i + 9 * n) = W * (9 * n + i) by ring]
          ring
        rw [htail]
    exact hsplit 9
  have hshifted_int :
      Int.add (expandF2DHom.go F T da1 da2 db1 db2 W W9 8
          (get1D (match listGet? F 8 with | none => [] | some r => r) 0))
        (Int.ofNat (Nat.shiftLeft (mkOne81 W) (Nat.sub W 1))) =
      ((∑ j ∈ Finset.range 9, R j * 2 ^ (W9 * j) : ℕ) : ℤ) := by
    rw [int_add_eq, hpacked, evalPoly2DInt_eq_sum hPdeg W, Int.ofNat_eq_natCast, hbias_eq,
      ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [R]; push_cast
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← hd_cast j i, mul_assoc, ← pow_add]
    congr 2; simp only [W9, nat_mul_eq]; ring
  set shifted := match Int.add (expandF2DHom.go F T da1 da2 db1 db2 W W9 8
      (get1D (match listGet? F 8 with | none => [] | some r => r) 0))
      (Int.ofNat (Nat.shiftLeft (mkOne81 W) (Nat.sub W 1))) with
    | Int.ofNat n => n | Int.negSucc _ => 0
  have hshifted : shifted = ∑ j ∈ Finset.range 9, R j * 2 ^ (W9 * j) := by
    change (match Int.add _ _ with | Int.ofNat n => n | Int.negSucc _ => 0) = _
    rw [hshifted_int]
  -- 5) Binary-tree row extraction: r0 = R 0, ..., r8 = R 8
  set lo4 := Nat.land shifted (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W9)) 1)
  set hi5 := Nat.shiftRight shifted (Nat.mul 4 W9)
  set lo01 := Nat.land lo4 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W9)) 1)
  set lo23 := Nat.shiftRight lo4 (Nat.mul 2 W9)
  set r0 := Nat.land lo01 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set r1 := Nat.shiftRight lo01 W9
  set r2 := Nat.land lo23 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set r3 := Nat.shiftRight lo23 W9
  set hi45 := Nat.land hi5 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W9)) 1)
  set hi678 := Nat.shiftRight hi5 (Nat.mul 2 W9)
  set r4 := Nat.land hi45 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set r5 := Nat.shiftRight hi45 W9
  set r6 := Nat.land hi678 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set hi78 := Nat.shiftRight hi678 W9
  set r7 := Nat.land hi78 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set r8 := Nat.shiftRight hi78 W9
  have hlo4 : lo4 = ∑ j ∈ Finset.range 4, R j * 2 ^ (W9 * j) := by
    change Nat.land shifted (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W9)) 1) = _
    rw [land_mask_eq_mod, hshifted, show Nat.mul 4 W9 = W9 * 4 by simp [mul_comm]]
    exact sum_base_split_mod W9 4 5 R (fun j _ => hR_lt j)
  have hhi5 : hi5 = ∑ j ∈ Finset.range 5, R (4 + j) * 2 ^ (W9 * j) := by
    change Nat.shiftRight shifted (Nat.mul 4 W9) = _
    rw [nat_shiftRight_eq, hshifted, show Nat.mul 4 W9 = W9 * 4 by simp [mul_comm]]
    exact sum_base_split_div W9 4 5 R (fun j _ => hR_lt j)
  have hlo01 : lo01 = ∑ j ∈ Finset.range 2, R j * 2 ^ (W9 * j) := by
    change Nat.land lo4 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W9)) 1) = _
    rw [land_mask_eq_mod, hlo4, show Nat.mul 2 W9 = W9 * 2 by simp [mul_comm]]
    exact sum_base_split_mod W9 2 2 R (fun j _ => hR_lt j)
  have hlo23 : lo23 = ∑ j ∈ Finset.range 2, R (2 + j) * 2 ^ (W9 * j) := by
    change Nat.shiftRight lo4 (Nat.mul 2 W9) = _
    rw [nat_shiftRight_eq, hlo4, show Nat.mul 2 W9 = W9 * 2 by simp [mul_comm]]
    exact sum_base_split_div W9 2 2 R (fun j _ => hR_lt j)
  have hhi45 : hi45 = ∑ j ∈ Finset.range 2, R (4 + j) * 2 ^ (W9 * j) := by
    change Nat.land hi5 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W9)) 1) = _
    rw [land_mask_eq_mod, hhi5, show Nat.mul 2 W9 = W9 * 2 by simp [mul_comm]]
    exact sum_base_split_mod W9 2 3 (fun j => R (4 + j)) (fun j _ => hR_lt _)
  have hhi678 : hi678 = ∑ j ∈ Finset.range 3, R (6 + j) * 2 ^ (W9 * j) := by
    change Nat.shiftRight hi5 (Nat.mul 2 W9) = _
    rw [nat_shiftRight_eq, hhi5, show Nat.mul 2 W9 = W9 * 2 by simp [mul_comm]]
    simpa only [show ∀ j, 4 + (2 + j) = 6 + j by omega] using
      sum_base_split_div W9 2 3 (fun j => R (4 + j)) (fun j _ => hR_lt _)
  have hsplit1 : ∀ (k n : ℕ),
      Nat.land (∑ j ∈ Finset.range (1 + n), R (k + j) * 2 ^ (W9 * j))
        (Nat.sub (Nat.shiftLeft 1 W9) 1) = R k := by
    intro k n
    rw [land_mask_eq_mod]
    have h := sum_base_split_mod W9 1 n (fun j => R (k + j)) (fun j _ => hR_lt _)
    rw [mul_one] at h; simpa using h
  have hshift1 : ∀ (k n : ℕ),
      Nat.shiftRight (∑ j ∈ Finset.range (1 + n), R (k + j) * 2 ^ (W9 * j)) W9 =
        ∑ j ∈ Finset.range n, R (k + 1 + j) * 2 ^ (W9 * j) := by
    intro k n
    rw [nat_shiftRight_eq]
    have h := sum_base_split_div W9 1 n (fun j => R (k + j)) (fun j _ => hR_lt _)
    rw [mul_one] at h
    simpa only [show ∀ j, k + (1 + j) = k + 1 + j by omega] using h
  have hr0 : r0 = R 0 := by change Nat.land lo01 _ = _; rw [hlo01]; simpa using hsplit1 0 1
  have hr1 : r1 = R 1 := by change Nat.shiftRight lo01 W9 = _; rw [hlo01]; simpa using hshift1 0 1
  have hr2 : r2 = R 2 := by change Nat.land lo23 _ = _; rw [hlo23]; exact hsplit1 2 1
  have hr3 : r3 = R 3 := by change Nat.shiftRight lo23 W9 = _; rw [hlo23]; simpa using hshift1 2 1
  have hr4 : r4 = R 4 := by change Nat.land hi45 _ = _; rw [hhi45]; exact hsplit1 4 1
  have hr5 : r5 = R 5 := by change Nat.shiftRight hi45 W9 = _; rw [hhi45]; simpa using hshift1 4 1
  have hr6 : r6 = R 6 := by change Nat.land hi678 _ = _; rw [hhi678]; exact hsplit1 6 2
  have hhi78 : hi78 = ∑ j ∈ Finset.range 2, R (7 + j) * 2 ^ (W9 * j) := by
    change Nat.shiftRight hi678 W9 = _; rw [hhi678]; exact hshift1 6 2
  have hr7 : r7 = R 7 := by change Nat.land hi78 _ = _; rw [hhi78]; exact hsplit1 7 1
  have hr8 : r8 = R 8 := by change Nat.shiftRight hi78 W9 = _; rw [hhi78]; simpa using hshift1 7 1
  -- 6) Conclude coefficient-by-coefficient equality for all ia, ib
  have hhalf_eq : Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1)) = (halfNat : ℤ) := by
    simp only [halfNat, nat_shiftLeft_eq, nat_sub_eq, one_mul, Int.ofNat_eq_natCast]
  have hunpack : ∀ (j k ia : ℕ), j ≤ 8 → k = 9 - j →
      get1D (unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1)
        (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) (R j) k) ia = get2D P ia j := by
    intro j k ia hj hk
    rw [hhalf_eq, get1D_unpackRowLin W (halfNat : ℤ) k 9 (d j) (fun t _ => hd_lt j t) (by omega) ia]
    by_cases hi : ia < k
    · rw [if_pos hi, hd_cast j ia]; ring
    · rw [if_neg hi]; exact (hPdeg ia j (by omega)).symm
  intro ia ib
  change get2D
    [unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r0 9,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r1 8,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r2 7,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r3 6,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r4 5,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r5 4,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r6 3,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r7 2,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r8 1]
    ia ib = get2D P ia ib
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
  match ib with
  | 0 => exact hunpack 0 9 ia (by omega) rfl
  | 1 => exact hunpack 1 8 ia (by omega) rfl
  | 2 => exact hunpack 2 7 ia (by omega) rfl
  | 3 => exact hunpack 3 6 ia (by omega) rfl
  | 4 => exact hunpack 4 5 ia (by omega) rfl
  | 5 => exact hunpack 5 4 ia (by omega) rfl
  | 6 => exact hunpack 6 3 ia (by omega) rfl
  | 7 => exact hunpack 7 2 ia (by omega) rfl
  | 8 => exact hunpack 8 1 ia (by omega) rfl
  | ib' + 9 =>
    simp only [get2D, listGet?]
    exact (hPdeg ia (ib' + 9) (by omega)).symm

/-- **Master 2D coordinate expansion identity (fast Kronecker `expandF2DHom`)**:
`expandF2DHom F T` has total degree `≤ 8` and evaluates to `T.den^8 · F(a(v, w), b(v, w))`. -/
theorem expandF2DHom_spec {F : Poly2DInt} (hF : degLe2D F 8) {T : TriI} (hd : 0 < T.den) :
    degLe2D (expandF2DHom F T) 8 ∧
    ∀ v w : ℝ, evalPoly2D (expandF2DHom F T) v w =
      (T.den : ℝ) ^ 8 * evalPoly2D F
        (((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ))
        (((T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w) / (T.den : ℝ)) := by
  have heq := get2D_expandF2DHom_eq_ref hF hd
  obtain ⟨hdeg_ref, hev_ref⟩ := expandF2DHomRef_spec hF hd
  have hdeg : degLe2D (expandF2DHom F T) 8 := fun i j hij => by rw [heq i j]; exact hdeg_ref i j hij
  refine ⟨hdeg, fun v w => ?_⟩
  rw [← hev_ref v w, evalPoly2D_eq_sum hdeg, evalPoly2D_eq_sum hdeg_ref]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  have hd1 : degLe1D (match listGet? (expandF2DHom F T) j with | none => [] | some r => r) 8 := by
    intro i hi; have := hdeg i j (by omega); unfold get2D at this
    cases hg : listGet? (expandF2DHom F T) j with | none => rfl | some r => rw [hg] at this; exact this
  have hd2 : degLe1D (match listGet? (expandF2DHomRef F T) j with | none => [] | some r => r) 8 := by
    intro i hi; have := hdeg_ref i j (by omega); unfold get2D at this
    cases hg : listGet? (expandF2DHomRef F T) j with | none => rfl | some r => rw [hg] at this; exact this
  have hev1 := evalPoly1D_eq_sum hd1 v
  have hev2 := evalPoly1D_eq_sum hd2 v
  calc evalPoly1D (match listGet? (expandF2DHom F T) j with | none => [] | some r => r) v
      = ∑ i ∈ Finset.range 9,
          (get1D (match listGet? (expandF2DHom F T) j with | none => [] | some r => r) i : ℝ) * v ^ i := hev1
    _ = ∑ i ∈ Finset.range 9,
          (get1D (match listGet? (expandF2DHomRef F T) j with | none => [] | some r => r) i : ℝ) * v ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : get1D (match listGet? (expandF2DHom F T) j with | none => [] | some r => r) i =
            get2D (expandF2DHom F T) i j := by unfold get2D; cases listGet? (expandF2DHom F T) j <;> rfl
        have h2 : get1D (match listGet? (expandF2DHomRef F T) j with | none => [] | some r => r) i =
            get2D (expandF2DHomRef F T) i j := by unfold get2D; cases listGet? (expandF2DHomRef F T) j <;> rfl
        rw [h1, h2, heq i j]
    _ = evalPoly1D (match listGet? (expandF2DHomRef F T) j with | none => [] | some r => r) v := hev2.symm

end YuQ9.Cert.Poly3D
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Poly3DSOSSound`: Soundness of 5-Block Putinar/SOS Evaluators

Proves exact Kronecker evaluation, homogeneity, `L¹` majorant, and real nonnegativity
for the three SOS evaluators in `YuQ9.Cert.Poly3DSOS`:
- `evalQ0List_sound` (block `Q₀`, multiplier `1`, 25 basis terms)
- `evalQsList_sound` (block `Q_s`, multiplier `1 - s^2`, 13 basis terms)
- `evalQ2DList_sound` (blocks `Q_{uv}`, `Q_{vw}`, `Q_{wu}`, 10 basis terms)
-/

namespace YuQ9.Cert.Poly3D

open MvPolynomial

/-! ## Block `Q₀` Soundness (Multiplier `1`) -/

private lemma polyL1_lin_deg1_mul_sab3 (c a b : ℤ) :
    polyL1 ((C c * SAB3 + C a * V3 + C b * W3) * SAB3 ^ 3) ≤
      81 * (c.natAbs + a.natAbs + b.natAbs) := by
  have h1 : polyL1 (C c * SAB3 + C a * V3 + C b * W3) ≤ 3 * (c.natAbs + a.natAbs + b.natAbs) := by
    have ha := polyL1_add (C c * SAB3 + C a * V3) (C b * W3)
    have hb := polyL1_add (C c * SAB3) (C a * V3)
    have hc := polyL1_C_mul_SAB3 c
    have hd : polyL1 (C a * V3) = a.natAbs := by rw [polyL1_C_mul, V3, polyL1_X, mul_one]
    have he : polyL1 (C b * W3) = b.natAbs := by rw [polyL1_C_mul, W3, polyL1_X, mul_one]
    omega
  calc polyL1 ((C c * SAB3 + C a * V3 + C b * W3) * SAB3 ^ 3)
      ≤ polyL1 (C c * SAB3 + C a * V3 + C b * W3) * polyL1 (SAB3 ^ 3) := polyL1_mul _ _
    _ ≤ (3 * (c.natAbs + a.natAbs + b.natAbs)) * 27 :=
        Nat.mul_le_mul h1 (polyL1_SAB3_pow 3)
    _ = 81 * (c.natAbs + a.natAbs + b.natAbs) := by ring

private lemma polyL1_q0_p0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : ℤ) :
    let d1 : P3 := C c1 * W3 + C c2 * V3
    let d2 : P3 := C c3 * W3 ^ 2 + C c4 * (V3 * W3) + C c5 * V3 ^ 2
    let d3 : P3 := C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3) + C c9 * V3 ^ 3
    let d4 : P3 := C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3) + C c12 * (V3 ^ 2 * W3 ^ 2) +
      C c13 * (V3 ^ 3 * W3) + C c14 * V3 ^ 4
    let p0 : P3 := (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) * SAB3 + d4
    p0.IsHomogeneous 4 ∧
    polyL1 p0 ≤ 81 * (c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs + c4.natAbs +
      c5.natAbs + c6.natAbs + c7.natAbs + c8.natAbs + c9.natAbs + c10.natAbs +
      c11.natAbs + c12.natAbs + c13.natAbs + c14.natAbs) := by
  intro d1 d2 d3 d4 p0
  have hV := isHomog_V3; have hW := isHomog_W3; have hS := isHomog_SAB3
  have hd1 : d1.IsHomogeneous 1 := (isHomog_C_mul _ hW).add (isHomog_C_mul _ hV)
  have hd2 : d2.IsHomogeneous 2 :=
    ((isHomog_C_mul _ (isHomog_pow hW 2)).add (isHomog_C_mul _ (hV.mul hW))).add
      (isHomog_C_mul _ (isHomog_pow hV 2))
  have hd3 : d3.IsHomogeneous 3 :=
    (((isHomog_C_mul _ (isHomog_pow hW 3)).add (isHomog_C_mul _ (hV.mul (isHomog_pow hW 2)))).add
      (isHomog_C_mul _ ((isHomog_pow hV 2).mul hW))).add (isHomog_C_mul _ (isHomog_pow hV 3))
  have hd4 : d4.IsHomogeneous 4 :=
    ((((isHomog_C_mul _ (isHomog_pow hW 4)).add (isHomog_C_mul _ (hV.mul (isHomog_pow hW 3)))).add
      (isHomog_C_mul _ ((isHomog_pow hV 2).mul (isHomog_pow hW 2)))).add
      (isHomog_C_mul _ ((isHomog_pow hV 3).mul hW))).add (isHomog_C_mul _ (isHomog_pow hV 4))
  have hh0 : (C c0 * SAB3).IsHomogeneous 1 := isHomog_C_mul _ hS
  have hh1 : (C c0 * SAB3 + d1).IsHomogeneous 1 := hh0.add hd1
  have hh2 : ((C c0 * SAB3 + d1) * SAB3 + d2).IsHomogeneous 2 := (hh1.mul hS).add hd2
  have hh3 : (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3).IsHomogeneous 3 := (hh2.mul hS).add hd3
  refine ⟨(hh3.mul hS).add hd4, ?_⟩
  have l_d1 : polyL1 d1 ≤ c1.natAbs + c2.natAbs := by
    dsimp only [d1]
    have := polyL1_add (C c1 * W3) (C c2 * V3)
    have h1 : polyL1 (C c1 * W3) = c1.natAbs := by rw [polyL1_C_mul, W3, polyL1_X, mul_one]
    have h2 : polyL1 (C c2 * V3) = c2.natAbs := by rw [polyL1_C_mul, V3, polyL1_X, mul_one]
    omega
  have l_d2 : polyL1 d2 ≤ c3.natAbs + c4.natAbs + c5.natAbs := by
    dsimp only [d2]
    have h1 := polyL1_add (C c3 * W3 ^ 2 + C c4 * (V3 * W3)) (C c5 * V3 ^ 2)
    have h2 := polyL1_add (C c3 * W3 ^ 2) (C c4 * (V3 * W3))
    have e3 : polyL1 (C c3 * W3 ^ 2) ≤ c3.natAbs := by simpa using polyL1_C_mul_VW c3 0 2
    have e4 : polyL1 (C c4 * (V3 * W3)) ≤ c4.natAbs := by simpa using polyL1_C_mul_VW c4 1 1
    have e5 : polyL1 (C c5 * V3 ^ 2) ≤ c5.natAbs := by simpa using polyL1_C_mul_VW c5 2 0
    omega
  have l_d3 : polyL1 d3 ≤ c6.natAbs + c7.natAbs + c8.natAbs + c9.natAbs := by
    dsimp only [d3]
    have h1 := polyL1_add (C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3)) (C c9 * V3 ^ 3)
    have h2 := polyL1_add (C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2)) (C c8 * (V3 ^ 2 * W3))
    have h3 := polyL1_add (C c6 * W3 ^ 3) (C c7 * (V3 * W3 ^ 2))
    have e6 : polyL1 (C c6 * W3 ^ 3) ≤ c6.natAbs := by simpa using polyL1_C_mul_VW c6 0 3
    have e7 : polyL1 (C c7 * (V3 * W3 ^ 2)) ≤ c7.natAbs := by simpa using polyL1_C_mul_VW c7 1 2
    have e8 : polyL1 (C c8 * (V3 ^ 2 * W3)) ≤ c8.natAbs := by simpa using polyL1_C_mul_VW c8 2 1
    have e9 : polyL1 (C c9 * V3 ^ 3) ≤ c9.natAbs := by simpa using polyL1_C_mul_VW c9 3 0
    omega
  have l_d4 : polyL1 d4 ≤ c10.natAbs + c11.natAbs + c12.natAbs + c13.natAbs + c14.natAbs := by
    dsimp only [d4]
    have h1 := polyL1_add (C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3) + C c12 * (V3 ^ 2 * W3 ^ 2) + C c13 * (V3 ^ 3 * W3)) (C c14 * V3 ^ 4)
    have h2 := polyL1_add (C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3) + C c12 * (V3 ^ 2 * W3 ^ 2)) (C c13 * (V3 ^ 3 * W3))
    have h3 := polyL1_add (C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3)) (C c12 * (V3 ^ 2 * W3 ^ 2))
    have h4 := polyL1_add (C c10 * W3 ^ 4) (C c11 * (V3 * W3 ^ 3))
    have e10 : polyL1 (C c10 * W3 ^ 4) ≤ c10.natAbs := by simpa using polyL1_C_mul_VW c10 0 4
    have e11 : polyL1 (C c11 * (V3 * W3 ^ 3)) ≤ c11.natAbs := by simpa using polyL1_C_mul_VW c11 1 3
    have e12 : polyL1 (C c12 * (V3 ^ 2 * W3 ^ 2)) ≤ c12.natAbs := by simpa using polyL1_C_mul_VW c12 2 2
    have e13 : polyL1 (C c13 * (V3 ^ 3 * W3)) ≤ c13.natAbs := by simpa using polyL1_C_mul_VW c13 3 1
    have e14 : polyL1 (C c14 * V3 ^ 4) ≤ c14.natAbs := by simpa using polyL1_C_mul_VW c14 4 0
    omega
  have l_c0 := polyL1_C_mul_SAB3 c0
  have l1 : polyL1 (C c0 * SAB3 + d1) ≤ 3 * c0.natAbs + polyL1 d1 :=
    (polyL1_add _ _).trans (Nat.add_le_add_right l_c0 _)
  have l2 : polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) ≤ 3 * polyL1 (C c0 * SAB3 + d1) + polyL1 d2 := by
    have := polyL1_add ((C c0 * SAB3 + d1) * SAB3) d2
    have := (polyL1_mul (C c0 * SAB3 + d1) SAB3).trans (Nat.mul_le_mul_left _ polyL1_SAB3)
    omega
  have l3 : polyL1 (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) ≤
      3 * polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) + polyL1 d3 := by
    have := polyL1_add (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3) d3
    have := (polyL1_mul ((C c0 * SAB3 + d1) * SAB3 + d2) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2)) polyL1_SAB3)
    omega
  have l4 : polyL1 p0 ≤ 3 * polyL1 (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) + polyL1 d4 := by
    dsimp only [p0]
    have := polyL1_add ((((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) * SAB3) d4
    have := (polyL1_mul (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3)) polyL1_SAB3)
    omega
  omega

/-- Polynomial lift of `AccQ0`. -/
private structure AccQ0P where
  f0   : P3
  f1   : P3
  f2   : P3
  f3   : P3
  f4   : P3
  m3   : P3
  m4   : P3
  m5   : P3
  m6   : P3
  m7   : P3
  m8   : P3
  sc6  : ℤ
  sc7  : ℤ
  sc8  : ℤ
  sc9  : ℤ
  sc10 : ℤ
  sc11 : ℤ
  sc12 : ℤ

private noncomputable def AccQ0P.toVec13P (a : AccQ0P) : Vec13P :=
  ⟨a.f0, a.f1, a.f2, a.f3 + a.m3 * SAB3 ^ 4, a.f4 + a.m4 * SAB3 ^ 4, a.m5 * SAB3 ^ 4,
   a.m6 * SAB3 ^ 4 + C a.sc6 * SAB3 ^ 8, a.m7 * SAB3 ^ 4 + C a.sc7 * SAB3 ^ 8,
   a.m8 * SAB3 ^ 4 + C a.sc8 * SAB3 ^ 8, C a.sc9 * SAB3 ^ 8, C a.sc10 * SAB3 ^ 8,
   C a.sc11 * SAB3 ^ 8, C a.sc12 * SAB3 ^ 8⟩

private def AccQ0Inv (B : ℕ) (acc : AccQ0) (ap : AccQ0P) : Prop :=
  keval B ap.f0 = acc.f0 ∧ keval B ap.f1 = acc.f1 ∧ keval B ap.f2 = acc.f2 ∧
  keval B ap.f3 = acc.f3 ∧ keval B ap.f4 = acc.f4 ∧
  keval B ap.m3 = acc.m3 ∧ keval B ap.m4 = acc.m4 ∧ keval B ap.m5 = acc.m5 ∧
  keval B ap.m6 = acc.m6 ∧ keval B ap.m7 = acc.m7 ∧ keval B ap.m8 = acc.m8 ∧
  ap.sc6 = acc.sc6 ∧ ap.sc7 = acc.sc7 ∧ ap.sc8 = acc.sc8 ∧ ap.sc9 = acc.sc9 ∧
  ap.sc10 = acc.sc10 ∧ ap.sc11 = acc.sc11 ∧ ap.sc12 = acc.sc12 ∧
  ap.f0.IsHomogeneous 8 ∧ ap.f1.IsHomogeneous 8 ∧ ap.f2.IsHomogeneous 8 ∧
  ap.f3.IsHomogeneous 8 ∧ ap.f4.IsHomogeneous 8 ∧
  ap.m3.IsHomogeneous 4 ∧ ap.m4.IsHomogeneous 4 ∧ ap.m5.IsHomogeneous 4 ∧
  ap.m6.IsHomogeneous 4 ∧ ap.m7.IsHomogeneous 4 ∧ ap.m8.IsHomogeneous 4 ∧
  (polyL1 ap.f0 + polyL1 ap.f1 + polyL1 ap.f2 + polyL1 ap.f3 + polyL1 ap.f4 +
    81 * (polyL1 ap.m3 + polyL1 ap.m4 + polyL1 ap.m5 + polyL1 ap.m6 + polyL1 ap.m7 + polyL1 ap.m8) +
    6561 * (ap.sc6.natAbs + ap.sc7.natAbs + ap.sc8.natAbs + ap.sc9.natAbs + ap.sc10.natAbs +
      ap.sc11.natAbs + ap.sc12.natAbs) ≤ 6561 * acc.maj) ∧
  (∀ u v' w s : ℝ, 0 ≤ ap.toVec13P.evalR u v' w s)

private def mkAccQ0Step (acc : AccQ0) (d sTot : ℕ) (p0H p1H p2H k3 k4 k5 k6 : ℤ) : AccQ0 :=
  let dI := Int.ofNat d
  let d2I := Int.add dI dI
  let p00 := Int.mul p0H p0H
  let p01 := Int.mul p0H p1H
  let p02 := Int.mul p0H p2H
  let p11 := Int.mul p1H p1H
  let p12 := Int.mul p1H p2H
  let p22 := Int.mul p2H p2H
  ⟨Int.add acc.f0 (Int.mul dI p00),
   Int.add acc.f1 (Int.mul d2I p01),
   Int.add acc.f2 (Int.mul dI (Int.add (Int.add p02 p02) p11)),
   Int.add acc.f3 (Int.mul d2I p12),
   Int.add acc.f4 (Int.mul dI p22),
   Int.add acc.m3 (Int.mul d2I (Int.mul k3 p0H)),
   Int.add acc.m4 (Int.mul d2I (Int.add (Int.mul k4 p0H) (Int.mul k3 p1H))),
   Int.add acc.m5 (Int.mul d2I (Int.add (Int.add (Int.mul k5 p0H) (Int.mul k4 p1H)) (Int.mul k3 p2H))),
   Int.add acc.m6 (Int.mul d2I (Int.add (Int.add (Int.mul k6 p0H) (Int.mul k5 p1H)) (Int.mul k4 p2H))),
   Int.add acc.m7 (Int.mul d2I (Int.add (Int.mul k6 p1H) (Int.mul k5 p2H))),
   Int.add acc.m8 (Int.mul d2I (Int.mul k6 p2H)),
   Int.add acc.sc6  (Int.mul dI (Int.mul k3 k3)),
   Int.add acc.sc7  (Int.mul d2I (Int.mul k3 k4)),
   Int.add acc.sc8  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k3 k5)) (Int.mul k4 k4))),
   Int.add acc.sc9  (Int.mul d2I (Int.add (Int.mul k3 k6) (Int.mul k4 k5))),
   Int.add acc.sc10 (Int.mul dI (Int.add (Int.mul 2 (Int.mul k4 k6)) (Int.mul k5 k5))),
   Int.add acc.sc11 (Int.mul d2I (Int.mul k5 k6)),
   Int.add acc.sc12 (Int.mul dI (Int.mul k6 k6)),
   Nat.add acc.maj (Nat.mul d (Nat.mul sTot sTot))⟩

private lemma stepQ0_core (B : ℕ) (acc : AccQ0) (ap : AccQ0P) (d sTot : ℕ)
    (p0H p1H p2H k3 k4 k5 k6 : ℤ) (p0P p1P p2P : P3)
    (h : AccQ0Inv B acc ap)
    (hp0H : p0P.IsHomogeneous 4) (hp1H : p1P.IsHomogeneous 4) (hp2H : p2P.IsHomogeneous 4)
    (hkp0 : keval B p0P = p0H) (hkp1 : keval B p1P = p1H) (hkp2 : keval B p2P = p2H)
    (hL_le : polyL1 p0P + polyL1 p1P + polyL1 p2P +
      81 * (k3.natAbs + k4.natAbs + k5.natAbs + k6.natAbs) ≤ 81 * sTot) :
    ∃ ap' : AccQ0P, AccQ0Inv B (mkAccQ0Step acc d sTot p0H p1H p2H k3 k4 k5 k6) ap' := by
  obtain ⟨hf0,hf1,hf2,hf3,hf4,hm3,hm4,hm5,hm6,hm7,hm8,hs6,hs7,hs8,hs9,hs10,hs11,hs12,
    hgf0,hgf1,hgf2,hgf3,hgf4,hgm3,hgm4,hgm5,hgm6,hgm7,hgm8,hl1,hnn⟩ := h
  set ap' : AccQ0P :=
    ⟨ap.f0 + C (d : ℤ) * (p0P * p0P),
     ap.f1 + C (2 * (d : ℤ)) * (p0P * p1P),
     ap.f2 + C (d : ℤ) * (C 2 * (p0P * p2P) + p1P * p1P),
     ap.f3 + C (2 * (d : ℤ)) * (p1P * p2P),
     ap.f4 + C (d : ℤ) * (p2P * p2P),
     ap.m3 + C (2 * (d : ℤ)) * (C k3 * p0P),
     ap.m4 + C (2 * (d : ℤ)) * (C k4 * p0P + C k3 * p1P),
     ap.m5 + C (2 * (d : ℤ)) * (C k5 * p0P + C k4 * p1P + C k3 * p2P),
     ap.m6 + C (2 * (d : ℤ)) * (C k6 * p0P + C k5 * p1P + C k4 * p2P),
     ap.m7 + C (2 * (d : ℤ)) * (C k6 * p1P + C k5 * p2P),
     ap.m8 + C (2 * (d : ℤ)) * (C k6 * p2P),
     ap.sc6 + (d : ℤ) * (k3 * k3),
     ap.sc7 + (2 * (d : ℤ)) * (k3 * k4),
     ap.sc8 + (d : ℤ) * (2 * (k3 * k5) + k4 * k4),
     ap.sc9 + (2 * (d : ℤ)) * (k3 * k6 + k4 * k5),
     ap.sc10 + (d : ℤ) * (2 * (k4 * k6) + k5 * k5),
     ap.sc11 + (2 * (d : ℤ)) * (k5 * k6),
     ap.sc12 + (d : ℤ) * (k6 * k6)⟩
  refine ⟨ap', ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf0, hkp0, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf1, hkp0, hkp1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf2, hkp0, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf3, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf4, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm3, hkp0, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm4, hkp0, hkp1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm5, hkp0, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm6, hkp0, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm7, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm8, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', hs6, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', hs7, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', hs8, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', hs9, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', hs10, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', hs11, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', hs12, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · exact hgf0.add (isHomog_C_mul _ (hp0H.mul hp0H))
  · exact hgf1.add (isHomog_C_mul _ (hp0H.mul hp1H))
  · exact hgf2.add (isHomog_C_mul _ ((isHomog_C_mul _ (hp0H.mul hp2H)).add (hp1H.mul hp1H)))
  · exact hgf3.add (isHomog_C_mul _ (hp1H.mul hp2H))
  · exact hgf4.add (isHomog_C_mul _ (hp2H.mul hp2H))
  · exact hgm3.add (isHomog_C_mul _ (isHomog_C_mul _ hp0H))
  · exact hgm4.add (isHomog_C_mul _ ((isHomog_C_mul _ hp0H).add (isHomog_C_mul _ hp1H)))
  · exact hgm5.add (isHomog_C_mul _ (((isHomog_C_mul _ hp0H).add (isHomog_C_mul _ hp1H)).add (isHomog_C_mul _ hp2H)))
  · exact hgm6.add (isHomog_C_mul _ (((isHomog_C_mul _ hp0H).add (isHomog_C_mul _ hp1H)).add (isHomog_C_mul _ hp2H)))
  · exact hgm7.add (isHomog_C_mul _ ((isHomog_C_mul _ hp1H).add (isHomog_C_mul _ hp2H)))
  · exact hgm8.add (isHomog_C_mul _ (isHomog_C_mul _ hp2H))
  · have hda : (d : ℤ).natAbs = d := Int.natAbs_natCast d
    have hd2a : (2 * (d : ℤ)).natAbs = 2 * d := by exact_mod_cast Int.natAbs_natCast (2 * d)
    have h_f0 : polyL1 ap'.f0 ≤ polyL1 ap.f0 + d * (polyL1 p0P * polyL1 p0P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_f1 : polyL1 ap'.f1 ≤ polyL1 ap.f1 + 2 * d * (polyL1 p0P * polyL1 p1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_f2 : polyL1 ap'.f2 ≤ polyL1 ap.f2 + d * (2 * (polyL1 p0P * polyL1 p2P) + polyL1 p1P * polyL1 p1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]
      refine Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (Nat.add_le_add ?_ (polyL1_mul _ _)))
      rw [polyL1_C_mul]; exact Nat.mul_le_mul_left 2 (polyL1_mul _ _)
    have h_f3 : polyL1 ap'.f3 ≤ polyL1 ap.f3 + 2 * d * (polyL1 p1P * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_f4 : polyL1 ap'.f4 ≤ polyL1 ap.f4 + d * (polyL1 p2P * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_m3 : polyL1 ap'.m3 ≤ polyL1 ap.m3 + 2 * d * (k3.natAbs * polyL1 p0P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a, polyL1_C_mul]
    have h_m4 : polyL1 ap'.m4 ≤ polyL1 ap.m4 + 2 * d * (k4.natAbs * polyL1 p0P + k3.natAbs * polyL1 p1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m5 : polyL1 ap'.m5 ≤ polyL1 ap.m5 + 2 * d * (k5.natAbs * polyL1 p0P + k4.natAbs * polyL1 p1P + k3.natAbs * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      refine Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (Nat.add_le_add ?_ (by rw [polyL1_C_mul])))
      exact (polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul])
    have h_m6 : polyL1 ap'.m6 ≤ polyL1 ap.m6 + 2 * d * (k6.natAbs * polyL1 p0P + k5.natAbs * polyL1 p1P + k4.natAbs * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      refine Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (Nat.add_le_add ?_ (by rw [polyL1_C_mul])))
      exact (polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul])
    have h_m7 : polyL1 ap'.m7 ≤ polyL1 ap.m7 + 2 * d * (k6.natAbs * polyL1 p1P + k5.natAbs * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m8 : polyL1 ap'.m8 ≤ polyL1 ap.m8 + 2 * d * (k6.natAbs * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a, polyL1_C_mul]
    have h_s6 : ap'.sc6.natAbs ≤ ap.sc6.natAbs + d * (k3.natAbs * k3.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda, Int.natAbs_mul]
    have h_s7 : ap'.sc7.natAbs ≤ ap.sc7.natAbs + 2 * d * (k3.natAbs * k4.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a, Int.natAbs_mul]
    have h_s8 : ap'.sc8.natAbs ≤ ap.sc8.natAbs + d * (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda]
      refine Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (by rw [Int.natAbs_mul])))
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    have h_s9 : ap'.sc9.natAbs ≤ ap.sc9.natAbs + 2 * d * (k3.natAbs * k6.natAbs + k4.natAbs * k5.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul, Int.natAbs_mul]))
    have h_s10 : ap'.sc10.natAbs ≤ ap.sc10.natAbs + d * (2 * (k4.natAbs * k6.natAbs) + k5.natAbs * k5.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda]
      refine Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (by rw [Int.natAbs_mul])))
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    have h_s11 : ap'.sc11.natAbs ≤ ap.sc11.natAbs + 2 * d * (k5.natAbs * k6.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a, Int.natAbs_mul]
    have h_s12 : ap'.sc12.natAbs ≤ ap.sc12.natAbs + d * (k6.natAbs * k6.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda, Int.natAbs_mul]
    set L : ℕ := polyL1 p0P + polyL1 p1P + polyL1 p2P + 81 * (k3.natAbs + k4.natAbs + k5.natAbs + k6.natAbs)
    have hL2 : L * L ≤ 6561 * (sTot * sTot) := by
      have := Nat.mul_le_mul hL_le hL_le; linarith
    have hsq : d * (L * L) ≤ 6561 * (d * (sTot * sTot)) := by
      have := Nat.mul_le_mul_left d hL2; linarith
    have hL_id : L * L =
        polyL1 p0P * polyL1 p0P + 2 * (polyL1 p0P * polyL1 p1P) +
        (2 * (polyL1 p0P * polyL1 p2P) + polyL1 p1P * polyL1 p1P) +
        2 * (polyL1 p1P * polyL1 p2P) + polyL1 p2P * polyL1 p2P +
        81 * (2 * (k3.natAbs * polyL1 p0P) + 2 * (k4.natAbs * polyL1 p0P + k3.natAbs * polyL1 p1P) +
          2 * (k5.natAbs * polyL1 p0P + k4.natAbs * polyL1 p1P + k3.natAbs * polyL1 p2P) +
          2 * (k6.natAbs * polyL1 p0P + k5.natAbs * polyL1 p1P + k4.natAbs * polyL1 p2P) +
          2 * (k6.natAbs * polyL1 p1P + k5.natAbs * polyL1 p2P) + 2 * (k6.natAbs * polyL1 p2P)) +
        6561 * (k3.natAbs * k3.natAbs + 2 * (k3.natAbs * k4.natAbs) +
          (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) +
          2 * (k3.natAbs * k6.natAbs + k4.natAbs * k5.natAbs) +
          (2 * (k4.natAbs * k6.natAbs) + k5.natAbs * k5.natAbs) +
          2 * (k5.natAbs * k6.natAbs) + k6.natAbs * k6.natAbs) := by
      dsimp only [L]; ring
    have hL_d : d * (L * L) =
        d * (polyL1 p0P * polyL1 p0P) + 2 * d * (polyL1 p0P * polyL1 p1P) +
        d * (2 * (polyL1 p0P * polyL1 p2P) + polyL1 p1P * polyL1 p1P) +
        2 * d * (polyL1 p1P * polyL1 p2P) + d * (polyL1 p2P * polyL1 p2P) +
        81 * (2 * d * (k3.natAbs * polyL1 p0P) + 2 * d * (k4.natAbs * polyL1 p0P + k3.natAbs * polyL1 p1P) +
          2 * d * (k5.natAbs * polyL1 p0P + k4.natAbs * polyL1 p1P + k3.natAbs * polyL1 p2P) +
          2 * d * (k6.natAbs * polyL1 p0P + k5.natAbs * polyL1 p1P + k4.natAbs * polyL1 p2P) +
          2 * d * (k6.natAbs * polyL1 p1P + k5.natAbs * polyL1 p2P) + 2 * d * (k6.natAbs * polyL1 p2P)) +
        6561 * (d * (k3.natAbs * k3.natAbs) + 2 * d * (k3.natAbs * k4.natAbs) +
          d * (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) +
          2 * d * (k3.natAbs * k6.natAbs + k4.natAbs * k5.natAbs) +
          d * (2 * (k4.natAbs * k6.natAbs) + k5.natAbs * k5.natAbs) +
          2 * d * (k5.natAbs * k6.natAbs) + d * (k6.natAbs * k6.natAbs)) := by
      rw [hL_id]; ring
    simp only [mkAccQ0Step, nat_add_eq, nat_mul_eq]
    clear hL_le hL2 hL_id hda hd2a
    omega
  · intro u v' w s
    have hprev := hnn u v' w s
    have hdiff : ap'.toVec13P.evalR u v' w s - ap.toVec13P.evalR u v' w s =
        (d : ℝ) * (reval u v' w p0P + reval u v' w p1P * s + reval u v' w p2P * s ^ 2 +
          (u + v' + w) ^ 4 * ((k3 : ℝ) * s ^ 3 + (k4 : ℝ) * s ^ 4 +
            (k5 : ℝ) * s ^ 5 + (k6 : ℝ) * s ^ 6)) ^ 2 := by
      simp only [AccQ0P.toVec13P, Vec13P.evalR, ap', reval_add, reval_mul, reval_pow,
        reval_C, reval_SAB3]
      push_cast; ring
    have hsqnn : 0 ≤ (d : ℝ) * (reval u v' w p0P + reval u v' w p1P * s +
        reval u v' w p2P * s ^ 2 + (u + v' + w) ^ 4 * ((k3 : ℝ) * s ^ 3 + (k4 : ℝ) * s ^ 4 +
          (k5 : ℝ) * s ^ 5 + (k6 : ℝ) * s ^ 6)) ^ 2 := by positivity
    linarith

/-- **Block `Q₀` soundness**: `evalQ0List` represents a homogeneous degree-8 `Vec13P` that is
pointwise `≥ 0` everywhere on `ℝ⁴` with `L¹` bounded by the returned majorant. -/
theorem evalQ0List_sound (B W mask half : ℕ) (sqs : List Q0Sq) :
    ∃ v : Vec13P, v.homog8 ∧
      v.toVec13 B = (evalQ0List (mkCtx2D B) W mask half sqs).1 ∧
      v.l1 ≤ (evalQ0List (mkCtx2D B) W mask half sqs).2 ∧
      ∀ u v' w s : ℝ, 0 ≤ v.evalR u v' w s := by
  have hstep : ∀ (sq : Q0Sq) (acc : AccQ0) (ap : AccQ0P),
      AccQ0Inv B acc ap → ∃ ap' : AccQ0P, AccQ0Inv B (stepQ0 (mkCtx2D B) W mask half acc sq) ap' := by
    intro sq acc ap h
    obtain ⟨c0, x0, h0⟩ : ∃ c x, nextLane sq.packed mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c1, x1, h1⟩ : ∃ c x, nextLane x0 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c2, x2, h2⟩ : ∃ c x, nextLane x1 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c3, x3, h3⟩ : ∃ c x, nextLane x2 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c4, x4, h4⟩ : ∃ c x, nextLane x3 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c5, x5, h5⟩ : ∃ c x, nextLane x4 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c6, x6, h6⟩ : ∃ c x, nextLane x5 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c7, x7, h7⟩ : ∃ c x, nextLane x6 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c8, x8, h8⟩ : ∃ c x, nextLane x7 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c9, x9, h9⟩ : ∃ c x, nextLane x8 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c10, x10, h10⟩ : ∃ c x, nextLane x9 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c11, x11, h11⟩ : ∃ c x, nextLane x10 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c12, x12, h12⟩ : ∃ c x, nextLane x11 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c13, x13, h13⟩ : ∃ c x, nextLane x12 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c14, x14, h14⟩ : ∃ c x, nextLane x13 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c15, x15, h15⟩ : ∃ c x, nextLane x14 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c16, x16, h16⟩ : ∃ c x, nextLane x15 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k3, x17, h17⟩ : ∃ c x, nextLane x16 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k4, x18, h18⟩ : ∃ c x, nextLane x17 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k5, x19, h19⟩ : ∃ c x, nextLane x18 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k6, x20, h20⟩ : ∃ c x, nextLane x19 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c21, x21, h21⟩ : ∃ c x, nextLane x20 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c22, x22, h22⟩ : ∃ c x, nextLane x21 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c23, x23, h23⟩ : ∃ c x, nextLane x22 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c24, x24, h24⟩ : ∃ c x, nextLane x23 mask half W = (c, x) := ⟨_, _, rfl⟩
    let ctx := mkCtx2D B
    let B0 := ctx.B; let B9 := ctx.B9
    let B2 := Nat.add B0 B0; let B3 := Nat.add B2 B0; let B4 := Nat.add B2 B2
    let B9_2 := Nat.add B9 B9; let B9_3 := Nat.add B9_2 B9; let B9_4 := Nat.add B9_2 B9_2
    let sA := Nat.add
      (Nat.add (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
        (Nat.add (Nat.add (Int.natAbs c4) (Int.natAbs c5)) (Nat.add (Int.natAbs c6) (Int.natAbs c7))))
      (Nat.add
        (Nat.add (Nat.add (Int.natAbs c8) (Int.natAbs c9)) (Nat.add (Int.natAbs c10) (Int.natAbs c11)))
        (Nat.add (Nat.add (Int.natAbs c12) (Int.natAbs c13)) (Int.natAbs c14)))
    let sB := Nat.add
      (Nat.add (Nat.add (Int.natAbs c15) (Int.natAbs c16)) (Nat.add (Int.natAbs k3) (Int.natAbs k4)))
      (Nat.add (Nat.add (Int.natAbs k5) (Int.natAbs k6))
        (Nat.add (Nat.add (Int.natAbs c21) (Int.natAbs c22)) (Nat.add (Int.natAbs c23) (Int.natAbs c24))))
    let sTot := Nat.add sA sB
    let d1 := Int.add (intShiftL c1 B9) (intShiftL c2 B0)
    let d2 := Int.add (Int.add (intShiftL c3 B9_2) (intShiftL c4 (Nat.add B0 B9))) (intShiftL c5 B2)
    let d3 := Int.add
      (Int.add (intShiftL c6 B9_3) (intShiftL c7 (Nat.add B0 B9_2)))
      (Int.add (intShiftL c8 (Nat.add B2 B9)) (intShiftL c9 B3))
    let d4 := Int.add
      (Int.add (intShiftL c10 B9_4) (intShiftL c11 (Nat.add B0 B9_3)))
      (Int.add (Int.add (intShiftL c12 (Nat.add B2 B9_2)) (intShiftL c13 (Nat.add B3 B9))) (intShiftL c14 B4))
    let p0H := Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)) d3)) d4
    let p1H := mulSAB3 ctx (Int.add (Int.add (mulSAB ctx c15) (intShiftL c21 B0)) (intShiftL c22 B9))
    let p2H := mulSAB3 ctx (Int.add (Int.add (mulSAB ctx c16) (intShiftL c23 B0)) (intShiftL c24 B9))
    have heq : stepQ0 ctx W mask half acc sq =
        mkAccQ0Step acc sq.d sTot p0H p1H p2H k3 k4 k5 k6 := by
      unfold stepQ0
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        h18, h19, h20, h21, h22, h23, h24]
      rfl
    rw [heq]
    set d1P : P3 := C c1 * W3 + C c2 * V3
    set d2P : P3 := C c3 * W3 ^ 2 + C c4 * (V3 * W3) + C c5 * V3 ^ 2
    set d3P : P3 := C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3) + C c9 * V3 ^ 3
    set d4P : P3 := C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3) + C c12 * (V3 ^ 2 * W3 ^ 2) +
      C c13 * (V3 ^ 3 * W3) + C c14 * V3 ^ 4
    set p0P : P3 := (((C c0 * SAB3 + d1P) * SAB3 + d2P) * SAB3 + d3P) * SAB3 + d4P
    set p1P : P3 := (C c15 * SAB3 + C c21 * V3 + C c22 * W3) * SAB3 ^ 3
    set p2P : P3 := (C c16 * SAB3 + C c23 * V3 + C c24 * W3) * SAB3 ^ 3
    obtain ⟨hp0H, hp0L1⟩ := polyL1_q0_p0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
    have hp1H : p1P.IsHomogeneous 4 :=
      (((isHomog_C_mul _ isHomog_SAB3).add (isHomog_C_mul _ isHomog_V3)).add
        (isHomog_C_mul _ isHomog_W3)).mul (isHomog_pow isHomog_SAB3 3)
    have hp2H : p2P.IsHomogeneous 4 :=
      (((isHomog_C_mul _ isHomog_SAB3).add (isHomog_C_mul _ isHomog_V3)).add
        (isHomog_C_mul _ isHomog_W3)).mul (isHomog_pow isHomog_SAB3 3)
    have hp1L1 := polyL1_lin_deg1_mul_sab3 c15 c21 c22
    have hp2L1 := polyL1_lin_deg1_mul_sab3 c16 c23 c24
    have hkp0 : keval B p0P = p0H := by
      simp only [p0P, d1P, d2P, d3P, d4P, p0H, d1, d2, d3, d4, B0, B9, B2, B3, B4, B9_2, B9_3, B9_4, ctx,
        keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3, keval_SAB3,
        mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, nat_add_eq, pow_add, two_pow_nine_mul]
      ring
    have hkp1 : keval B p1P = p1H := by
      simp only [p1P, p1H, B0, B9, ctx, keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3,
        keval_SAB3, mulSAB3_eq, mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, two_pow_nine_mul]
    have hkp2 : keval B p2P = p2H := by
      simp only [p2P, p2H, B0, B9, ctx, keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3,
        keval_SAB3, mulSAB3_eq, mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, two_pow_nine_mul]
    have hL_le : polyL1 p0P + polyL1 p1P + polyL1 p2P +
        81 * (k3.natAbs + k4.natAbs + k5.natAbs + k6.natAbs) ≤ 81 * sTot := by
      dsimp only [p0P, p1P, p2P, d1P, d2P, d3P, d4P, sTot, sA, sB]
      simp only [nat_add_eq]
      omega
    exact stepQ0_core B acc ap sq.d sTot p0H p1H p2H k3 k4 k5 k6 p0P p1P p2P h
      hp0H hp1H hp2H hkp0 hkp1 hkp2 hL_le
  have hfold : ∀ (l : List Q0Sq) (acc : AccQ0) (ap : AccQ0P),
      AccQ0Inv B acc ap → ∃ ap' : AccQ0P, AccQ0Inv B (l.foldl (stepQ0 (mkCtx2D B) W mask half) acc) ap' := by
    intro l
    induction l with
    | nil => intro acc ap h; exact ⟨ap, h⟩
    | cons sq rest ih =>
      intro acc ap h
      obtain ⟨ap', h'⟩ := hstep sq acc ap h
      exact ih _ ap' h'
  have hinit : AccQ0Inv B zeroAccQ0 ⟨0,0,0,0,0, 0,0,0,0,0,0, 0,0,0,0,0,0,0⟩ := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      by simp [polyL1_zero, zeroAccQ0], fun u v' w s => by
        simp [AccQ0P.toVec13P, Vec13P.evalR]⟩
  obtain ⟨ap, hf0,hf1,hf2,hf3,hf4,hm3,hm4,hm5,hm6,hm7,hm8,hs6,hs7,hs8,hs9,hs10,hs11,hs12,
    hgf0,hgf1,hgf2,hgf3,hgf4,hgm3,hgm4,hgm5,hgm6,hgm7,hgm8,hl1,hnn⟩ := hfold sqs zeroAccQ0 _ hinit
  refine ⟨ap.toVec13P, ?_, ?_, ?_, hnn⟩
  · have hS4 := isHomog_pow isHomog_SAB3 4
    have hS8 := isHomog_pow isHomog_SAB3 8
    exact ⟨hgf0, hgf1, hgf2, hgf3.add (hgm3.mul hS4), hgf4.add (hgm4.mul hS4), hgm5.mul hS4,
      (hgm6.mul hS4).add (isHomog_C_mul _ hS8), (hgm7.mul hS4).add (isHomog_C_mul _ hS8),
      (hgm8.mul hS4).add (isHomog_C_mul _ hS8), isHomog_C_mul _ hS8, isHomog_C_mul _ hS8,
      isHomog_C_mul _ hS8, isHomog_C_mul _ hS8⟩
  · simp only [evalQ0List, AccQ0P.toVec13P, Vec13P.toVec13, keval_add, keval_mul, keval_pow,
      keval_C, keval_SAB3, mulSAB4_eq, mulSAB8_eq, int_add_eq, hf0, hf1, hf2, hf3, hf4, hm3, hm4,
      hm5, hm6, hm7, hm8, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  · unfold Vec13P.l1 AccQ0P.toVec13P evalQ0List
    dsimp only
    have hS4 : polyL1 (SAB3 ^ 4) ≤ 81 := polyL1_SAB3_pow 4
    have hS8 : polyL1 (SAB3 ^ 8) ≤ 6561 := polyL1_SAB3_pow 8
    have lm : ∀ P : P3, polyL1 (P * SAB3 ^ 4) ≤ 81 * polyL1 P := fun P =>
      (polyL1_mul P _).trans (by have := Nat.mul_le_mul_left (polyL1 P) hS4; linarith)
    have ls : ∀ c : ℤ, polyL1 (C c * SAB3 ^ 8) ≤ 6561 * c.natAbs := fun c => by
      rw [polyL1_C_mul]; have := Nat.mul_le_mul_left c.natAbs hS8; linarith
    have e3 := (polyL1_add ap.f3 (ap.m3 * SAB3 ^ 4)).trans (Nat.add_le_add_left (lm ap.m3) _)
    have e4 := (polyL1_add ap.f4 (ap.m4 * SAB3 ^ 4)).trans (Nat.add_le_add_left (lm ap.m4) _)
    have e5 := lm ap.m5
    have e6 := (polyL1_add (ap.m6 * SAB3 ^ 4) (C ap.sc6 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m6) (ls ap.sc6))
    have e7 := (polyL1_add (ap.m7 * SAB3 ^ 4) (C ap.sc7 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m7) (ls ap.sc7))
    have e8 := (polyL1_add (ap.m8 * SAB3 ^ 4) (C ap.sc8 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m8) (ls ap.sc8))
    have e9 := ls ap.sc9; have e10 := ls ap.sc10; have e11 := ls ap.sc11; have e12 := ls ap.sc12
    simp only [nat_mul_eq]
    omega

/-! ## Block `Q_s` Soundness (Multiplier `1 - s^2`) -/

private lemma polyL1_qs_r0 (c0 c1 c2 c3 c4 c5 : ℤ) :
    let d1 : P3 := C c1 * V3 + C c2 * W3
    let d2 : P3 := C c3 * V3 ^ 2 + C c4 * (V3 * W3) + C c5 * W3 ^ 2
    let r0 : P3 := ((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 ^ 2
    r0.IsHomogeneous 4 ∧
    polyL1 r0 ≤ 81 * (c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs + c4.natAbs + c5.natAbs) := by
  intro d1 d2 r0
  have hV := isHomog_V3; have hW := isHomog_W3; have hS := isHomog_SAB3
  have hd1 : d1.IsHomogeneous 1 := (isHomog_C_mul _ hV).add (isHomog_C_mul _ hW)
  have hd2 : d2.IsHomogeneous 2 :=
    ((isHomog_C_mul _ (isHomog_pow hV 2)).add (isHomog_C_mul _ (hV.mul hW))).add
      (isHomog_C_mul _ (isHomog_pow hW 2))
  have hh2 : ((C c0 * SAB3 + d1) * SAB3 + d2).IsHomogeneous 2 :=
    (((isHomog_C_mul _ hS).add hd1).mul hS).add hd2
  refine ⟨hh2.mul (isHomog_pow hS 2), ?_⟩
  have l_d1 : polyL1 d1 ≤ c1.natAbs + c2.natAbs := by
    dsimp only [d1]
    have := polyL1_add (C c1 * V3) (C c2 * W3)
    have h1 : polyL1 (C c1 * V3) = c1.natAbs := by rw [polyL1_C_mul, V3, polyL1_X, mul_one]
    have h2 : polyL1 (C c2 * W3) = c2.natAbs := by rw [polyL1_C_mul, W3, polyL1_X, mul_one]
    omega
  have l_d2 : polyL1 d2 ≤ c3.natAbs + c4.natAbs + c5.natAbs := by
    dsimp only [d2]
    have h1 := polyL1_add (C c3 * V3 ^ 2 + C c4 * (V3 * W3)) (C c5 * W3 ^ 2)
    have h2 := polyL1_add (C c3 * V3 ^ 2) (C c4 * (V3 * W3))
    have e3 : polyL1 (C c3 * V3 ^ 2) ≤ c3.natAbs := by simpa using polyL1_C_mul_VW c3 2 0
    have e4 : polyL1 (C c4 * (V3 * W3)) ≤ c4.natAbs := by simpa using polyL1_C_mul_VW c4 1 1
    have e5 : polyL1 (C c5 * W3 ^ 2) ≤ c5.natAbs := by simpa using polyL1_C_mul_VW c5 0 2
    omega
  have l_c0 := polyL1_C_mul_SAB3 c0
  have l1 : polyL1 (C c0 * SAB3 + d1) ≤ 3 * c0.natAbs + polyL1 d1 :=
    (polyL1_add _ _).trans (Nat.add_le_add_right l_c0 _)
  have l2 : polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) ≤ 3 * polyL1 (C c0 * SAB3 + d1) + polyL1 d2 := by
    have := polyL1_add ((C c0 * SAB3 + d1) * SAB3) d2
    have := (polyL1_mul (C c0 * SAB3 + d1) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 (C c0 * SAB3 + d1)) polyL1_SAB3)
    omega
  have l3 : polyL1 r0 ≤ polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) * 9 :=
    (polyL1_mul _ _).trans (Nat.mul_le_mul_left _ (polyL1_SAB3_pow 2))
  omega

private structure AccQsP where
  u0   : P3
  u1   : P3
  u2   : P3
  m2   : P3
  m3   : P3
  m4   : P3
  m5   : P3
  m6   : P3
  sc4  : ℤ
  sc5  : ℤ
  sc6  : ℤ
  sc7  : ℤ
  sc8  : ℤ
  sc9  : ℤ
  sc10 : ℤ

private noncomputable def AccQsP.evalU (a : AccQsP) (u v' w s : ℝ) : ℝ :=
  let s4 := (u + v' + w) ^ 4
  let s8 := (u + v' + w) ^ 8
  reval u v' w a.u0 + reval u v' w a.u1 * s +
  (reval u v' w a.u2 + reval u v' w a.m2 * s4) * s ^ 2 +
  (reval u v' w a.m3 * s4) * s ^ 3 +
  (reval u v' w a.m4 * s4 + (a.sc4 : ℝ) * s8) * s ^ 4 +
  (reval u v' w a.m5 * s4 + (a.sc5 : ℝ) * s8) * s ^ 5 +
  (reval u v' w a.m6 * s4 + (a.sc6 : ℝ) * s8) * s ^ 6 +
  ((a.sc7 : ℝ) * s8) * s ^ 7 +
  ((a.sc8 : ℝ) * s8) * s ^ 8 +
  ((a.sc9 : ℝ) * s8) * s ^ 9 +
  ((a.sc10 : ℝ) * s8) * s ^ 10

private noncomputable def AccQsP.toVec13P (a : AccQsP) : Vec13P :=
  let U0  := a.u0
  let U1  := a.u1
  let U2  := a.u2 + a.m2 * SAB3 ^ 4
  let U3  := a.m3 * SAB3 ^ 4
  let U4  := a.m4 * SAB3 ^ 4 + C a.sc4 * SAB3 ^ 8
  let U5  := a.m5 * SAB3 ^ 4 + C a.sc5 * SAB3 ^ 8
  let U6  := a.m6 * SAB3 ^ 4 + C a.sc6 * SAB3 ^ 8
  let U7  := C a.sc7 * SAB3 ^ 8
  let U8  := C a.sc8 * SAB3 ^ 8
  let U9  := C a.sc9 * SAB3 ^ 8
  let U10 := C a.sc10 * SAB3 ^ 8
  ⟨U0, U1, U2 - U0, U3 - U1, U4 - U2, U5 - U3, U6 - U4, U7 - U5, U8 - U6, U9 - U7,
   U10 - U8, -U9, -U10⟩

private def AccQsInv (B : ℕ) (acc : AccQs) (ap : AccQsP) : Prop :=
  keval B ap.u0 = acc.u0 ∧ keval B ap.u1 = acc.u1 ∧ keval B ap.u2 = acc.u2 ∧
  keval B ap.m2 = acc.m2 ∧ keval B ap.m3 = acc.m3 ∧ keval B ap.m4 = acc.m4 ∧
  keval B ap.m5 = acc.m5 ∧ keval B ap.m6 = acc.m6 ∧
  ap.sc4 = acc.sc4 ∧ ap.sc5 = acc.sc5 ∧ ap.sc6 = acc.sc6 ∧ ap.sc7 = acc.sc7 ∧
  ap.sc8 = acc.sc8 ∧ ap.sc9 = acc.sc9 ∧ ap.sc10 = acc.sc10 ∧
  ap.u0.IsHomogeneous 8 ∧ ap.u1.IsHomogeneous 8 ∧ ap.u2.IsHomogeneous 8 ∧
  ap.m2.IsHomogeneous 4 ∧ ap.m3.IsHomogeneous 4 ∧ ap.m4.IsHomogeneous 4 ∧
  ap.m5.IsHomogeneous 4 ∧ ap.m6.IsHomogeneous 4 ∧
  (polyL1 ap.u0 + polyL1 ap.u1 + polyL1 ap.u2 +
    81 * (polyL1 ap.m2 + polyL1 ap.m3 + polyL1 ap.m4 + polyL1 ap.m5 + polyL1 ap.m6) +
    6561 * (ap.sc4.natAbs + ap.sc5.natAbs + ap.sc6.natAbs + ap.sc7.natAbs + ap.sc8.natAbs +
      ap.sc9.natAbs + ap.sc10.natAbs) ≤ 6561 * acc.maj) ∧
  (∀ u v' w s : ℝ, 0 ≤ ap.evalU u v' w s)

private def mkAccQsStep (acc : AccQs) (d sTot : ℕ) (r0H r1H k2 k3 k4 k5 : ℤ) : AccQs :=
  let dI := Int.ofNat d
  let d2I := Int.add dI dI
  let r00 := Int.mul r0H r0H
  let r01 := Int.mul r0H r1H
  let r11 := Int.mul r1H r1H
  ⟨Int.add acc.u0 (Int.mul dI r00),
   Int.add acc.u1 (Int.mul d2I r01),
   Int.add acc.u2 (Int.mul dI r11),
   Int.add acc.m2 (Int.mul d2I (Int.mul k2 r0H)),
   Int.add acc.m3 (Int.mul d2I (Int.add (Int.mul k3 r0H) (Int.mul k2 r1H))),
   Int.add acc.m4 (Int.mul d2I (Int.add (Int.mul k4 r0H) (Int.mul k3 r1H))),
   Int.add acc.m5 (Int.mul d2I (Int.add (Int.mul k5 r0H) (Int.mul k4 r1H))),
   Int.add acc.m6 (Int.mul d2I (Int.mul k5 r1H)),
   Int.add acc.sc4  (Int.mul dI (Int.mul k2 k2)),
   Int.add acc.sc5  (Int.mul d2I (Int.mul k2 k3)),
   Int.add acc.sc6  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k2 k4)) (Int.mul k3 k3))),
   Int.add acc.sc7  (Int.mul d2I (Int.add (Int.mul k2 k5) (Int.mul k3 k4))),
   Int.add acc.sc8  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k3 k5)) (Int.mul k4 k4))),
   Int.add acc.sc9  (Int.mul d2I (Int.mul k4 k5)),
   Int.add acc.sc10 (Int.mul dI (Int.mul k5 k5)),
   Nat.add acc.maj (Nat.mul d (Nat.mul sTot sTot))⟩

private lemma stepQs_core (B : ℕ) (acc : AccQs) (ap : AccQsP) (d sTot : ℕ)
    (r0H r1H k2 k3 k4 k5 : ℤ) (r0P r1P : P3)
    (h : AccQsInv B acc ap)
    (hr0H : r0P.IsHomogeneous 4) (hr1H : r1P.IsHomogeneous 4)
    (hkr0 : keval B r0P = r0H) (hkr1 : keval B r1P = r1H)
    (hL_le : polyL1 r0P + polyL1 r1P +
      81 * (k2.natAbs + k3.natAbs + k4.natAbs + k5.natAbs) ≤ 81 * sTot) :
    ∃ ap' : AccQsP, AccQsInv B (mkAccQsStep acc d sTot r0H r1H k2 k3 k4 k5) ap' := by
  obtain ⟨hu0,hu1,hu2,hm2,hm3,hm4,hm5,hm6,hs4,hs5,hs6,hs7,hs8,hs9,hs10,
    hgu0,hgu1,hgu2,hgm2,hgm3,hgm4,hgm5,hgm6,hl1,hnn⟩ := h
  set ap' : AccQsP :=
    ⟨ap.u0 + C (d : ℤ) * (r0P * r0P),
     ap.u1 + C (2 * (d : ℤ)) * (r0P * r1P),
     ap.u2 + C (d : ℤ) * (r1P * r1P),
     ap.m2 + C (2 * (d : ℤ)) * (C k2 * r0P),
     ap.m3 + C (2 * (d : ℤ)) * (C k3 * r0P + C k2 * r1P),
     ap.m4 + C (2 * (d : ℤ)) * (C k4 * r0P + C k3 * r1P),
     ap.m5 + C (2 * (d : ℤ)) * (C k5 * r0P + C k4 * r1P),
     ap.m6 + C (2 * (d : ℤ)) * (C k5 * r1P),
     ap.sc4 + (d : ℤ) * (k2 * k2),
     ap.sc5 + (2 * (d : ℤ)) * (k2 * k3),
     ap.sc6 + (d : ℤ) * (2 * (k2 * k4) + k3 * k3),
     ap.sc7 + (2 * (d : ℤ)) * (k2 * k5 + k3 * k4),
     ap.sc8 + (d : ℤ) * (2 * (k3 * k5) + k4 * k4),
     ap.sc9 + (2 * (d : ℤ)) * (k4 * k5),
     ap.sc10 + (d : ℤ) * (k5 * k5)⟩
  refine ⟨ap', ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hu0, hkr0, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hu1, hkr0, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hu2, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm2, hkr0, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm3, hkr0, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm4, hkr0, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm5, hkr0, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm6, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', hs4, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', hs5, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', hs6, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', hs7, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', hs8, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', hs9, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', hs10, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · exact hgu0.add (isHomog_C_mul _ (hr0H.mul hr0H))
  · exact hgu1.add (isHomog_C_mul _ (hr0H.mul hr1H))
  · exact hgu2.add (isHomog_C_mul _ (hr1H.mul hr1H))
  · exact hgm2.add (isHomog_C_mul _ (isHomog_C_mul _ hr0H))
  · exact hgm3.add (isHomog_C_mul _ ((isHomog_C_mul _ hr0H).add (isHomog_C_mul _ hr1H)))
  · exact hgm4.add (isHomog_C_mul _ ((isHomog_C_mul _ hr0H).add (isHomog_C_mul _ hr1H)))
  · exact hgm5.add (isHomog_C_mul _ ((isHomog_C_mul _ hr0H).add (isHomog_C_mul _ hr1H)))
  · exact hgm6.add (isHomog_C_mul _ (isHomog_C_mul _ hr1H))
  · have hda : (d : ℤ).natAbs = d := Int.natAbs_natCast d
    have hd2a : (2 * (d : ℤ)).natAbs = 2 * d := by exact_mod_cast Int.natAbs_natCast (2 * d)
    have h_u0 : polyL1 ap'.u0 ≤ polyL1 ap.u0 + d * (polyL1 r0P * polyL1 r0P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_u1 : polyL1 ap'.u1 ≤ polyL1 ap.u1 + 2 * d * (polyL1 r0P * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_u2 : polyL1 ap'.u2 ≤ polyL1 ap.u2 + d * (polyL1 r1P * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_m2 : polyL1 ap'.m2 ≤ polyL1 ap.m2 + 2 * d * (k2.natAbs * polyL1 r0P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a, polyL1_C_mul]
    have h_m3 : polyL1 ap'.m3 ≤ polyL1 ap.m3 + 2 * d * (k3.natAbs * polyL1 r0P + k2.natAbs * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m4 : polyL1 ap'.m4 ≤ polyL1 ap.m4 + 2 * d * (k4.natAbs * polyL1 r0P + k3.natAbs * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m5 : polyL1 ap'.m5 ≤ polyL1 ap.m5 + 2 * d * (k5.natAbs * polyL1 r0P + k4.natAbs * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m6 : polyL1 ap'.m6 ≤ polyL1 ap.m6 + 2 * d * (k5.natAbs * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a, polyL1_C_mul]
    have h_s4 : ap'.sc4.natAbs ≤ ap.sc4.natAbs + d * (k2.natAbs * k2.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda, Int.natAbs_mul]
    have h_s5 : ap'.sc5.natAbs ≤ ap.sc5.natAbs + 2 * d * (k2.natAbs * k3.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a, Int.natAbs_mul]
    have h_s6 : ap'.sc6.natAbs ≤ ap.sc6.natAbs + d * (2 * (k2.natAbs * k4.natAbs) + k3.natAbs * k3.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda]
      refine Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (by rw [Int.natAbs_mul])))
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    have h_s7 : ap'.sc7.natAbs ≤ ap.sc7.natAbs + 2 * d * (k2.natAbs * k5.natAbs + k3.natAbs * k4.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul, Int.natAbs_mul]))
    have h_s8 : ap'.sc8.natAbs ≤ ap.sc8.natAbs + d * (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda]
      refine Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (by rw [Int.natAbs_mul])))
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    have h_s9 : ap'.sc9.natAbs ≤ ap.sc9.natAbs + 2 * d * (k4.natAbs * k5.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a, Int.natAbs_mul]
    have h_s10 : ap'.sc10.natAbs ≤ ap.sc10.natAbs + d * (k5.natAbs * k5.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda, Int.natAbs_mul]
    set L : ℕ := polyL1 r0P + polyL1 r1P + 81 * (k2.natAbs + k3.natAbs + k4.natAbs + k5.natAbs)
    have hL2 : L * L ≤ 6561 * (sTot * sTot) := by
      have := Nat.mul_le_mul hL_le hL_le; linarith
    have hsq : d * (L * L) ≤ 6561 * (d * (sTot * sTot)) := by
      have := Nat.mul_le_mul_left d hL2; linarith
    have hL_id : L * L =
        polyL1 r0P * polyL1 r0P + 2 * (polyL1 r0P * polyL1 r1P) + polyL1 r1P * polyL1 r1P +
        81 * (2 * (k2.natAbs * polyL1 r0P) + 2 * (k3.natAbs * polyL1 r0P + k2.natAbs * polyL1 r1P) +
          2 * (k4.natAbs * polyL1 r0P + k3.natAbs * polyL1 r1P) +
          2 * (k5.natAbs * polyL1 r0P + k4.natAbs * polyL1 r1P) + 2 * (k5.natAbs * polyL1 r1P)) +
        6561 * (k2.natAbs * k2.natAbs + 2 * (k2.natAbs * k3.natAbs) +
          (2 * (k2.natAbs * k4.natAbs) + k3.natAbs * k3.natAbs) +
          2 * (k2.natAbs * k5.natAbs + k3.natAbs * k4.natAbs) +
          (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) +
          2 * (k4.natAbs * k5.natAbs) + k5.natAbs * k5.natAbs) := by
      dsimp only [L]; ring
    have hL_d : d * (L * L) =
        d * (polyL1 r0P * polyL1 r0P) + 2 * d * (polyL1 r0P * polyL1 r1P) + d * (polyL1 r1P * polyL1 r1P) +
        81 * (2 * d * (k2.natAbs * polyL1 r0P) + 2 * d * (k3.natAbs * polyL1 r0P + k2.natAbs * polyL1 r1P) +
          2 * d * (k4.natAbs * polyL1 r0P + k3.natAbs * polyL1 r1P) +
          2 * d * (k5.natAbs * polyL1 r0P + k4.natAbs * polyL1 r1P) + 2 * d * (k5.natAbs * polyL1 r1P)) +
        6561 * (d * (k2.natAbs * k2.natAbs) + 2 * d * (k2.natAbs * k3.natAbs) +
          d * (2 * (k2.natAbs * k4.natAbs) + k3.natAbs * k3.natAbs) +
          2 * d * (k2.natAbs * k5.natAbs + k3.natAbs * k4.natAbs) +
          d * (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) +
          2 * d * (k4.natAbs * k5.natAbs) + d * (k5.natAbs * k5.natAbs)) := by
      rw [hL_id]; ring
    simp only [mkAccQsStep, nat_add_eq, nat_mul_eq]
    clear hL_le hL2 hL_id hda hd2a
    omega
  · intro u v' w s
    have hprev := hnn u v' w s
    have hdiff : ap'.evalU u v' w s - ap.evalU u v' w s =
        (d : ℝ) * (reval u v' w r0P + reval u v' w r1P * s +
          (u + v' + w) ^ 4 * ((k2 : ℝ) * s ^ 2 + (k3 : ℝ) * s ^ 3 +
            (k4 : ℝ) * s ^ 4 + (k5 : ℝ) * s ^ 5)) ^ 2 := by
      simp only [AccQsP.evalU, ap', reval_add, reval_mul, reval_C]
      push_cast; ring
    have hsqnn : 0 ≤ (d : ℝ) * (reval u v' w r0P + reval u v' w r1P * s +
        (u + v' + w) ^ 4 * ((k2 : ℝ) * s ^ 2 + (k3 : ℝ) * s ^ 3 +
          (k4 : ℝ) * s ^ 4 + (k5 : ℝ) * s ^ 5)) ^ 2 := by positivity
    linarith

/-- **Block `Q_s` soundness**: `evalQsList` represents a homogeneous degree-8 `Vec13P` that is
`≥ 0` for all `s ∈ [-1, 1]` with `L¹` bounded by the returned majorant. -/
theorem evalQsList_sound (B W mask half : ℕ) (sqs : List QsSq) :
    ∃ v : Vec13P, v.homog8 ∧
      v.toVec13 B = (evalQsList (mkCtx2D B) W mask half sqs).1 ∧
      v.l1 ≤ (evalQsList (mkCtx2D B) W mask half sqs).2 ∧
      ∀ u v' w s : ℝ, -1 ≤ s → s ≤ 1 → 0 ≤ v.evalR u v' w s := by
  have hstep : ∀ (sq : QsSq) (acc : AccQs) (ap : AccQsP),
      AccQsInv B acc ap → ∃ ap' : AccQsP, AccQsInv B (stepQs (mkCtx2D B) W mask half acc sq) ap' := by
    intro sq acc ap h
    obtain ⟨c0, x0, h0⟩ : ∃ c x, nextLane sq.packed mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c1, x1, h1⟩ : ∃ c x, nextLane x0 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c2, x2, h2⟩ : ∃ c x, nextLane x1 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c3, x3, h3⟩ : ∃ c x, nextLane x2 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c4, x4, h4⟩ : ∃ c x, nextLane x3 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c5, x5, h5⟩ : ∃ c x, nextLane x4 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c6, x6, h6⟩ : ∃ c x, nextLane x5 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k2, x7, h7⟩ : ∃ c x, nextLane x6 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k3, x8, h8⟩ : ∃ c x, nextLane x7 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k4, x9, h9⟩ : ∃ c x, nextLane x8 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k5, x10, h10⟩ : ∃ c x, nextLane x9 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c11, x11, h11⟩ : ∃ c x, nextLane x10 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c12, x12, h12⟩ : ∃ c x, nextLane x11 mask half W = (c, x) := ⟨_, _, rfl⟩
    let ctx := mkCtx2D B
    let B0 := ctx.B; let B9 := ctx.B9
    let B2 := Nat.add B0 B0; let B9_2 := Nat.add B9 B9
    let sA := Nat.add (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
      (Nat.add (Int.natAbs c4) (Int.natAbs c5))
    let sB := Nat.add (Nat.add (Nat.add (Int.natAbs c6) (Int.natAbs k2)) (Nat.add (Int.natAbs k3) (Int.natAbs k4)))
      (Nat.add (Nat.add (Int.natAbs k5) (Int.natAbs c11)) (Int.natAbs c12))
    let sTot := Nat.add sA sB
    let d1 := Int.add (intShiftL c1 B0) (intShiftL c2 B9)
    let d2 := Int.add (Int.add (intShiftL c3 B2) (intShiftL c4 (Nat.add B0 B9))) (intShiftL c5 B9_2)
    let r0H := mulSAB2 ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)
    let r1H := mulSAB3 ctx (Int.add (Int.add (mulSAB ctx c6) (intShiftL c11 B0)) (intShiftL c12 B9))
    have heq : stepQs ctx W mask half acc sq =
        mkAccQsStep acc sq.d sTot r0H r1H k2 k3 k4 k5 := by
      unfold stepQs
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
      rfl
    rw [heq]
    set r0P : P3 := ((C c0 * SAB3 + (C c1 * V3 + C c2 * W3)) * SAB3 +
      (C c3 * V3 ^ 2 + C c4 * (V3 * W3) + C c5 * W3 ^ 2)) * SAB3 ^ 2
    set r1P : P3 := (C c6 * SAB3 + C c11 * V3 + C c12 * W3) * SAB3 ^ 3
    obtain ⟨hr0H, hr0L1⟩ := polyL1_qs_r0 c0 c1 c2 c3 c4 c5
    have hr1H : r1P.IsHomogeneous 4 :=
      (((isHomog_C_mul _ isHomog_SAB3).add (isHomog_C_mul _ isHomog_V3)).add
        (isHomog_C_mul _ isHomog_W3)).mul (isHomog_pow isHomog_SAB3 3)
    have hr1L1 := polyL1_lin_deg1_mul_sab3 c6 c11 c12
    have hkr0 : keval B r0P = r0H := by
      simp only [r0P, r0H, d1, d2, B0, B9, B2, B9_2, ctx, keval_add, keval_mul, keval_pow, keval_C,
        keval_V3, keval_W3, keval_SAB3, mulSAB2_eq, mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq,
        mkCtx2D_B9_eq, int_add_eq, nat_add_eq, pow_add, two_pow_nine_mul]
      ring
    have hkr1 : keval B r1P = r1H := by
      simp only [r1P, r1H, B0, B9, ctx, keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3,
        keval_SAB3, mulSAB3_eq, mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, two_pow_nine_mul]
    have hL_le : polyL1 r0P + polyL1 r1P +
        81 * (k2.natAbs + k3.natAbs + k4.natAbs + k5.natAbs) ≤ 81 * sTot := by
      dsimp only [r0P, r1P, sTot, sA, sB]
      simp only [nat_add_eq]
      omega
    exact stepQs_core B acc ap sq.d sTot r0H r1H k2 k3 k4 k5 r0P r1P h hr0H hr1H hkr0 hkr1 hL_le
  have hfold : ∀ (l : List QsSq) (acc : AccQs) (ap : AccQsP),
      AccQsInv B acc ap → ∃ ap' : AccQsP, AccQsInv B (l.foldl (stepQs (mkCtx2D B) W mask half) acc) ap' := by
    intro l
    induction l with
    | nil => intro acc ap h; exact ⟨ap, h⟩
    | cons sq rest ih =>
      intro acc ap h
      obtain ⟨ap', h'⟩ := hstep sq acc ap h
      exact ih _ ap' h'
  have hinit : AccQsInv B zeroAccQs ⟨0,0,0, 0,0,0,0,0, 0,0,0,0,0,0,0⟩ := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      by simp [polyL1_zero, zeroAccQs], fun u v' w s => by simp [AccQsP.evalU]⟩
  obtain ⟨ap, hu0,hu1,hu2,hm2,hm3,hm4,hm5,hm6,hs4,hs5,hs6,hs7,hs8,hs9,hs10,
    hgu0,hgu1,hgu2,hgm2,hgm3,hgm4,hgm5,hgm6,hl1,hnn⟩ := hfold sqs zeroAccQs _ hinit
  refine ⟨ap.toVec13P, ?_, ?_, ?_, ?_⟩
  · have hS4 := isHomog_pow isHomog_SAB3 4
    have hS8 := isHomog_pow isHomog_SAB3 8
    have hU2 := hgu2.add (hgm2.mul hS4)
    have hU3 := hgm3.mul hS4
    have hU4 := (hgm4.mul hS4).add (isHomog_C_mul ap.sc4 hS8)
    have hU5 := (hgm5.mul hS4).add (isHomog_C_mul ap.sc5 hS8)
    have hU6 := (hgm6.mul hS4).add (isHomog_C_mul ap.sc6 hS8)
    have hU7 := isHomog_C_mul ap.sc7 hS8
    have hU8 := isHomog_C_mul ap.sc8 hS8
    have hU9 := isHomog_C_mul ap.sc9 hS8
    have hU10 := isHomog_C_mul ap.sc10 hS8
    exact ⟨hgu0, hgu1, isHomog_sub hU2 hgu0, isHomog_sub hU3 hgu1, isHomog_sub hU4 hU2,
      isHomog_sub hU5 hU3, isHomog_sub hU6 hU4, isHomog_sub hU7 hU5, isHomog_sub hU8 hU6,
      isHomog_sub hU9 hU7, isHomog_sub hU10 hU8, hU9.neg, hU10.neg⟩
  · simp only [evalQsList, AccQsP.toVec13P, Vec13P.toVec13, keval_add, keval_sub, keval_neg,
      keval_mul, keval_pow, keval_C, keval_SAB3, mulSAB4_eq, mulSAB8_eq, int_add_eq, int_sub_eq,
      int_neg_eq, hu0, hu1, hu2, hm2, hm3, hm4, hm5, hm6, hs4, hs5, hs6, hs7, hs8, hs9, hs10]
  · unfold Vec13P.l1 AccQsP.toVec13P evalQsList
    dsimp only
    have hS4 : polyL1 (SAB3 ^ 4) ≤ 81 := polyL1_SAB3_pow 4
    have hS8 : polyL1 (SAB3 ^ 8) ≤ 6561 := polyL1_SAB3_pow 8
    have lm : ∀ P : P3, polyL1 (P * SAB3 ^ 4) ≤ 81 * polyL1 P := fun P =>
      (polyL1_mul P _).trans (by have := Nat.mul_le_mul_left (polyL1 P) hS4; linarith)
    have ls : ∀ c : ℤ, polyL1 (C c * SAB3 ^ 8) ≤ 6561 * c.natAbs := fun c => by
      rw [polyL1_C_mul]; have := Nat.mul_le_mul_left c.natAbs hS8; linarith
    set U0 := ap.u0; set U1 := ap.u1; set U2 := ap.u2 + ap.m2 * SAB3 ^ 4
    set U3 := ap.m3 * SAB3 ^ 4
    set U4 := ap.m4 * SAB3 ^ 4 + C ap.sc4 * SAB3 ^ 8
    set U5 := ap.m5 * SAB3 ^ 4 + C ap.sc5 * SAB3 ^ 8
    set U6 := ap.m6 * SAB3 ^ 4 + C ap.sc6 * SAB3 ^ 8
    set U7 := C ap.sc7 * SAB3 ^ 8; set U8 := C ap.sc8 * SAB3 ^ 8
    set U9 := C ap.sc9 * SAB3 ^ 8; set U10 := C ap.sc10 * SAB3 ^ 8
    have e2 := polyL1_sub U2 U0; have e3 := polyL1_sub U3 U1; have e4 := polyL1_sub U4 U2
    have e5 := polyL1_sub U5 U3; have e6 := polyL1_sub U6 U4; have e7 := polyL1_sub U7 U5
    have e8 := polyL1_sub U8 U6; have e9 := polyL1_sub U9 U7; have e10 := polyL1_sub U10 U8
    have e11 := polyL1_neg U9; have e12 := polyL1_neg U10
    have u2b := (polyL1_add ap.u2 (ap.m2 * SAB3 ^ 4)).trans (Nat.add_le_add_left (lm ap.m2) _)
    have u3b := lm ap.m3
    have u4b := (polyL1_add (ap.m4 * SAB3 ^ 4) (C ap.sc4 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m4) (ls ap.sc4))
    have u5b := (polyL1_add (ap.m5 * SAB3 ^ 4) (C ap.sc5 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m5) (ls ap.sc5))
    have u6b := (polyL1_add (ap.m6 * SAB3 ^ 4) (C ap.sc6 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m6) (ls ap.sc6))
    have u7b := ls ap.sc7; have u8b := ls ap.sc8; have u9b := ls ap.sc9; have u10b := ls ap.sc10
    dsimp only [U0, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10] at e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 hl1 ⊢
    simp only [nat_mul_eq]
    omega
  · intro u v' w s hs1 hs2
    have h1ms2 : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hmul : ap.toVec13P.evalR u v' w s = (1 - s ^ 2) * ap.evalU u v' w s := by
      simp only [AccQsP.toVec13P, AccQsP.evalU, Vec13P.evalR, reval_add, reval_sub, reval_neg,
        reval_mul, reval_pow, reval_C, reval_SAB3]
      ring
    rw [hmul]
    exact mul_nonneg h1ms2 (hnn u v' w s)

/-! ## Pure-2D Blocks `Q_{uv}`, `Q_{vw}`, `Q_{wu}` Soundness -/

private lemma polyL1_q2d_p (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℤ) :
    let d1 : P3 := C c1 * W3 + C c2 * V3
    let d2 : P3 := C c3 * W3 ^ 2 + C c4 * (V3 * W3) + C c5 * V3 ^ 2
    let d3 : P3 := C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3) + C c9 * V3 ^ 3
    let pH : P3 := ((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3
    pH.IsHomogeneous 3 ∧
    polyL1 pH ≤ 27 * (c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs + c4.natAbs +
      c5.natAbs + c6.natAbs + c7.natAbs + c8.natAbs + c9.natAbs) := by
  intro d1 d2 d3 pH
  have hV := isHomog_V3; have hW := isHomog_W3; have hS := isHomog_SAB3
  have hd1 : d1.IsHomogeneous 1 := (isHomog_C_mul _ hW).add (isHomog_C_mul _ hV)
  have hd2 : d2.IsHomogeneous 2 :=
    ((isHomog_C_mul _ (isHomog_pow hW 2)).add (isHomog_C_mul _ (hV.mul hW))).add
      (isHomog_C_mul _ (isHomog_pow hV 2))
  have hd3 : d3.IsHomogeneous 3 :=
    (((isHomog_C_mul _ (isHomog_pow hW 3)).add (isHomog_C_mul _ (hV.mul (isHomog_pow hW 2)))).add
      (isHomog_C_mul _ ((isHomog_pow hV 2).mul hW))).add (isHomog_C_mul _ (isHomog_pow hV 3))
  have hh2 : ((C c0 * SAB3 + d1) * SAB3 + d2).IsHomogeneous 2 :=
    (((isHomog_C_mul _ hS).add hd1).mul hS).add hd2
  refine ⟨(hh2.mul hS).add hd3, ?_⟩
  have l_d1 : polyL1 d1 ≤ c1.natAbs + c2.natAbs := by
    dsimp only [d1]
    have := polyL1_add (C c1 * W3) (C c2 * V3)
    have h1 : polyL1 (C c1 * W3) = c1.natAbs := by rw [polyL1_C_mul, W3, polyL1_X, mul_one]
    have h2 : polyL1 (C c2 * V3) = c2.natAbs := by rw [polyL1_C_mul, V3, polyL1_X, mul_one]
    omega
  have l_d2 : polyL1 d2 ≤ c3.natAbs + c4.natAbs + c5.natAbs := by
    dsimp only [d2]
    have h1 := polyL1_add (C c3 * W3 ^ 2 + C c4 * (V3 * W3)) (C c5 * V3 ^ 2)
    have h2 := polyL1_add (C c3 * W3 ^ 2) (C c4 * (V3 * W3))
    have e3 : polyL1 (C c3 * W3 ^ 2) ≤ c3.natAbs := by simpa using polyL1_C_mul_VW c3 0 2
    have e4 : polyL1 (C c4 * (V3 * W3)) ≤ c4.natAbs := by simpa using polyL1_C_mul_VW c4 1 1
    have e5 : polyL1 (C c5 * V3 ^ 2) ≤ c5.natAbs := by simpa using polyL1_C_mul_VW c5 2 0
    omega
  have l_d3 : polyL1 d3 ≤ c6.natAbs + c7.natAbs + c8.natAbs + c9.natAbs := by
    dsimp only [d3]
    have h1 := polyL1_add (C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3)) (C c9 * V3 ^ 3)
    have h2 := polyL1_add (C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2)) (C c8 * (V3 ^ 2 * W3))
    have h3 := polyL1_add (C c6 * W3 ^ 3) (C c7 * (V3 * W3 ^ 2))
    have e6 : polyL1 (C c6 * W3 ^ 3) ≤ c6.natAbs := by simpa using polyL1_C_mul_VW c6 0 3
    have e7 : polyL1 (C c7 * (V3 * W3 ^ 2)) ≤ c7.natAbs := by simpa using polyL1_C_mul_VW c7 1 2
    have e8 : polyL1 (C c8 * (V3 ^ 2 * W3)) ≤ c8.natAbs := by simpa using polyL1_C_mul_VW c8 2 1
    have e9 : polyL1 (C c9 * V3 ^ 3) ≤ c9.natAbs := by simpa using polyL1_C_mul_VW c9 3 0
    omega
  have l_c0 := polyL1_C_mul_SAB3 c0
  have l1 : polyL1 (C c0 * SAB3 + d1) ≤ 3 * c0.natAbs + polyL1 d1 :=
    (polyL1_add _ _).trans (Nat.add_le_add_right l_c0 _)
  have l2 : polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) ≤ 3 * polyL1 (C c0 * SAB3 + d1) + polyL1 d2 := by
    have := polyL1_add ((C c0 * SAB3 + d1) * SAB3) d2
    have := (polyL1_mul (C c0 * SAB3 + d1) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 (C c0 * SAB3 + d1)) polyL1_SAB3)
    omega
  have l3 : polyL1 pH ≤ 3 * polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) + polyL1 d3 := by
    dsimp only [pH]
    have := polyL1_add (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3) d3
    have := (polyL1_mul ((C c0 * SAB3 + d1) * SAB3 + d2) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2)) polyL1_SAB3)
    omega
  omega

/-- **2D block soundness**: `evalQ2DList` represents a homogeneous degree-6 polynomial `P : P3`
that is pointwise `≥ 0` on `ℝ³` with `polyL1 P ≤ (evalQ2DList ...).2`. -/
theorem evalQ2DList_sound (B W mask half : ℕ) (sqs : List Q2DSq) :
    ∃ P : P3, P.IsHomogeneous 6 ∧
      keval B P = (evalQ2DList (mkCtx2D B) W mask half sqs).1 ∧
      polyL1 P ≤ (evalQ2DList (mkCtx2D B) W mask half sqs).2 ∧
      ∀ u v' w : ℝ, 0 ≤ reval u v' w P := by
  have hstep : ∀ (sq : Q2DSq) (acc : ℤ × ℕ) (P : P3),
      P.IsHomogeneous 6 → keval B P = acc.1 → polyL1 P ≤ 729 * acc.2 →
      (∀ u v' w : ℝ, 0 ≤ reval u v' w P) →
      ∃ P' : P3, P'.IsHomogeneous 6 ∧
        keval B P' = (stepQ2D (mkCtx2D B) W mask half acc sq).1 ∧
        polyL1 P' ≤ 729 * (stepQ2D (mkCtx2D B) W mask half acc sq).2 ∧
        ∀ u v' w : ℝ, 0 ≤ reval u v' w P' := by
    intro sq acc P hH hK hL hN
    obtain ⟨c0, x0, h0⟩ : ∃ c x, nextLane sq.packed mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c1, x1, h1⟩ : ∃ c x, nextLane x0 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c2, x2, h2⟩ : ∃ c x, nextLane x1 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c3, x3, h3⟩ : ∃ c x, nextLane x2 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c4, x4, h4⟩ : ∃ c x, nextLane x3 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c5, x5, h5⟩ : ∃ c x, nextLane x4 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c6, x6, h6⟩ : ∃ c x, nextLane x5 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c7, x7, h7⟩ : ∃ c x, nextLane x6 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c8, x8, h8⟩ : ∃ c x, nextLane x7 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c9, x9, h9⟩ : ∃ c x, nextLane x8 mask half W = (c, x) := ⟨_, _, rfl⟩
    let ctx := mkCtx2D B
    let B0 := ctx.B; let B9 := ctx.B9
    let B2 := Nat.add B0 B0; let B3 := Nat.add B2 B0
    let B9_2 := Nat.add B9 B9; let B9_3 := Nat.add B9_2 B9
    let sTot := Nat.add
      (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
      (Nat.add (Nat.add (Int.natAbs c4) (Int.natAbs c5))
        (Nat.add (Nat.add (Int.natAbs c6) (Int.natAbs c7)) (Nat.add (Int.natAbs c8) (Int.natAbs c9))))
    let d1 := Int.add (intShiftL c1 B9) (intShiftL c2 B0)
    let d2 := Int.add (Int.add (intShiftL c3 B9_2) (intShiftL c4 (Nat.add B0 B9))) (intShiftL c5 B2)
    let d3 := Int.add
      (Int.add (intShiftL c6 B9_3) (intShiftL c7 (Nat.add B0 B9_2)))
      (Int.add (intShiftL c8 (Nat.add B2 B9)) (intShiftL c9 B3))
    let pHVal := Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)) d3
    have heq : stepQ2D ctx W mask half acc sq =
        (Int.add acc.1 (Int.mul (Int.ofNat sq.d) (Int.mul pHVal pHVal)),
         Nat.add acc.2 (Nat.mul sq.d (Nat.mul sTot sTot))) := by
      unfold stepQ2D
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
      rfl
    rw [heq]
    set d1P : P3 := C c1 * W3 + C c2 * V3
    set d2P : P3 := C c3 * W3 ^ 2 + C c4 * (V3 * W3) + C c5 * V3 ^ 2
    set d3P : P3 := C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3) + C c9 * V3 ^ 3
    set pH : P3 := ((C c0 * SAB3 + d1P) * SAB3 + d2P) * SAB3 + d3P
    set P' : P3 := P + C (sq.d : ℤ) * (pH * pH)
    obtain ⟨hpH, hpL1⟩ := polyL1_q2d_p c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
    have hkp : keval B pH = pHVal := by
      simp only [pH, d1P, d2P, d3P, pHVal, d1, d2, d3, B0, B9, B2, B3, B9_2, B9_3, ctx,
        keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3, keval_SAB3,
        mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, nat_add_eq, pow_add, two_pow_nine_mul]
      ring
    refine ⟨P', hH.add (isHomog_C_mul _ (hpH.mul hpH)), ?_, ?_, ?_⟩
    · simp only [P', keval_add, keval_mul, keval_C, hK, hkp, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
    · have hda : (sq.d : ℤ).natAbs = sq.d := Int.natAbs_natCast sq.d
      have h1 : polyL1 P' ≤ polyL1 P + sq.d * (polyL1 pH * polyL1 pH) := by
        refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
        rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
      have hpL1' : polyL1 pH ≤ 27 * sTot := by
        dsimp only [pH, d1P, d2P, d3P, sTot]; simp only [nat_add_eq]; omega
      have h2 : polyL1 pH * polyL1 pH ≤ 729 * (sTot * sTot) := by
        have := Nat.mul_le_mul hpL1' hpL1'; linarith
      have h3 : sq.d * (polyL1 pH * polyL1 pH) ≤ 729 * (sq.d * (sTot * sTot)) := by
        have := Nat.mul_le_mul_left sq.d h2; linarith
      simp only [nat_add_eq, nat_mul_eq]
      linarith
    · intro u v' w
      simp only [P', reval_add, reval_mul, reval_C]
      push_cast
      have := hN u v' w
      have hsq : 0 ≤ (sq.d : ℝ) * (reval u v' w pH * reval u v' w pH) := by
        have : reval u v' w pH * reval u v' w pH = (reval u v' w pH) ^ 2 := by ring
        rw [this]; positivity
      linarith
  have hfold : ∀ (l : List Q2DSq) (acc : ℤ × ℕ) (P : P3),
      P.IsHomogeneous 6 → keval B P = acc.1 → polyL1 P ≤ 729 * acc.2 →
      (∀ u v' w : ℝ, 0 ≤ reval u v' w P) →
      ∃ P' : P3, P'.IsHomogeneous 6 ∧
        keval B P' = (l.foldl (stepQ2D (mkCtx2D B) W mask half) acc).1 ∧
        polyL1 P' ≤ 729 * (l.foldl (stepQ2D (mkCtx2D B) W mask half) acc).2 ∧
        ∀ u v' w : ℝ, 0 ≤ reval u v' w P' := by
    intro l
    induction l with
    | nil => intro acc P hH hK hL hN; exact ⟨P, hH, hK, hL, hN⟩
    | cons sq rest ih =>
      intro acc P hH hK hL hN
      obtain ⟨P', hH', hK', hL', hN'⟩ := hstep sq acc P hH hK hL hN
      exact ih _ P' hH' hK' hL' hN'
  obtain ⟨P, hH, hK, hL, hN⟩ := hfold sqs (0, 0) 0 (isHomogeneous_zero _ _ _) rfl
    (by simp [polyL1_zero]) (fun _ _ _ => by simp)
  exact ⟨P, hH, hK, hL, hN⟩

end YuQ9.Cert.Poly3D


