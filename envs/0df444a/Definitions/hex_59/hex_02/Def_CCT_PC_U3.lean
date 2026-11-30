-- Prove2me | Definitions.hex_59.hex_02.Def_CCT_PC_U3
-- name    : CCT_PC_U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:34:47.227156+00:00
-- url     : https://prove2.me/theorems/5902b54b-f271-54b3-a090-458f62a72747
-- title:
--   Plain compilation of the flow-oracle reduction, support unit 3
-- statement:
--   Support unit 3 of the verified compilation of the rooted reduction into a plain word program, used to prove `compile_flow_oracle`: each oracle call is replaced by a nested run of a given fixed-pair flow program inside a dictionary-based virtual machine. It bundles the Lean modules `PCDW_Fin1`, `PCDW_Fin2`, `PCDW_Fin`, `PCDW_1`, `PCDW_3`, `PCDW_5`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1 (Theorem 1.1: each oracle call replaced by a fixed-pair flow algorithm) and Section 4; verified plain-program implementation.

import Definitions.hex_45.hex_cf.Def_CCT_PC_U2

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wf_toInt_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  have hk' : (k : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hk
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem wf_nat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt.toNat = k := by
  rw [wf_toInt_ofNat hW hk]; simp

theorem wf_sub (hW : 1 ≤ W) {a b : ℕ} (ha : a < 2 ^ (W - 1)) (hb : b < 2 ^ (W - 1)) :
    (BitVec.ofNat W a - BitVec.ofNat W b).toInt = (a : ℤ) - b := by
  rw [toInt_sub_same_sign, wf_toInt_ofNat hW ha, wf_toInt_ofNat hW hb]
  rw [wf_toInt_ofNat hW ha, wf_toInt_ofNat hW hb]; omega

theorem wf_succ (k : ℕ) : BitVec.ofNat W k + BitVec.ofNat W 1 = BitVec.ofNat W (k + 1) :=
  (BitVec.ofNat_add k 1).symm

theorem wf_ofInt_nat (k : ℕ) : BitVec.ofInt W (k : ℤ) = BitVec.ofNat W k := BitVec.ofInt_natCast W k

theorem wf_cons {s : HS} {r : List HS} {A A1 : St W} {t1 c2 : ℕ} {P : St W → Prop}
    (h1 : HExec O s A t1 [] A1) (h2 : Runs O (seqs r) A1 c2 P) :
    Runs O (seqs (s :: r)) A (t1 + c2) P := by
  obtain ⟨t2, A2, E2, p, ht⟩ := h2
  exact ⟨t1 + t2, A2, HExec.seqs_cons h1 E2, p, by omega⟩

theorem wf_consR {s : HS} {r : List HS} {A : St W} {c1 c2 : ℕ} {P1 P : St W → Prop}
    (h1 : Runs O s A c1 P1) (h2 : ∀ A1, P1 A1 → Runs O (seqs r) A1 c2 P) :
    Runs O (seqs (s :: r)) A (c1 + c2) P := Runs.seq h1 h2

theorem wf_nil {A : St W} {P : St W → Prop} (h : P A) : Runs O (seqs []) A 0 P :=
  ⟨0, A, HExec.seqs_nil A, h, le_rfl⟩

theorem wf_setv_same (A : St W) (x : Fin NV) : A.setv x (A.v x) = A := by
  cases A; simp [St.setv]

theorem wf_ite_add (x y d : Fin NV) (A : St W) :
    Runs O (.ite d (.add x x y) .skip) A 5
      (· = A.setv x (if (A.v d).toInt < 0 then A.v x + A.v y else A.v x)) := by
  by_cases h : (A.v d).toInt < 0
  · exact (Runs.iteT' h (Runs.prim (HExec.add x x y A))).mono (by norm_num)
      (fun B hB => by rw [hB, if_pos h])
  · exact (Runs.iteF' h (Runs.skip A)).mono le_rfl (fun B hB => by rw [hB, if_neg h, wf_setv_same])

theorem wf_cons_ite (x y d : Fin NV) {r : List HS} {A : St W} {c2 : ℕ} {P : St W → Prop}
    (h2 : Runs O (seqs r) (A.setv x (if (A.v d).toInt < 0 then A.v x + A.v y else A.v x)) c2 P) :
    Runs O (seqs (.ite d (.add x x y) .skip :: r)) A (5 + c2) P :=
  Runs.seq (wf_ite_add x y d A) (fun A1 h => by subst h; exact h2)

theorem wf_sumIn_succ (as : List IntegerArc) (X : Finset ℕ) (k : ℕ) (hk : k < as.length) :
    sumIn (as.take (k + 1)) X = sumIn (as.take k) X +
      (if as[k].tail ∉ X ∧ as[k].head ∈ X then as[k].capacity else 0) := by
  unfold sumIn
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem wf_sumOut_succ (as : List IntegerArc) (Y : Finset ℕ) (k : ℕ) (hk : k < as.length) :
    sumOut (as.take (k + 1)) Y = sumOut (as.take k) Y +
      (if as[k].tail ∈ Y ∧ as[k].head ∉ Y then as[k].capacity else 0) := by
  unfold sumOut
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem wf_sumIn_le (as : List IntegerArc) (X : Finset ℕ) :
    sumIn as X ≤ (as.map IntegerArc.capacity).sum := by
  unfold sumIn
  induction as with
  | nil => simp
  | cons e r ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega

theorem wf_sumOut_le (as : List IntegerArc) (Y : Finset ℕ) :
    sumOut as Y ≤ (as.map IntegerArc.capacity).sum := by
  unfold sumOut
  induction as with
  | nil => simp
  | cons e r ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega

theorem wf_cap_take (as : List IntegerArc) (k : ℕ) :
    ((as.take k).map IntegerArc.capacity).sum ≤ (as.map IntegerArc.capacity).sum := by
  have := congrArg (fun l => (l.map IntegerArc.capacity).sum) (List.take_append_drop k as)
  simp only [List.map_append, List.sum_append] at this; omega

def wf_body1 : HS :=
  seqs [ .eget fT fP, .add fP fP fONE, .eget fH fP, .add fP fP fONE,
      .eget fC fP, .add fP fP fONE,
      .aget fXT aX fT, .aget fXH aX fH, .sub fD fXT fXH, .ite fD (.add fSX fSX fC) .skip,
      .aget fXT aY fT, .aget fXH aY fH, .sub fD fXH fXT, .ite fD (.add fSY fSY fC) .skip,
      .add fK fK fONE ]

def wf_Inv1 (A : St W) (as : List IntegerArc) (X Y : Finset ℕ) (k : ℕ) (S : St W) : Prop :=
  S.a = A.a ∧ S.e = A.e ∧ S.v wN = A.v wN ∧ S.v wL = A.v wL ∧ S.v wM = A.v wM ∧
  S.v fONE = BitVec.ofNat W 1 ∧ S.v fP = BitVec.ofNat W (3 + 3 * k) ∧
  S.v fK = BitVec.ofNat W k - BitVec.ofNat W as.length ∧
  S.v fSX = BitVec.ofNat W (sumIn (as.take k) X) ∧ S.v fSY = BitVec.ofNat W (sumOut (as.take k) Y)

theorem wf_bit_cond (hW : 1 ≤ W) (h2 : 2 ≤ 2 ^ (W - 1)) (P Q : Prop) [Decidable P] [Decidable Q] :
    (BitVec.ofNat W (if P then 1 else 0) - BitVec.ofNat W (if Q then 1 else 0)).toInt < 0 ↔
      ¬ P ∧ Q := by
  rw [wf_sub hW (by split_ifs <;> omega) (by split_ifs <;> omega)]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem wf_step1 (hW : 1 ≤ W) (A : St W) (n : ℕ) (as : List IntegerArc) (X Y : Finset ℕ)
    (he : ∀ j (h : j < as.length), A.e (3 + 3 * j) = BitVec.ofNat W as[j].tail ∧
      A.e (4 + 3 * j) = BitVec.ofNat W as[j].head ∧ A.e (5 + 3 * j) = BitVec.ofNat W as[j].capacity)
    (hlt : ∀ e ∈ as, e.tail < n ∧ e.head < n)
    (hX : ∀ v < n, A.a aX v = BitVec.ofNat W (if v ∈ X then 1 else 0))
    (hY : ∀ v < n, A.a aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0))
    (hn : Win W n) (hcap : (as.map IntegerArc.capacity).sum < 2 ^ (W - 2))
    (hL : 3 + 3 * as.length + n + 1 < 2 ^ (W - 1))
    (k : ℕ) (hk : k < as.length) (S : St W) (hS : wf_Inv1 A as X Y k S) :
    Runs O wf_body1 S 139 (wf_Inv1 A as X Y (k + 1)) := by
  obtain ⟨ha, hee, hN, hLv, hM, h1, hp, hK, hsx, hsy⟩ := hS
  obtain ⟨et, eh, ec⟩ := he k hk
  obtain ⟨ltt, lth⟩ := hlt as[k] (List.getElem_mem hk)
  have hW2 : 2 ^ (W - 2) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwin : ∀ i, i ≤ n → Win W i := fun i hi => by unfold Win at hn ⊢; omega
  have sx_le : sumIn (as.take k) X < 2 ^ (W - 2) :=
    lt_of_le_of_lt ((wf_sumIn_le _ X).trans (wf_cap_take as k)) hcap
  have sy_le : sumOut (as.take k) Y < 2 ^ (W - 2) :=
    lt_of_le_of_lt ((wf_sumOut_le _ Y).trans (wf_cap_take as k)) hcap
  have sx1 := wf_sumIn_le (as.take (k + 1)) X
  have sy1 := wf_sumOut_le (as.take (k + 1)) Y
  have ct1 := wf_cap_take as (k + 1)
  have hcapk : as[k].capacity ≤ (as.map IntegerArc.capacity).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hk))
  have h2 : 2 ≤ 2 ^ (W - 1) := by omega
  have hA := cA_le aX
  have hB := cA_le aY
  have q0 : (3 + 3 * k) < 2 ^ (W - 1) := by omega
  have q1 : (3 + 3 * k + 1) < 2 ^ (W - 1) := by omega
  have q2 : (3 + 3 * k + 1 + 1) < 2 ^ (W - 1) := by omega
  have r0 := wf_toInt_ofNat hW q0
  have r1 := wf_toInt_ofNat hW q1
  have r2 := wf_toInt_ofNat hW q2
  have n0 := wf_nat hW q0
  have n1 := wf_nat hW q1
  have n2 := wf_nat hW q2
  simp only [fP, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM] at hp h1 hK hsx hsy hN hLv hM
  have eh' : A.e (3 + 3 * k + 1) = BitVec.ofNat W as[k].head := by
    rw [show 3 + 3 * k + 1 = 4 + 3 * k by ring]; exact eh
  have ec' : A.e (3 + 3 * k + 1 + 1) = BitVec.ofNat W as[k].capacity := by
    rw [show 3 + 3 * k + 1 + 1 = 5 + 3 * k by ring]; exact ec
  have rt := wf_toInt_ofNat hW (show as[k].tail < 2 ^ (W - 1) by omega)
  have rh := wf_toInt_ofNat hW (show as[k].head < 2 ^ (W - 1) by omega)
  have xt := hX _ ltt
  have xh := hX _ lth
  have yt := hY _ ltt
  have yh := hY _ lth
  simp only [aX, aY] at xt xh yt yh
  have wt := hwin _ ltt.le
  have wh := hwin _ lth.le
  refine Runs.mono (P := wf_Inv1 A as X Y (k + 1))
    (wf_cons (HExec.eget _ _ _ ?g1) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.eget _ _ _ ?g2) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.eget _ _ _ ?g3) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.aget _ _ _ _ ?g4 ?g5) <| wf_cons (HExec.aget _ _ _ _ ?g6 ?g7) <|
      wf_cons (HExec.sub _ _ _ _) <| wf_cons_ite _ _ _ <|
      wf_cons (HExec.aget _ _ _ _ ?g8 ?g9) <| wf_cons (HExec.aget _ _ _ _ ?g10 ?g11) <|
      wf_cons (HExec.sub _ _ _ _) <| wf_cons_ite _ _ _ <|
      wf_cons (HExec.add _ _ _ _) <| wf_nil ?post)
    ?cost (fun _ h => h)
  case g1 => simp [fP, hp, r0]; omega
  case g2 => simp [fP, fT, fONE, hp, h1, wf_succ, r1]; omega
  case g3 => simp [fP, fT, fH, fONE, hp, h1, wf_succ, r2]; omega
  case g4 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g5 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wt
  case g6 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g7 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wh
  case g8 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g9 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wt
  case g10 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g11 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wh
  case post =>
    unfold wf_Inv1
    refine ⟨by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hN], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hLv],
      by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hM], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh], ?_, ?_, ?_, ?_⟩
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
      congr 1
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hK]
      rw [← wf_succ k]; abel
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hsx, -BitVec.toInt_sub]
      simp only [wf_bit_cond hW h2, wf_sumIn_succ _ _ _ hk]
      split_ifs <;> simp [BitVec.ofNat_add]
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hsy, -BitVec.toInt_sub]
      simp only [wf_bit_cond hW h2, wf_sumOut_succ _ _ _ hk]
      split_ifs <;> simp_all [BitVec.ofNat_add]
  case cost =>
    generalize cA aX = ca at *
    generalize cA aY = cb at *
    omega

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def wf_bodyY : HS :=
  seqs [ .aget fXT aY fV, .sub fB fONE fXT, .eset fP fB, .add fP fP fONE,
    .add fV fV fONE, .add fK fK fONE ]

def wf_bodyX : HS :=
  seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE,
    .add fV fV fONE, .add fK fK fONE ]

def wf_Inv2 (a0 : Fin NA → ℕ → BitVec W) (e0 : ℕ → BitVec W) (bit : ℕ → BitVec W)
    (n L k : ℕ) (S : St W) : Prop :=
  S.a = a0 ∧ S.v fONE = BitVec.ofNat W 1 ∧ S.v fP = BitVec.ofNat W (L + k) ∧
  S.v fV = BitVec.ofNat W k ∧ S.v fK = BitVec.ofNat W k - BitVec.ofNat W n ∧
  ∀ j, S.e j = if L ≤ j ∧ j < L + k then bit (j - L) else e0 j

theorem wf_e_step (e0 e1 : ℕ → BitVec W) (bit : ℕ → BitVec W) (L k : ℕ)
    (h : ∀ j, e1 j = if L ≤ j ∧ j < L + k then bit (j - L) else e0 j) (j : ℕ) :
    (if j = L + k then bit k else e1 j) =
      if L ≤ j ∧ j < L + (k + 1) then bit (j - L) else e0 j := by
  rw [h j]
  by_cases hj : j = L + k
  · subst hj; simp
  · rw [if_neg hj]
    by_cases h1 : L ≤ j ∧ j < L + k
    · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
    · rw [if_neg h1, if_neg (by omega)]

theorem wf_stepY (hW : 1 ≤ W) (a0 : Fin NA → ℕ → BitVec W) (e0 : ℕ → BitVec W) (n L : ℕ)
    (Y : Finset ℕ) (hY : ∀ v < n, a0 aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0))
    (hn : Win W n) (hL : L + n + 1 < 2 ^ (W - 1)) (k : ℕ) (hk : k < n) (S : St W)
    (hS : wf_Inv2 a0 e0 (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0))
      n L k S) :
    Runs O wf_bodyY S 40 (wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) n L (k + 1)) := by
  obtain ⟨ha, h1, hp, hv, hK, hE⟩ := hS
  have hwk : Win W k := by unfold Win at hn ⊢; omega
  have tk := wf_toInt_ofNat hW (show k < 2 ^ (W - 1) by omega)
  have nk := wf_nat hW (show k < 2 ^ (W - 1) by omega)
  have tp := wf_toInt_ofNat hW (show L + k < 2 ^ (W - 1) by omega)
  have np := wf_nat hW (show L + k < 2 ^ (W - 1) by omega)
  have yk := hY k hk
  have hB := cA_le aY
  simp only [fP, fXT, fK, fONE, fD, fV, fB, aY] at hp h1 hK hv yk
  refine Runs.mono (P := wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) n L (k + 1))
    (wf_cons (HExec.aget _ _ _ _ ?g1 ?g2) <| wf_cons (HExec.sub _ _ _ _) <|
      wf_cons (HExec.eset _ _ _ ?g3) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.add _ _ _ _) <| wf_cons (HExec.add _ _ _ _) <| wf_nil ?post) ?cost (fun _ h => h)
  case g1 => simp [fV, hv, tk]
  case g2 => simpa [fV, St.nat, hv, nk] using hwk
  case g3 => (simp [fP, fV, fXT, fB, hp, tp]) <;> omega
  case cost => generalize cA aY = cb at *; omega
  case post =>
    refine ⟨by simp [ha], by simp [fONE, fXT, fB, fP, fV, fK, h1], ?_, ?_, ?_, ?_⟩
    · (simp [fONE, fXT, fB, fP, fV, fK, h1, hp, wf_succ]) <;> congr 1
    · simp [fONE, fXT, fB, fP, fV, fK, h1, hv, wf_succ]
    · simp [fONE, fXT, fB, fP, fV, fK, h1, hK]; rw [← wf_succ k]; abel
    · intro j
      have := wf_e_step e0 S.e
        (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) L k hE j
      simp only [St.sete_e, St.setv_e] at this ⊢
      rw [← this]
      simp only [St.nat, St.setv_v, fP, fB, fXT, fV, fONE]
      simp [hp, np, h1, hv, nk, ha, yk, hk, aY]
      by_cases hy : k ∈ Y <;> simp [hy]

theorem wf_stepX (hW : 1 ≤ W) (a0 : Fin NA → ℕ → BitVec W) (e0 : ℕ → BitVec W) (n L : ℕ)
    (X : Finset ℕ) (hX : ∀ v < n, a0 aX v = BitVec.ofNat W (if v ∈ X then 1 else 0))
    (hn : Win W n) (hL : L + n + 1 < 2 ^ (W - 1)) (k : ℕ) (hk : k < n) (S : St W)
    (hS : wf_Inv2 a0 e0 (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L k S) :
    Runs O wf_bodyX S 40 (wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L (k + 1)) := by
  obtain ⟨ha, h1, hp, hv, hK, hE⟩ := hS
  have hwk : Win W k := by unfold Win at hn ⊢; omega
  have tk := wf_toInt_ofNat hW (show k < 2 ^ (W - 1) by omega)
  have nk := wf_nat hW (show k < 2 ^ (W - 1) by omega)
  have tp := wf_toInt_ofNat hW (show L + k < 2 ^ (W - 1) by omega)
  have np := wf_nat hW (show L + k < 2 ^ (W - 1) by omega)
  have xk := hX k hk
  have hB := cA_le aX
  simp only [fP, fXT, fK, fONE, fD, fV, fB, aX] at hp h1 hK hv xk
  refine Runs.mono (P := wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L (k + 1))
    (wf_cons (HExec.aget _ _ _ _ ?g1 ?g2) <|
      wf_cons (HExec.eset _ _ _ ?g3) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.add _ _ _ _) <| wf_cons (HExec.add _ _ _ _) <| wf_nil ?post) ?cost (fun _ h => h)
  case g1 => simp [fV, hv, tk]
  case g2 => simpa [fV, St.nat, hv, nk] using hwk
  case g3 => (simp [fP, fV, fXT, hp, tp]) <;> omega
  case cost => generalize cA aX = cb at *; omega
  case post =>
    refine ⟨by simp [ha], by simp [fONE, fXT, fP, fV, fK, h1], ?_, ?_, ?_, ?_⟩
    · (simp [fONE, fXT, fP, fV, fK, h1, hp, wf_succ]) <;> congr 1
    · simp [fONE, fXT, fP, fV, fK, h1, hv, wf_succ]
    · simp [fONE, fXT, fP, fV, fK, h1, hK]; rw [← wf_succ k]; abel
    · intro j
      have := wf_e_step e0 S.e (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) L k hE j
      simp only [St.sete_e, St.setv_e] at this ⊢
      rw [← this]
      simp only [St.nat, St.setv_v, fP, fXT, fV, fONE]
      simp [hp, np, h1, hv, nk, ha, xk, aX]

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wf_one_le (n : ℕ) (hn : Win W n) : 1 ≤ W := by
  by_contra h
  have : W = 0 := by omega
  subst this; unfold Win at hn; simp at hn

def wf_target (A : St W) (n L : ℕ) (as : List IntegerArc) (X Y : Finset ℕ) (A' : St W) : Prop :=
  ∀ j : ℕ, A'.e j =
    if L ≤ j ∧ j < L + n then
      BitVec.ofNat W (if j - L ∈ (if sumIn as X ≤ sumOut as Y then X else Finset.range n \ Y)
        then 1 else 0)
    else A.e j

theorem wf_tail (A : St W) (n L : ℕ) (as : List IntegerArc) (X Y : Finset ℕ)
    (hN : A.v wN = BitVec.ofNat W n) (hLv : A.v wL = BitVec.ofNat W L)
    (hX : ∀ v < n, A.a aX v = BitVec.ofNat W (if v ∈ X then 1 else 0))
    (hY : ∀ v < n, A.a aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0))
    (hn : Win W n) (hcap : (as.map IntegerArc.capacity).sum < 2 ^ (W - 2))
    (hL : L + n + 1 < 2 ^ (W - 1))
    (S1 : St W) (hS : wf_Inv1 A as X Y as.length S1) :
    Runs O (seqs [ .sub fD fSY fSX, .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
      .ite fD (.loop fK wf_bodyY) (.loop fK wf_bodyX) ]) S1 (n * 45 + 30)
      (wf_target A n L as X Y) := by
  have hW := wf_one_le n hn
  obtain ⟨ha, hee, hN1, hLv1, -, h1, -, -, hsx, hsy⟩ := hS
  rw [List.take_length] at hsx hsy
  simp only [fONE, wL, wN, fSX, fSY] at h1 hLv1 hN1 hsx hsy hN hLv
  have hW2 : 2 ^ (W - 2) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have sxl := wf_sumIn_le as X
  have syl := wf_sumOut_le as Y
  have hc0 : cC 0 = 2 := cC_0
  set sx := sumIn as X
  set sy := sumOut as Y
  have hcmp := wf_sub hW (show sy < 2 ^ (W - 1) by omega) (show sx < 2 ^ (W - 1) by omega)
  have i0 : BitVec.ofInt W 0 = BitVec.ofNat W 0 := wf_ofInt_nat 0
  have tn := wf_toInt_ofNat hW (show n < 2 ^ (W - 1) by omega)

  set S2 := ((((S1.setv fD (S1.v fSY - S1.v fSX)).setv fP ((S1.setv fD (S1.v fSY - S1.v fSX)).v wL)).setv
    fV (BitVec.ofInt W 0)).setv fK (BitVec.ofInt W 0)) with hS2
  set S3 := S2.setv fK (S2.v fK - S2.v wN) with hS3
  have hc : ∀ k (S : St W) (bit : ℕ → BitVec W), k ≤ n → wf_Inv2 S3.a S3.e bit n L k S →
      (S.v fK).toInt = (k : ℤ) - n := by
    intro k S bit hk h
    rw [h.2.2.2.2.1, wf_sub hW (by omega) (by omega)]
  have base : ∀ bit : ℕ → BitVec W, wf_Inv2 S3.a S3.e bit n L 0 S3 := by
    intro bit
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, h1]
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, wL, hLv1, hLv]
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, i0]
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, wN, i0, hN1, hN]
    · intro j; simp
  have hdS3 : S3.v fD = BitVec.ofNat W sy - BitVec.ofNat W sx := by
    simp [hS3, hS2, fK, fV, fP, fD, fSX, fSY, hsx, hsy]
  have haS3 : S3.a = A.a := by simp [hS3, hS2, ha]
  have heS3 : S3.e = A.e := by simp [hS3, hS2, hee]
  refine Runs.mono (P := wf_target A n L as X Y)
    (wf_cons (HExec.sub _ _ _ _) <| wf_cons (HExec.mov _ _ _) <| wf_cons (HExec.setc _ _ _) <|
      wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.sub _ _ _ _) <|
      wf_consR (c2 := 0) (Runs.ite (ca := n * (40 + 5) + 5) (cb := n * (40 + 5) + 5) ?bT ?bF)
        (fun _ h => wf_nil h)) ?cost (fun _ h => h)
  case cost => rw [hc0]; simp only [max_self]; omega
  case bT =>
    intro hlt
    have hlt' : (S3.v fD).toInt < 0 := hlt
    rw [hdS3, hcmp] at hlt'
    refine (hloop_count' (O := O) fK wf_bodyY n 40 (wf_Inv2 S3.a S3.e
      (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) n L)
      (fun k S hk h => hc k S _ hk h)
      (fun k hk S h => wf_stepY hW S3.a S3.e n L Y (by rw [haS3]; exact hY) hn hL k hk S h)
      S3 (base _)).mono le_rfl ?_
    intro A' h j
    rw [h.2.2.2.2.2 j, heS3, if_neg (show ¬ sx ≤ sy by omega)]
  case bF =>
    intro hlt
    have hlt' : ¬ (S3.v fD).toInt < 0 := hlt
    rw [hdS3, hcmp] at hlt'
    refine (hloop_count' (O := O) fK wf_bodyX n 40 (wf_Inv2 S3.a S3.e
      (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L)
      (fun k S hk h => hc k S _ hk h)
      (fun k hk S h => wf_stepX hW S3.a S3.e n L X (by rw [haS3]; exact hX) hn hL k hk S h)
      S3 (base _)).mono le_rfl ?_
    intro A' h j
    rw [h.2.2.2.2.2 j, heS3, if_pos (show sx ≤ sy by omega)]

theorem finishG_spec : FinishGSpec := by
  intro W O A n L as X Y hN hLv hM hLdef he hlt hX hY hn hcap hL
  have hW := wf_one_le n hn
  have hc0 : cC 0 = 2 := cC_0
  have hc1 : cC 1 = 4 := cC_1
  have hc3 : cC 3 ≤ 20 := by decide
  have i0 : BitVec.ofInt W 0 = BitVec.ofNat W 0 := wf_ofInt_nat 0
  have i1 : BitVec.ofInt W 1 = BitVec.ofNat W 1 := wf_ofInt_nat 1
  have i3 : BitVec.ofInt W 3 = BitVec.ofNat W 3 := wf_ofInt_nat 3
  have hm : as.length < 2 ^ (W - 1) := by omega
  set S0 := ((((A.setv fONE (BitVec.ofInt W 1)).setv fSX (BitVec.ofInt W 0)).setv fSY
    (BitVec.ofInt W 0)).setv fP (BitVec.ofInt W 3)).setv fK (BitVec.ofInt W 0) with hS0
  set S1 := S0.setv fK (S0.v fK - S0.v wM) with hS1
  have init : wf_Inv1 A as X Y 0 S1 := by
    refine ⟨by simp [hS1, hS0], by simp [hS1, hS0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wN]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wL]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wM]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i1]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i3]
    · have hM' : A.v 57 = BitVec.ofNat W as.length := hM
      simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wM, i0, hM']
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i0, sumIn]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i0, sumOut]
  have hc : ∀ k (S : St W), k ≤ as.length → wf_Inv1 A as X Y k S →
      (S.v fK).toInt = (k : ℤ) - as.length := by
    intro k S hk h
    rw [h.2.2.2.2.2.2.2.1, wf_sub hW (by omega) hm]
  have hL' : 3 + 3 * as.length + n + 1 < 2 ^ (W - 1) := by omega
  show Runs O (seqs [ .setc fONE 1, .setc fSX 0, .setc fSY 0, .setc fP 3, .setc fK 0, .sub fK fK wM,
    .loop fK wf_body1, .sub fD fSY fSX, .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
    .ite fD (.loop fK wf_bodyY) (.loop fK wf_bodyX) ]) A _ _
  refine Runs.mono
    (wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.setc _ _ _) <|
      wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.sub _ _ _ _) <|
      wf_consR (c2 := n * 45 + 30)
        (hloop_count' (O := O) fK wf_body1 as.length 139 (wf_Inv1 A as X Y) hc
          (fun k hk S h => wf_step1 hW A n as X Y he hlt hX hY hn hcap hL' k hk S h) S1 init)
        (fun S h => wf_tail A n L as X Y hN hLv hX hY hn hcap hL S h)) ?cost (fun _ h => h)
  rw [hc0, hc1]; omega

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def runVMS (S : List TrulySubcubicAPSP.Instr) (P : WordProgram) : HS :=
  seqs [.setc vPC 0, .setc vRUN (-1), .setc vONE 1, .mov vQB wL, vmLoopS S P]

theorem wpassS (hW2 : 2 ≤ W) (S : List TrulySubcubicAPSP.Instr)
    (hPS : PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1)) (τ : IntegerQuery → ℕ) (τmax : ℕ)
    (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (rev : Bool) (arr : Fin NA) (harr : arr.val < 2)
    (A : St W) (m n : ℕ) (ws' : List ℤ) (time : ℕ) (trace : List IntegerQuery)
    (out : ℤ → BitVec W)
    (h0 : DInv J0 A (fun _ => 0) 0) (h1 : DInv J1 A (fun _ => 0) 0)
    (hM : A.v wM = BitVec.ofNat W m) (hN : A.v wN = BitVec.ofNat W n)
    (hL : A.v wL = BitVec.ofNat W (3 + 3 * m))
    (hz : ∀ j, 3 + 3 * m ≤ j → A.e j = 0)
    (hmap : ∀ a, loadWords W ws' a = VMem W (LoadMap rev A (3 + 3 * m)) (fun _ => 0) a)
    (hrun : WordRun P O 0 (loadWords W ws') time trace out)
    (hτ : ∀ Q ∈ trace, pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax) (hDZ : pcdDZ A)
    (hB : VBound W (5 * (3 + 3 * m + n + time) + τmax + n + 64) (3 + 3 * m)) :
    ∃ t A', HExec O (seqs [loadIn rev, runVMS S P, extract arr]) A t [] A' ∧
      (∀ v < n, A'.a arr v = out ((3 + 3 * m + v : ℕ) : ℤ)) ∧ A'.e = A.e ∧
      (∀ x : Fin NV, 56 ≤ x.val → A'.v x = A.v x) ∧
      (∀ t : Fin NA, t.val < 2 → t ≠ arr → ∀ i < n, A'.a t i = A.a t i) ∧ pcdDZ A' ∧
      (∃ M0 M1 N0 N1, N0 + N1 ≤ 3 + 3 * m + n + time ∧ DInv J0 A' M0 N0 ∧ DInv J1 A' M1 N1) ∧
      t ≤ (2 * (3 + 3 * m + n + time) + 2) *
        ((KP P + 100000) * (Nat.size (3 + 3 * m + n + time) + 2) ^ 2) +
        pcdTraceCost S τ n trace := by
  have hW : 1 ≤ W := by omega
  set L := 3 + 3 * m with hLdef
  set Nmax := L + n + time with hNmax
  have hwin : Win W (8 * Nmax + 8) := win_mono (by omega) hB.1
  have hbig : 32 * (8 * Nmax + 8) + 132 ≤ 2 ^ (W - 1) := by
    have h : 100 + 32 * (8 * Nmax + 8) + 32 ≤ 2 ^ (W - 1) := hwin
    linarith
  obtain ⟨N, hNL, t1, A1, E1, ⟨d0, wf⟩, ht1⟩ :=
    loadIn_spec W O rev A m h0 hM (win_mono (by omega) hwin)
  have d1 : DInv J1 A1 (fun _ => 0) 0 :=
    vm_dinv_congr h1 wf.2.1 (fun t ht => wf.2.2.1 t (Or.inr (pcdw_J1_ge t ht)))
  have hL1 : A1.v wL = BitVec.ofNat W L := by rw [wf.1 wL (by decide), hL]
  have hN1 : A1.v wN = BitVec.ofNat W n := by rw [wf.1 wN (by decide), hN]
  set B3 := ((A1.setv vPC (BitVec.ofInt W 0)).setv vRUN (BitVec.ofInt W (-1))).setv vONE
    (BitVec.ofInt W 1) with hB3
  set A2 := B3.setv vQB (B3.v wL) with hA2
  have hq2 : A2.v vQB = BitVec.ofNat W L := by simp [hA2, hB3, hL1, show wL ≠ vONE by decide, show wL ≠ vRUN by decide,
    show wL ≠ vPC by decide]
  have hLt : L < 2 ^ (W - 1) := by omega
  have hv2 : VRel A2 (loadWords W ws') 0 N 0 := by
    refine ⟨LoadMap rev A L, fun _ => 0,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d0 _ (by decide) _) _ (by decide) _)
        _ (by decide) _) _ (by decide) _,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d1 _ (by decide) _) _ (by decide) _)
        _ (by decide) _) _ (by decide) _, hmap, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hA2, hB3, show vPC ≠ vQB by decide, show vPC ≠ vONE by decide, show vPC ≠ vRUN by decide]
    · simp [hA2, hB3, show vRUN ≠ vQB by decide, show vRUN ≠ vONE by decide]
    · simp [hA2, hB3, show vONE ≠ vQB by decide]
    · rw [hq2, toInt_ofNat_small hW hLt]; omega
    · intro j hj
      rw [hq2, toInt_ofNat_small hW hLt] at hj
      simp only [hA2, hB3, St.setv_e]; rw [wf.2.2.2]; exact hz j (by omega)
  have hn2 : A2.v pcdN = BitVec.ofNat W n := by
    rw [show pcdN = wN from rfl]
    simp [hA2, hB3, hN1, show wN ≠ vQB by decide, show wN ≠ vONE by decide,
      show wN ≠ vRUN by decide, show wN ≠ vPC by decide]
  have hdz2 : pcdDZ A2 := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [hA2, hB3, St.setv_a]; rw [wf.2.2.1 2 (Or.inl (by decide))]; exact hDZ.1 i
    · simp only [hA2, hB3, St.setv_a]; rw [wf.2.2.1 10 (Or.inl (by decide))]; exact hDZ.2 i
  obtain ⟨t3, A3, N0', N1', E3, hout, hf3, hdz3, hN0, hN1', hNs, ht3⟩ :=
    pcd_vm_runS (O := O) hW2 S hPS P hP hlen Nmax L n τmax τ hB 0 _ time trace out hrun hτ A2 N 0 hv2
      (by rw [hq2, toInt_ofNat_small hW hLt]; simp) (by omega) hn2 hdz2
  obtain ⟨M0', M1', g0, g1, gm, -, -, -⟩ := hout
  have hN3 : A3.v wN = BitVec.ofNat W n := by
    rw [hf3.1 wN (by decide)]; simp [hA2, hB3, hN1, show wN ≠ vQB by decide, show wN ≠ vONE by decide,
      show wN ≠ vRUN by decide, show wN ≠ vPC by decide]
  have hL3 : A3.v wL = BitVec.ofNat W L := by
    rw [hf3.1 wL (by decide)]; simp [hA2, hB3, hL1, show wL ≠ vQB by decide, show wL ≠ vONE by decide,
      show wL ≠ vRUN by decide, show wL ≠ vPC by decide]
  obtain ⟨t4, A4, E4, ⟨k0, ka, xf⟩, ht4⟩ :=
    extract_spec W O arr harr A3 M0' N0' n L g0 hN3 hL3 (win_mono (by omega) hwin)
      (win_mono (by omega) hwin) (by omega)
  have ER : HExec O (runVMS S P) A1 (cC 0 + (cC (-1) + (cC 1 + (2 + (t3 + 0))))) [] A3 :=
    (HExec.seqs_cons' (HExec.setc _ _ _) (HExec.seqs_cons' (HExec.setc _ _ _)
      (HExec.seqs_cons' (HExec.setc _ _ _) (HExec.seqs_cons' (HExec.mov _ _ _)
        (HExec.seqs_cons' E3 (HExec.seqs_nil _)))))).cast rfl (by simp)
  refine ⟨t1 + ((cC 0 + (cC (-1) + (cC 1 + (2 + (t3 + 0))))) + (t4 + 0)), A4,
    (HExec.seqs_cons' E1 (HExec.seqs_cons' ER (HExec.seqs_cons' E4
      (HExec.seqs_nil _)))).cast rfl (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hvL : L + v < 2 ^ (W - 1) := by linarith
    rw [ka v hv, gm, vmem_inR _ _ _ ⟨by
      have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
      push_cast; omega, by exact_mod_cast hvL⟩]
    congr 1
  · rw [xf.2.2.2, hf3.2.2.1]; simp only [hA2, hB3, St.setv_e]; exact wf.2.2.2
  · intro x hx
    have n1 : x ≠ vQB := fun e => by rw [e] at hx; revert hx; decide
    have n2 : x ≠ vONE := fun e => by rw [e] at hx; revert hx; decide
    have n3 : x ≠ vRUN := fun e => by rw [e] at hx; revert hx; decide
    have n4 : x ≠ vPC := fun e => by rw [e] at hx; revert hx; decide
    rw [xf.1 x (by omega), hf3.1 x hx]
    simp only [hA2, hB3, St.setv_v, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
    exact wf.1 x (by omega)
  · intro t ht hta i hi
    rw [xf.2.2.1 t (Or.inl (by omega)) hta, hf3.2.1 t ht i hi]
    simp only [hA2, hB3, St.setv_a]; rw [wf.2.2.1 t (Or.inl (by omega))]
  · refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [xf.2.2.1 2 (Or.inl (by decide)) (fun e => by rw [← e] at harr; revert harr; decide)]
      exact hdz3.1 i
    · rw [xf.2.2.1 10 (Or.inl (by decide)) (fun e => by rw [← e] at harr; revert harr; decide)]
      exact hdz3.2 i
  · exact ⟨M0', M1', N0', N1', hNs, k0, vm_dinv_congr g1 xf.2.1 (fun t ht =>
      xf.2.2.1 t (Or.inr (pcdw_J1_ge t ht)) (fun e => by
        have := pcdw_J1_ge t ht; rw [e] at this; omega))⟩
  · generalize pcdTraceCost S τ n trace = TC at ht3 ⊢
    set S := (Nat.size Nmax + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQdef
    have hQ : Q = KP P * S + 100000 * S := by rw [hQdef]; ring
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hsz : ∀ k, k ≤ Nmax → Nat.size k + 1 ≤ S ∧ (Nat.size k + 1) ^ 2 ≤ S := by
      intro k hk
      have h1 := Nat.size_le_size hk
      have h2 : (Nat.size k + 1) ^ 2 ≤ S := Nat.pow_le_pow_left (by omega) 2
      refine ⟨?_, h2⟩
      have : Nat.size k + 1 ≤ (Nat.size k + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    have hKS : KP P ≤ KP P * S := Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨aL1, aL2⟩ := hsz L (by omega)
    obtain ⟨aN1, -⟩ := hsz N (by omega)
    obtain ⟨b1, b2⟩ := hsz N0' (by omega)
    obtain ⟨c1, -⟩ := hsz N1' (by omega)
    have p1 : L * (cGet * (Nat.size L + 1) ^ 2 + 100) + cIns * isum N ≤ L * Q := by
      have a := cIns_isum_le N
      have b : N * (4000 * (Nat.size N + 1)) ≤ L * (4000 * S) := Nat.mul_le_mul hNL (by omega)
      have c : cGet * (Nat.size L + 1) ^ 2 + 100 + 4000 * S ≤ Q := by
        rw [hQ]; simp only [cGet]; generalize KP P * S = KS at *
        generalize (Nat.size L + 1) ^ 2 = X at *; omega
      have := Nat.mul_le_mul_left L c
      have e : L * (cGet * (Nat.size L + 1) ^ 2 + 100 + 4000 * S) =
          L * (cGet * (Nat.size L + 1) ^ 2 + 100) + L * (4000 * S) := by ring
      omega
    have p3 : time * (KP P + cFlow * S) ≤ time * Q := by
      apply Nat.mul_le_mul_left; rw [hQ]; unfold cFlow; simp only [cGet]
      generalize KP P * S = KS at *; omega
    have p4 : cIns * (isum N0' + isum N1') ≤ Nmax * Q := by
      have a := cIns_isum_le N0'
      have a' := cIns_isum_le N1'
      have b : N0' * (4000 * (Nat.size N0' + 1)) ≤ N0' * (4000 * S) := Nat.mul_le_mul_left _ (by omega)
      have b' : N1' * (4000 * (Nat.size N1' + 1)) ≤ N1' * (4000 * S) :=
        Nat.mul_le_mul_left _ (by omega)
      have c : (N0' + N1') * (4000 * S) ≤ Nmax * Q :=
        Nat.mul_le_mul (by omega) (by rw [hQ]; generalize KP P * S = KS at *; omega)
      rw [Nat.add_mul] at c; rw [Nat.mul_add]; omega
    have p5 : n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) ≤ n * Q := by
      apply Nat.mul_le_mul_left; rw [hQ]; simp only [cGet]
      generalize KP P * S = KS at *; generalize (Nat.size N0' + 1) ^ 2 = X at *; omega
    have p6 : cC 0 + (cC (-1) + (cC 1 + 2)) = 14 := by decide
    have hQb : 100000 ≤ Q := by rw [hQ]; generalize KP P * S = KS at *; omega
    have hsum : (2 * Nmax + 2) * Q = L * Q + n * Q + time * Q + Nmax * Q + Q + Q := by
      rw [hNmax]; ring
    rw [hsum]
    have ht3' : t3 ≤ time * (KP P + cFlow * S) + cIns * (isum N0' + isum N1') + TC := by omega
    generalize L * Q = LQ at *
    generalize n * Q = nQ at *
    generalize time * Q = tQ at *
    generalize Nmax * Q = NQ at *
    generalize time * (KP P + cFlow * S) = T3 at *
    generalize cIns * (isum N0' + isum N1') = I3 at *
    generalize L * (cGet * (Nat.size L + 1) ^ 2 + 100) = T1 at *
    generalize cIns * isum N = I1 at *
    generalize n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) = T4 at *
    omega

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def header : HS :=
  seqs [ .setc fP 0, .eget wN fP, .setc fP 1, .eget wM fP, .setc fP 2, .eget fT fP,
    .setc fC 3, .mul fH fC wM, .add wL fH fC, dreset J0, dreset J1, .setc fONE 1,
    .sub fD fT fONE ]

def passS (S : List TrulySubcubicAPSP.Instr) (rev : Bool) (arr : Fin NA) (P : WordProgram) : HS :=
  seqs [loadIn rev, runVMS S P, extract arr]

def globalBS (S : List TrulySubcubicAPSP.Instr) (P : WordProgram) : HS :=
  seqs [ .setc wMODE 1, passS S false aX P, dreset J0, dreset J1, passS S true aY P, finishG ]

def rootedBS (S : List TrulySubcubicAPSP.Instr) (P : WordProgram) : HS :=
  seqs [ .mov wMODE fT, passS S false aX P, finishR ]

def wrapS (S : List TrulySubcubicAPSP.Instr) (P : WordProgram) : HS :=
  seqs [ header, .ite fD (globalBS S P) (rootedBS S P) ]

theorem whdr (hW : 3 ≤ W) (ws : List ℤ) (n m c : ℕ) (h0 : ws.getD 0 0 = n)
    (h1 : ws.getD 1 0 = m) (h2 : ws.getD 2 0 = c) (hn : n < 2 ^ (W - 1))
    (hm : 3 + 3 * m < 2 ^ (W - 1)) (hc : c < 2 ^ (W - 1)) (hw4 : Win W 4) :
    ∃ t A1, HExec O header (initSt W ws) t [] A1 ∧ DInv J0 A1 (fun _ => 0) 0 ∧
      DInv J1 A1 (fun _ => 0) 0 ∧ A1.v wN = BitVec.ofNat W n ∧ A1.v wM = BitVec.ofNat W m ∧
      A1.v wL = BitVec.ofNat W (3 + 3 * m) ∧ A1.v fT = BitVec.ofNat W c ∧
      ((A1.v fD).toInt < 0 ↔ c = 0) ∧ A1.e = (initSt W ws).e ∧
      (∀ t : Fin NA, t.val < 16 → A1.a t = (initSt W ws).a t) ∧ t ≤ 1000 := by
  have hW1 : 1 ≤ W := by omega
  have hp : 4 ≤ 2 ^ (W - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have t0 : (BitVec.ofInt W ((0 : ℕ) : ℤ)).toInt = 0 := toInt_nat_small hW1 (by omega)
  have t1 : (BitVec.ofInt W ((1 : ℕ) : ℤ)).toInt = 1 := toInt_nat_small hW1 (by omega)
  have t2 : (BitVec.ofInt W ((2 : ℕ) : ℤ)).toInt = 2 := toInt_nat_small hW1 (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at t0 t1 t2
  have t1' : (BitVec.ofNat W 1).toInt = 1 := by
    have := toInt_ofNat_small hW1 (show 1 < 2 ^ (W - 1) by omega); simpa using this
  have t2' : (BitVec.ofNat W 2).toInt = 2 := by
    have := toInt_ofNat_small hW1 (show 2 < 2 ^ (W - 1) by omega); simpa using this
  rw [List.getD_eq_getElem?_getD] at h0 h1 h2
  set A0 := initSt W ws with hA0
  set B1 := A0.setv fP (BitVec.ofInt W 0)
  set B2 := B1.setv wN (B1.e (B1.nat fP))
  set B3 := B2.setv fP (BitVec.ofInt W 1)
  set B4 := B3.setv wM (B3.e (B3.nat fP))
  set B5 := B4.setv fP (BitVec.ofInt W 2)
  set B6 := B5.setv fT (B5.e (B5.nat fP))
  set B7 := B6.setv fC (BitVec.ofInt W 3)
  set B8 := B7.setv fH (B7.v fC * B7.v wM)
  set B9 := B8.setv wL (B8.v fH + B8.v fC)
  have v2 : B2.v wN = BitVec.ofNat W n := by
    simp [B2, B1, St.nat, hA0, initSt, t0, h0, fP, wN, List.getD_eq_getElem?_getD]
  have v4 : B4.v wM = BitVec.ofNat W m := by
    simp [B4, B3, B2, B1, St.nat, hA0, initSt, t1, t1', h1, fP, wM, wN, List.getD_eq_getElem?_getD]
  have v6 : B6.v fT = BitVec.ofNat W c := by
    simp [B6, B5, B4, B3, B2, B1, St.nat, hA0, initSt, t2, t2', h2, fP, wM, wN, fT,
      List.getD_eq_getElem?_getD]
  have v9 : B9.v wL = BitVec.ofNat W (3 + 3 * m) := by
    have c7 : B7.v fC = BitVec.ofInt W 3 := by simp [B7]
    have m7 : B7.v wM = BitVec.ofNat W m := by rw [← v4]; simp [B7, B6, B5, fC, wM, fT, fP]
    have h8 : B8.v fH = B7.v fC * B7.v wM := by simp [B8]
    have c8 : B8.v fC = B7.v fC := by simp [B8, fH, fC]
    have this : B8.v fH + B8.v fC = BitVec.ofInt W 3 * BitVec.ofNat W m + BitVec.ofInt W 3 := by
      rw [h8, c8, c7, m7]
    have e9 : B9.v wL = B8.v fH + B8.v fC := by simp [B9]
    rw [e9, this, show BitVec.ofInt W 3 = BitVec.ofNat W 3 by simp, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_add]
    congr 1; ring
  have E9 : HExec O (seqs [ .setc fP 0, .eget wN fP, .setc fP 1, .eget wM fP, .setc fP 2,
      .eget fT fP, .setc fC 3, .mul fH fC wM, .add wL fH fC]) A0
      (cC 0 + (1 + (cC 1 + (1 + (cC 2 + (1 + (cC 3 + (1 + (1 + 0))))))))) [] B9 :=
    HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B1, t0]))
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B3, t1, t1']))
        (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B5, t2, t2']))
          (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.mul _ _ _ _)
            (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))))))
  have k9 : ∀ x : Fin NV, x.val < 32 → B9.v x = 0 := by
    intro x hx
    have n1 : x ≠ fP := fun e => by rw [e] at hx; revert hx; decide
    have n2 : x ≠ wN := fun e => by rw [e] at hx; revert hx; decide
    have n3 : x ≠ wM := fun e => by rw [e] at hx; revert hx; decide
    have n4 : x ≠ fT := fun e => by rw [e] at hx; revert hx; decide
    have n5 : x ≠ fC := fun e => by rw [e] at hx; revert hx; decide
    have n6 : x ≠ fH := fun e => by rw [e] at hx; revert hx; decide
    have n7 : x ≠ wL := fun e => by rw [e] at hx; revert hx; decide
    simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, hA0, initSt, St.setv_v, n1, n2, n3, n4, n5, n6, n7]
  have a9 : ∀ t : Fin NA, ∀ i, B9.a t i = 0 := by
    intro t i; simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, hA0, initSt]
  obtain ⟨t10, B10, E10, ⟨d0, df0⟩, ht10⟩ :=
    dreset_fresh (O := O) J0 J0_good (k9 _ (by decide)) (fun i => a9 _ i) hw4
  obtain ⟨t11, B11, E11, ⟨d1, df1⟩, ht11⟩ :=
    dreset_fresh (O := O) J1 J1_good (by rw [df0.1 _ (by decide) (by decide)]; exact k9 _ (by decide))
      (fun i => by rw [df0.2.1 _ (by decide)]; exact a9 _ i) hw4
  have d0' := vm_dinv_other10 d0 df1
  have hdec : (4 : ℕ) ≤ 4 := le_rfl
  set B12 := B11.setv fONE (BitVec.ofInt W 1)
  set B13 := B12.setv fD (B12.v fT - B12.v fONE)
  have keep : ∀ x : Fin NV, 32 ≤ x.val → x ≠ fONE → x ≠ fD → B13.v x = B9.v x := by
    intro x hx h1 h2
    simp only [B13, B12, St.setv_v, if_neg h1, if_neg h2]
    rw [df1.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
      df0.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide)]
  have vT : B13.v fT = BitVec.ofNat W c := by
    rw [keep fT (by decide) (by decide) (by decide), ← v6]; simp [B9, B8, B7, fT, fC, fH, wL]
  have vONE' : B12.v fONE = 1 := by simp [B12]
  have vT12 : B12.v fT = BitVec.ofNat W c := by
    rw [← vT]; simp [B13, B12, fD, fT]
  refine ⟨_, B13, HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B1, t0]))
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B3, t1, t1']))
        (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B5, t2, t2']))
          (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.mul _ _ _ _)
            (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons E10 (HExec.seqs_cons E11
              (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.sub _ _ _ _)
                (HExec.seqs_nil _))))))))))))),
    vm_dinv_setv (vm_dinv_setv d0' _ (by decide) _) _ (by decide) _,
    vm_dinv_setv (vm_dinv_setv d1 _ (by decide) _) _ (by decide) _, ?_, ?_, ?_, vT, ?_, ?_, ?_, ?_⟩
  · rw [keep wN (by decide) (by decide) (by decide), ← v2]; simp [B9, B8, B7, B6, B5, B4, B3, wN, wM,
      fT, fC, fH, wL, fP]
  · rw [keep wM (by decide) (by decide) (by decide), ← v4]; simp [B9, B8, B7, B6, B5, wM,
      fT, fC, fH, wL, fP]
  · rw [keep wL (by decide) (by decide) (by decide), v9]
  · have e13 : B13.v fD = BitVec.ofNat W c - 1 := by
      simp only [B13, St.setv_v, if_pos rfl, if_true]; rw [vT12, vONE']
    rw [e13]
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · subst hc0; rw [toInt_m1 hW1]; simp
    · have : BitVec.ofNat W c - 1 = BitVec.ofNat W (c - 1) := by
        have e1 : BitVec.ofNat W c = BitVec.ofNat W (c - 1) + 1 := by
          rw [pc_succ, Nat.sub_add_cancel hc0]
        rw [e1, add_sub_cancel_right]
      rw [this, toInt_ofNat_small hW1 (by omega)]; omega
  · simp only [B13, B12, St.setv_e]; rw [df1.2.2.1, df0.2.2.1]
    simp [B9, B8, B7, B6, B5, B4, B3, B2, B1]
  · intro t ht
    simp only [B13, B12, St.setv_a]
    rw [df1.2.1 t (fun hm => by have := J1_arrs_lt t hm; omega),
      df0.2.1 t (fun hm => by have := (J0_arrs_lt t hm).1; omega)]
    simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, hA0]
  · have : cC 0 + (1 + (cC 1 + (1 + (cC 2 + (1 + (cC 3 + (1 + (1 + 0)))))))) ≤ 100 := by decide
    have : cC 1 ≤ 4 := by decide
    simp only [cRes] at ht10 ht11
    omega

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pcd_tc_append (S : List TrulySubcubicAPSP.Instr) (τ : IntegerQuery → ℕ) (nw : ℕ)
    (l1 l2 : List IntegerQuery) :
    pcdTraceCost S τ nw (l1 ++ l2) = pcdTraceCost S τ nw l1 + pcdTraceCost S τ nw l2 := by
  simp [pcdTraceCost, List.map_append, List.sum_append]

theorem wglobalS (hW : 3 ≤ W) (S : List TrulySubcubicAPSP.Instr)
    (hPS : PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1)) (τ : IntegerQuery → ℕ) (τmax : ℕ)
    (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (hG : G.Valid) (A : St W)
    (time1 time2 : ℕ) (tr1 tr2 : List IntegerQuery) (out1 out2 : ℤ → BitVec W)
    (h0 : DInv J0 A (fun _ => 0) 0) (h1 : DInv J1 A (fun _ => 0) 0) (hDZ : pcdDZ A)
    (hN : A.v wN = BitVec.ofNat W G.n) (hM : A.v wM = BitVec.ofNat W G.arcs.length)
    (hL : A.v wL = BitVec.ofNat W (3 + 3 * G.arcs.length))
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G none).getD j 0))
    (hr1 : WordRun P O 0 (loadWords W (inputWords G (some 0))) time1 tr1 out1)
    (hr2 : WordRun P O 0 (loadWords W (inputWords G.reverse (some 0))) time2 tr2 out2)
    (ho1 : ∀ v < G.n, (out1 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (ho2 : ∀ v < G.n, (out2 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (hτ : ∀ Q ∈ tr1 ++ tr2, pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax)
    (hbig : 300 * (6 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + τmax + 100 +
      (G.arcs.map IntegerArc.capacity).sum) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (globalBS S P) A t [] A' ∧
      (∀ j : ℕ, A'.e j = if 3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n then
          BitVec.ofNat W (if j - (3 + 3 * G.arcs.length) ∈
            (if sumIn G.arcs (wordShore out1 (3 + 3 * G.arcs.length) G.n) ≤
                sumOut G.arcs (wordShore out2 (3 + 3 * G.arcs.length) G.n)
              then wordShore out1 (3 + 3 * G.arcs.length) G.n
              else Finset.range G.n \ wordShore out2 (3 + 3 * G.arcs.length) G.n) then 1 else 0)
        else A.e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 10) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) +
        pcdTraceCost S τ G.n (tr1 ++ tr2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  set m := G.arcs.length with hm
  set n := G.n with hn
  set L := 3 + 3 * m with hLd
  set Ntot := L + n + time1 + time2 with hNtot
  have hsm : 300 * (Ntot + 1) ≤ 2 ^ (W - 3) := by omega
  have hLt : L < 2 ^ (W - 1) := by rw [hp1]; linarith

  set A1 := A.setv wMODE (BitVec.ofInt W 1) with hA1
  have hM1 : A1.v wM = BitVec.ofNat W m := by simp [hA1, hM, show wM ≠ wMODE by decide]
  have hN1 : A1.v wN = BitVec.ofNat W n := by simp [hA1, hN, show wN ≠ wMODE by decide]
  have hL1 : A1.v wL = BitVec.ofNat W L := by simp [hA1, hL, show wL ≠ wMODE by decide]
  have he1 : ∀ j, A1.e j = BitVec.ofInt W ((inputWords G none).getD j 0) := by simp [hA1, he]
  have hDZ1 : pcdDZ A1 := ⟨fun i => by rw [hA1, St.setv_a]; exact hDZ.1 i,
    fun i => by rw [hA1, St.setv_a]; exact hDZ.2 i⟩
  obtain ⟨t2, A2, E2, haX, he2, hv2, ha2, hdz2, ⟨M0, M1, N0, N1, hNs, d0, d1⟩, ht2⟩ :=
    wpassS (O := O) (by omega) S hPS τ τmax P hP hlen false aX (by decide) A1 m n
      (inputWords G (some 0)) time1 tr1 out1
      (vm_dinv_setv h0 _ (by decide) _) (vm_dinv_setv h1 _ (by decide) _) hM1 hN1 hL1
      (fun j hj => by rw [he1, inputWords_getD_ge _ _ _ hj]; simp)
      (hmap_of hW1 false A1 L _ (inputWords_length _ _) hLt
        (hws_fwd A1 G none (some 0) (by simp [hA1, modeWord]) he1))
      hr1 (fun Q hQ => hτ Q (List.mem_append_left _ hQ)) hDZ1 (vbound_of hW (by omega) (by omega))

  have hsz : ∀ k, k ≤ Ntot → Win W (Nat.size k + 4) := by
    intro k hk
    have := Nat.size_le_size hk
    have : Nat.size Ntot ≤ Ntot := Nat.size_le.2 Nat.lt_two_pow_self
    exact win_of hW (N := Ntot) (by omega) hsm
  obtain ⟨t3, A3, E3, ⟨e0, df0⟩, ht3⟩ := dreset_used (O := O) J0 J0_good d0 (hsz N0 (by omega))
  have d1' := vm_dinv_other01 d1 df0
  obtain ⟨t4, A4, E4, ⟨e1, df1⟩, ht4⟩ := dreset_used (O := O) J1 J1_good d1' (hsz N1 (by omega))
  have e0' := vm_dinv_other10 e0 df1
  have kv4 : ∀ x : Fin NV, 56 ≤ x.val → A4.v x = A1.v x := by
    intro x hx
    rw [df1.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
      df0.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide), hv2 x hx]
  have ke4 : A4.e = A1.e := by rw [df1.2.2.1, df0.2.2.1, he2]
  have ka4 : A4.a aX = A2.a aX := by rw [df1.2.1 aX (by decide), df0.2.1 aX (by decide)]
  have hDZ4 : pcdDZ A4 := ⟨fun i => by rw [df1.2.1 2 (by decide), df0.2.1 2 (by decide)]; exact hdz2.1 i,
    fun i => by rw [df1.2.1 10 (by decide), df0.2.1 10 (by decide)]; exact hdz2.2 i⟩

  have he4 : ∀ j, A4.e j = BitVec.ofInt W ((inputWords G none).getD j 0) := by rw [ke4]; exact he1
  obtain ⟨t5, A5, E5, haY, he5, hv5, ha5, -, -, ht5⟩ :=
    wpassS (O := O) (by omega) S hPS τ τmax P hP hlen true aY (by decide) A4 m n
      (inputWords G.reverse (some 0)) time2
      tr2 out2 e0' e1 (by rw [kv4 _ (by decide), hM1]) (by rw [kv4 _ (by decide), hN1])
      (by rw [kv4 _ (by decide), hL1])
      (fun j hj => by rw [he4, inputWords_getD_ge _ _ _ hj]; simp)
      (hmap_of hW1 true A4 L _ (by rw [inputWords_length]; simp [IntegerInput.reverse, hLd, hm]) hLt
        (hws_rev A4 G (by rw [kv4 _ (by decide)]; simp [hA1]) he4))
      hr2 (fun Q hQ => hτ Q (List.mem_append_right _ hQ)) hDZ4 (vbound_of hW (by omega) (by omega))

  have he5' : ∀ j, A5.e j = BitVec.ofInt W ((inputWords G none).getD j 0) := by rw [he5]; exact he4
  have hN5 : A5.v wN = BitVec.ofNat W n := by rw [hv5 _ (by decide), kv4 _ (by decide), hN1]
  have hL5 : A5.v wL = BitVec.ofNat W L := by rw [hv5 _ (by decide), kv4 _ (by decide), hL1]
  have hM5 : A5.v wM = BitVec.ofNat W m := by rw [hv5 _ (by decide), kv4 _ (by decide), hM1]
  have harc : ∀ j (h : j < G.arcs.length), A5.e (3 + 3 * j) = BitVec.ofNat W G.arcs[j].tail ∧
      A5.e (4 + 3 * j) = BitVec.ofNat W G.arcs[j].head ∧
      A5.e (5 + 3 * j) = BitVec.ofNat W G.arcs[j].capacity := by
    intro j h
    refine ⟨?_, ?_, ?_⟩
    · rw [he5', show 3 + 3 * j = 3 + 3 * j + 0 by omega, inputWords_getD_arc _ _ _ _ h (by norm_num)]
      simp [arcField]
    · rw [he5', show 4 + 3 * j = 3 + 3 * j + 1 by omega, inputWords_getD_arc _ _ _ _ h (by norm_num)]
      simp [arcField]
    · rw [he5', show 5 + 3 * j = 3 + 3 * j + 2 by omega, inputWords_getD_arc _ _ _ _ h (by norm_num)]
      simp [arcField]
  have hbx : ∀ v < n, A5.a aX v =
      BitVec.ofNat W (if v ∈ wordShore out1 L n then 1 else 0) := by
    intro v hv
    rw [ha5 aX (by decide) (by decide) v hv, ka4, haX v hv]
    exact bit_word out1 L n v hv (ho1 v hv)
  have hby : ∀ v < n, A5.a aY v =
      BitVec.ofNat W (if v ∈ wordShore out2 L n then 1 else 0) := by
    intro v hv
    rw [haY v hv]
    exact bit_word out2 L n v hv (ho2 v hv)
  obtain ⟨t6, A6, E6, he6, ht6⟩ :=
    finishG_spec W O A5 n L G.arcs (wordShore out1 L n) (wordShore out2 L n) hN5 hL5 hM5 rfl
      harc (fun e he => hG.2 e he) hbx hby (win_of hW (N := Ntot) (by omega) hsm)
      (by rw [hp2]; linarith) (by rw [hp1]; linarith)
  refine ⟨cC 1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0))))), A6,
    (HExec.seqs_cons' (HExec.setc _ _ _) (HExec.seqs_cons' (E2 : HExec O (passS S false aX P) _ _ _ _)
      (HExec.seqs_cons' E3 (HExec.seqs_cons' E4 (HExec.seqs_cons' (E5 : HExec O (passS S true aY P) _ _ _ _)
        (HExec.seqs_cons' E6 (HExec.seqs_nil _))))))).cast rfl (by simp), ?_, ?_⟩
  · intro j; rw [he6 j, he5, ke4]; simp [hA1]
  · rw [pcd_tc_append]
    generalize pcdTraceCost S τ n tr1 = TC1 at ht2 ⊢
    generalize pcdTraceCost S τ n tr2 = TC2 at ht5 ⊢
    set S := (Nat.size Ntot + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQ
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hQ1 : 100000 * S ≤ Q := by rw [hQ, Nat.add_mul]; exact Nat.le_add_left _ _
    have qmono : ∀ k, k ≤ Ntot → (KP P + 100000) * (Nat.size k + 2) ^ 2 ≤ Q := by
      intro k hk
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := Nat.size_le_size hk; omega) 2)
    have smono : ∀ k, k ≤ Ntot → Nat.size k + 1 ≤ S := by
      intro k hk
      have := Nat.size_le_size hk
      have : Nat.size Ntot + 2 ≤ S := Nat.le_self_pow (by norm_num) _
      omega
    have b2 : t2 ≤ (2 * Ntot + 2) * Q + TC1 :=
      le_trans ht2 (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (qmono _ (by omega))) _)
    have b5 : t5 ≤ (2 * Ntot + 2) * Q + TC2 :=
      le_trans ht5 (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (qmono _ (by omega))) _)
    have b3 : t3 ≤ Q := by
      have := Nat.mul_le_mul_left 200 (smono N0 (by omega)); simp only [cRes] at ht3; omega
    have b4 : t4 ≤ Q := by
      have := Nat.mul_le_mul_left 200 (smono N1 (by omega)); simp only [cRes] at ht4; omega
    have b6 : t6 ≤ (Ntot + 1) * Q := by
      have : (Ntot + 1) * 300 ≤ (Ntot + 1) * Q := Nat.mul_le_mul_left _ (by omega)
      have : 300 * (m + n) + 300 ≤ (Ntot + 1) * 300 := by omega
      omega
    have c1 : cC 1 ≤ Q := by rw [cC_1]; omega
    have e1 : (5 * Ntot + 10) * Q = 5 * (Ntot * Q) + 10 * Q := by ring
    have e2 : (2 * Ntot + 2) * Q = 2 * (Ntot * Q) + 2 * Q := by ring
    have e3 : (Ntot + 1) * Q = Ntot * Q + Q := by ring
    rw [e1]; rw [e2] at b2 b5; rw [e3] at b6
    generalize Ntot * Q = NQ at *
    omega

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end


