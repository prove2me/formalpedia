-- Prove2me | solution 1 for CPT2.bits_main
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:09:33.246561+00:00
-- url     : https://prove2.me/submissions/c2fcdd4b-2998-4eea-bfa4-0a655605efdf

import Definitions.hex_83.hex_3c.Def_CPT2_Core
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Definitions.hex_ec.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_KernelTransducer
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2

section
open Turing.MultiTapeTM
namespace CPT2.BITS
inductive RS | sgn | nbP | nb | nm | db | dm
  deriving DecidableEq
instance : Finite RS :=
  Finite.of_surjective (fun i : Fin 6 => [RS.sgn, .nbP, .nb, .nm, .db, .dm][i]) fun q => by
    cases q
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
def ratT : Transducer Bool RS where
  q₀ := .sgn
  step
    | .sgn, b => (.nbP, [true, b])
    | .nbP, true => (.nm, [false, true])
    | .nbP, false => (.db, [false, false])
    | .nb, true => (.nm, [true])
    | .nb, false => (.db, [false])
    | .nm, b => (.nb, [b])
    | .db, true => (.dm, [true])
    | .db, false => (.sgn, [false])
    | .dm, b => (.db, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp
theorem run_frame_copy {Q : Type} (τ : Transducer Bool Q) (qb qm qn : Q)
    (h1 : τ.step qb true = (qm, [true])) (h2 : ∀ x, τ.step qm x = (qb, [x]))
    (h3 : τ.step qb false = (qn, [false])) (u v : List Bool) :
    τ.run qb (frame u ++ v) = frame u ++ τ.run qn v := by
  induction u with
  | nil => simp [frame_nil, h3]
  | cons x u ih =>
    rw [frame_cons, List.cons_append, List.cons_append, Transducer.run_cons, h1,
      Transducer.run_cons, h2, ih]
    simp
theorem ratT_sgn (s : Bool) (a d v : List Bool) :
    ratT.run .sgn (s :: (frame a ++ frame d ++ v)) =
      frame [s] ++ frame a ++ frame d ++ ratT.run .sgn v := by
  have hd := run_frame_copy ratT .db .dm .sgn rfl (fun x => rfl) rfl d v
  have e1 : ratT.step .sgn s = (.nbP, [true, s]) := rfl
  have e2 : ratT.step .nbP false = (.db, [false, false]) := rfl
  have e3 : ratT.step .nbP true = (.nm, [false, true]) := rfl
  rcases a with _ | ⟨x, a⟩
  · have e : s :: (frame [] ++ frame d ++ v) = s :: false :: (frame d ++ v) := by
      simp [frame_nil]
    rw [e, Transducer.run_cons, e1, Transducer.run_cons, e2, hd]
    simp [frame_cons, frame_nil]
  · have hn := run_frame_copy ratT .nb .nm .db rfl (fun x => rfl) rfl a (frame d ++ v)
    have e4 : ratT.step .nm x = (.nb, [x]) := rfl
    have e : s :: (frame (x :: a) ++ frame d ++ v) = s :: true :: x :: (frame a ++ (frame d ++ v)) := by
      simp [frame_cons]
    rw [e, Transducer.run_cons, e1, Transducer.run_cons, e3, Transducer.run_cons, e4, hn, hd]
    simp [frame_cons, frame_nil]
def tok (q : ℚ) : List (List Bool) := [[decide (q.num < 0)], q.num.natAbs.bits, q.den.bits]
theorem bitField_eq (l : List Bool) : CarbonPricingTraffic.bitField l = frame l := rfl
theorem encRat_eq (q : ℚ) : CarbonPricingTraffic.encRat q =
    decide (q.num < 0) :: (frame q.num.natAbs.bits ++ frame q.den.bits) := by
  simp [CarbonPricingTraffic.encRat, CarbonPricingTraffic.encInt, CarbonPricingTraffic.encNat,
    bitField_eq]
theorem ratT_rats (l : List ℚ) :
    ratT.run .sgn (l.flatMap CarbonPricingTraffic.encRat) = (l.flatMap tok).flatMap frame := by
  induction l with
  | nil => simp [Transducer.run_nil, ratT]
  | cons q l ih =>
    rw [List.flatMap_cons, encRat_eq, List.cons_append, ratT_sgn, ih]
    simp [tok, List.append_assoc]
theorem encList_bits (L : List (List Bool)) : encList encBits L = L.flatMap frame := by
  simp only [encList, encBits]
  rfl
def ratOf (s a d : List Bool) : ℚ :=
  (((if s.headD false then -((ofBits a : ℕ) : ℤ) else ((ofBits a : ℕ) : ℤ)) : ℤ) : ℚ) /
    ((ofBits d : ℕ) : ℚ)
theorem ofBits_bits' (n : ℕ) : ofBits n.bits = n := Nat.foldr_bit_bits n
theorem ratOf_tok (q : ℚ) : ratOf [decide (q.num < 0)] q.num.natAbs.bits q.den.bits = q := by
  unfold ratOf
  rw [ofBits_bits', ofBits_bits']
  simp only [List.headD_cons]
  by_cases h : q.num < 0
  · have e : (-((q.num.natAbs : ℕ) : ℤ)) = q.num := by
      rw [Int.natCast_natAbs, abs_of_neg h, neg_neg]
    simp only [h, decide_true, if_true]
    rw [e]; exact Rat.num_div_den q
  · have e : ((q.num.natAbs : ℕ) : ℤ) = q.num := by
      rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp h)]
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [e]; exact Rat.num_div_den q
theorem getD_flatMap_tok (l : List ℚ) (k r : ℕ) (hk : k < l.length) (hr : r < 3) :
    (l.flatMap tok).getD (3 * k + r) [] = (tok l[k]).getD r [] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons q l ih =>
    rw [List.flatMap_cons]
    have h3 : (tok q).length = 3 := rfl
    rcases k with _ | k
    · simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
    · rw [show 3 * (k + 1) + r = 3 + (3 * k + r) by ring, List.getD_append_right _ _ _ _ (by omega),
        h3, Nat.add_sub_cancel_left, ih k (by simpa using hk)]
      simp
def tokRat (T : List (List Bool)) (i : ℕ) : ℚ :=
  ratOf (T.getD i []) (T.getD (i + 1) []) (T.getD (i + 2) [])
theorem tokRat_flatMap (l : List ℚ) (k : ℕ) (hk : k < l.length) :
    tokRat (l.flatMap tok) (3 * k) = l[k] := by
  unfold tokRat
  have h0 := getD_flatMap_tok l k 0 hk (by omega)
  have h1 := getD_flatMap_tok l k 1 hk (by omega)
  have h2 := getD_flatMap_tok l k 2 hk (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2]
  simpa [tok] using ratOf_tok l[k]
def natAt (x : List Bool) (k : ℕ) : ℕ := ofBits ((frames x).getD k [])
def capAt (x : List Bool) (k : ℕ) : ℕ := min x.length (natAt x k)
def ce (x : List Bool) : ℕ := capAt x 1
def ci (x : List Bool) : ℕ := capAt x 2
def ck (x : List Bool) : ℕ := capAt x 3
def mpre (x : List Bool) : ℕ := 4 + 2 * ce x + 2 * ci x
def rest (x : List Bool) : List Bool :=
  x.drop (encList encBits ((frames x).take (mpre x))).length
def toksU (x : List Bool) : List (List Bool) := frames (ratT.run ratT.q₀ (rest x))
def ratAt (x : List Bool) (k : ℕ) : ℚ := tokRat (toksU x) (3 * k)
def iBp (x : List Bool) (e k : ℕ) : ℕ := ci x + e * ck x + k
def iSl (x : List Bool) (e k : ℕ) : ℕ := ci x + ce x * ck x + e * (ck x + 1) + k
def iOf (x : List Bool) (e k : ℕ) : ℕ :=
  ci x + ce x * ck x + ce x * (ck x + 1) + e * (ck x + 1) + k
def iExt (x : List Bool) (e : ℕ) : ℕ := ci x + ce x * ck x + ce x * (ck x + 1) + ce x * (ck x + 1) + e
def edgeOf (x : List Bool) (e : ℕ) : Edge :=
  (natAt x (4 + e), natAt x (4 + ce x + e),
   (List.range (ck x)).map (fun k => ratAt x (iBp x e k)),
   (List.range (ck x + 1)).map (fun k => ratAt x (iSl x e k)),
   (List.range (ck x + 1)).map (fun k => ratAt x (iOf x e k)),
   ratAt x (iExt x e))
def commOf (x : List Bool) (i : ℕ) : Comm :=
  (natAt x (4 + 2 * ce x + i), natAt x (4 + 2 * ce x + ci x + i), ratAt x i)
def parse (x : List Bool) : Inp :=
  (natAt x 0, (List.range (ce x)).map (edgeOf x), (List.range (ci x)).map (commOf x),
    ratAt x (iExt x (ce x)))
open CarbonPricingTraffic
def natsL (D : RatNetwork) : List (List Bool) :=
  [D.nV.bits, D.nE.bits, D.nI.bits, D.K.bits] ++ (List.ofFn (fun e => (D.tail e : ℕ).bits) ++
    (List.ofFn (fun e => (D.head e : ℕ).bits) ++ (List.ofFn (fun i => (D.src i : ℕ).bits) ++
      List.ofFn (fun i => (D.snk i : ℕ).bits))))
def ratsL (D : RatNetwork) (B : ℚ) : List ℚ :=
  List.ofFn D.dem ++ ((List.ofFn fun e => List.ofFn (D.bp e)).flatten ++
    ((List.ofFn fun e => List.ofFn (D.slope e)).flatten ++
      ((List.ofFn fun e => List.ofFn (D.offset e)).flatten ++ (List.ofFn D.ext ++ [B]))))
theorem encTable_eq {n : ℕ} {α : Type} (enc : α → List Bool) (f : Fin n → α) :
    encTable enc f = (List.ofFn f).flatMap enc := by
  simp [encTable, List.flatMap, List.map_ofFn]; rfl
theorem fm_flatten {α β : Type} (g : α → List β) (L : List (List α)) :
    (L.flatten).flatMap g = L.flatMap (fun l => l.flatMap g) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_append, ih]
theorem fm_ofFn_comp {n : ℕ} {β γ δ : Type} (h : β → γ) (g : γ → List δ) (f : Fin n → β) :
    (List.ofFn fun e => h (f e)).flatMap g = (List.ofFn f).flatMap (fun v => g (h v)) := by
  simp [List.flatMap, List.map_ofFn, Function.comp_def]
theorem enc_eq (D : RatNetwork) (B : ℚ) :
    D.encodeWithBudget B = (natsL D).flatMap frame ++ (ratsL D B).flatMap CarbonPricingTraffic.encRat := by
  simp only [RatNetwork.encodeWithBudget, RatNetwork.encode, encTable_eq, natsL, ratsL,
    CarbonPricingTraffic.encNat, bitField_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_assoc, List.append_nil, fm_flatten, fm_ofFn_comp]
theorem frames_fm (L : List (List Bool)) (v : List Bool) :
    frames (L.flatMap frame ++ v) = L ++ frames v := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.append_assoc, frames_frame_append, ih]; rfl
theorem len_le_fm (L : List (List Bool)) : L.length ≤ (L.flatMap frame).length := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons]; have : 1 ≤ (frame a).length := by simp [frame]
                   omega
theorem len_le_enc (l : List ℚ) : l.length ≤ (l.flatMap CarbonPricingTraffic.encRat).length := by
  induction l with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (CarbonPricingTraffic.encRat a).length := by
      simp [CarbonPricingTraffic.encRat, CarbonPricingTraffic.encInt]
    omega
theorem gd_app_r {α : Type} (l1 l2 : List α) (k : ℕ) (d : α) :
    (l1 ++ l2).getD (l1.length + k) d = l2.getD k d := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega
theorem gd_app_l {α : Type} (l1 l2 : List α) (k : ℕ) (d : α) (h : k < l1.length) :
    (l1 ++ l2).getD k d = l1.getD k d := List.getD_append _ _ _ _ h
theorem gd_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (k : ℕ) (d : α) (h : k < n) :
    (List.ofFn f).getD k d = f ⟨k, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
theorem len_flat {α : Type} {n m : ℕ} (f : Fin n → Fin m → α) :
    ((List.ofFn fun e => List.ofFn (f e)).flatten).length = n * m := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih]; simp; ring
theorem gd_flat {α : Type} {n m : ℕ} (f : Fin n → Fin m → α) (e k : ℕ) (d : α) (he : e < n)
    (hk : k < m) :
    ((List.ofFn fun e => List.ofFn (f e)).flatten).getD (e * m + k) d = f ⟨e, he⟩ ⟨k, hk⟩ := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    rcases e with _ | e
    · rw [Nat.zero_mul, Nat.zero_add, gd_app_l _ _ _ _ (by simpa using hk), gd_ofFn _ _ _ hk]; rfl
    · have h1 : (e + 1) * m + k = (List.ofFn (f 0)).length + (e * m + k) := by simp; ring
      rw [h1, gd_app_r, ih (fun i => f i.succ) e (by omega)]
      rfl
section genuine
variable (D : RatNetwork) (B : ℚ)
theorem natsL_len : (natsL D).length = 4 + 2 * D.nE + 2 * D.nI := by
  simp [natsL]; omega
theorem ratsL_len : (ratsL D B).length =
    D.nI + (D.nE * D.K + (D.nE * (D.K + 1) + (D.nE * (D.K + 1) + (D.nE + 1)))) := by
  simp only [ratsL, List.length_append, List.length_ofFn, len_flat, List.length_cons,
    List.length_nil]
theorem frames_x : frames (D.encodeWithBudget B) =
    natsL D ++ frames ((ratsL D B).flatMap CarbonPricingTraffic.encRat) := by
  rw [enc_eq, frames_fm]
theorem len_x : (natsL D).length + (ratsL D B).length ≤ (D.encodeWithBudget B).length := by
  rw [enc_eq, List.length_append]
  have := len_le_fm (natsL D); have := len_le_enc (ratsL D B); omega
theorem natAt_x (k : ℕ) (hk : k < 4 + 2 * D.nE + 2 * D.nI) :
    natAt (D.encodeWithBudget B) k = ofBits ((natsL D).getD k []) := by
  rw [natAt, frames_x, gd_app_l _ _ _ _ (by rw [natsL_len]; exact hk)]
theorem nat0 : natAt (D.encodeWithBudget B) 0 = D.nV := by
  rw [natAt_x _ _ _ (by omega)]; simp [natsL, ofBits_bits']
theorem nat1 : natAt (D.encodeWithBudget B) 1 = D.nE := by
  rw [natAt_x _ _ _ (by omega)]; simp [natsL, ofBits_bits']
theorem nat2 : natAt (D.encodeWithBudget B) 2 = D.nI := by
  rw [natAt_x _ _ _ (by omega)]; simp [natsL, ofBits_bits']
theorem nat3 : natAt (D.encodeWithBudget B) 3 = D.K := by
  rw [natAt_x _ _ _ (by omega)]; simp [natsL, ofBits_bits']
theorem ce_x : ce (D.encodeWithBudget B) = D.nE := by
  have := len_x D B; rw [natsL_len] at this
  rw [ce, capAt, nat1]; omega
theorem ci_x : ci (D.encodeWithBudget B) = D.nI := by
  have := len_x D B; rw [natsL_len] at this
  rw [ci, capAt, nat2]; omega
theorem ck_x (h : 0 < D.nE) : ck (D.encodeWithBudget B) = D.K := by
  have := len_x D B; rw [ratsL_len] at this
  have : D.K ≤ D.nE * (D.K + 1) := by nlinarith
  rw [ck, capAt, nat3]; omega
theorem rest_x : rest (D.encodeWithBudget B) = (ratsL D B).flatMap CarbonPricingTraffic.encRat := by
  have hm : mpre (D.encodeWithBudget B) = (natsL D).length := by
    rw [mpre, ce_x, ci_x, natsL_len]
  rw [rest, hm, frames_x, List.take_left' rfl, encList_bits]
  conv_lhs => rw [enc_eq]
  rw [List.drop_left]
theorem toksU_x : toksU (D.encodeWithBudget B) = (ratsL D B).flatMap tok := by
  rw [toksU, rest_x, show ratT.q₀ = RS.sgn from rfl, ratT_rats, ← List.append_nil
    (List.flatMap frame _), frames_fm, frames_nil, List.append_nil]
theorem ratOf_nil : ratOf [] [] [] = 0 := by simp [ratOf, ofBits]
theorem ratAt_x (k : ℕ) : ratAt (D.encodeWithBudget B) k = (ratsL D B).getD k 0 := by
  rw [ratAt, toksU_x]
  by_cases hk : k < (ratsL D B).length
  · rw [tokRat_flatMap _ _ hk, List.getD_eq_getElem]
  · have hl : ((ratsL D B).flatMap tok).length = 3 * (ratsL D B).length := by
      clear hk; generalize ratsL D B = l
      induction l with
      | nil => simp
      | cons a l ih => simp [List.flatMap_cons, ih, tok]; ring
    rw [List.getD_eq_default _ _ (by omega), tokRat,
      List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega), ratOf_nil]
end genuine
theorem gd_r {α : Type} (l1 l2 : List α) (i k : ℕ) (d : α) (h : i = l1.length + k) :
    (l1 ++ l2).getD i d = l2.getD k d := by rw [h, gd_app_r]
theorem idx_lt {e n k m : ℕ} (he : e < n) (hk : k < m) : e * m + k < n * m := by
  have : (e + 1) * m ≤ n * m := Nat.mul_le_mul_right _ he
  nlinarith
section blocks
variable (D : RatNetwork) (B : ℚ)
theorem r_dem (i : ℕ) (hi : i < D.nI) : (ratsL D B).getD i 0 = D.dem ⟨i, hi⟩ := by
  unfold ratsL; rw [gd_app_l _ _ _ _ (by simpa using hi), gd_ofFn _ _ _ hi]
theorem r_bp (e k : ℕ) (he : e < D.nE) (hk : k < D.K) :
    (ratsL D B).getD (D.nI + (e * D.K + k)) 0 = D.bp ⟨e, he⟩ ⟨k, hk⟩ := by
  unfold ratsL
  rw [gd_r (List.ofFn D.dem) _ (D.nI + (e * D.K + k)) (e * D.K + k) 0 (by simp),
    gd_app_l _ _ _ _ (by rw [len_flat]; exact idx_lt he hk), gd_flat _ _ _ _ he hk]
theorem r_sl (e k : ℕ) (he : e < D.nE) (hk : k < D.K + 1) :
    (ratsL D B).getD (D.nI + (D.nE * D.K + (e * (D.K + 1) + k))) 0 = D.slope ⟨e, he⟩ ⟨k, hk⟩ := by
  unfold ratsL
  rw [gd_r (List.ofFn D.dem) _ _ (D.nE * D.K + (e * (D.K + 1) + k)) 0 (by simp),
    gd_r ((List.ofFn fun e => List.ofFn (D.bp e)).flatten) _ _ (e * (D.K + 1) + k) 0
      (by rw [len_flat]),
    gd_app_l _ _ _ _ (by rw [len_flat]; exact idx_lt he hk), gd_flat _ _ _ _ he hk]
theorem r_of (e k : ℕ) (he : e < D.nE) (hk : k < D.K + 1) :
    (ratsL D B).getD (D.nI + (D.nE * D.K + (D.nE * (D.K + 1) + (e * (D.K + 1) + k)))) 0 =
      D.offset ⟨e, he⟩ ⟨k, hk⟩ := by
  unfold ratsL
  rw [gd_r (List.ofFn D.dem) _ _ (D.nE * D.K + (D.nE * (D.K + 1) + (e * (D.K + 1) + k))) 0
      (by simp),
    gd_r ((List.ofFn fun e => List.ofFn (D.bp e)).flatten) _ _
      (D.nE * (D.K + 1) + (e * (D.K + 1) + k)) 0 (by rw [len_flat]),
    gd_r ((List.ofFn fun e => List.ofFn (D.slope e)).flatten) _ _ (e * (D.K + 1) + k) 0
      (by rw [len_flat]),
    gd_app_l _ _ _ _ (by rw [len_flat]; exact idx_lt he hk), gd_flat _ _ _ _ he hk]
theorem r_ext (e : ℕ) (he : e < D.nE) :
    (ratsL D B).getD (D.nI + (D.nE * D.K + (D.nE * (D.K + 1) + (D.nE * (D.K + 1) + e)))) 0 =
      D.ext ⟨e, he⟩ := by
  unfold ratsL
  rw [gd_r (List.ofFn D.dem) _ _ (D.nE * D.K + (D.nE * (D.K + 1) + (D.nE * (D.K + 1) + e))) 0
      (by simp),
    gd_r ((List.ofFn fun e => List.ofFn (D.bp e)).flatten) _ _
      (D.nE * (D.K + 1) + (D.nE * (D.K + 1) + e)) 0 (by rw [len_flat]),
    gd_r ((List.ofFn fun e => List.ofFn (D.slope e)).flatten) _ _ (D.nE * (D.K + 1) + e) 0
      (by rw [len_flat]),
    gd_r ((List.ofFn fun e => List.ofFn (D.offset e)).flatten) _ _ e 0 (by rw [len_flat]),
    gd_app_l _ _ _ _ (by simpa using he), gd_ofFn _ _ _ he]
theorem r_B :
    (ratsL D B).getD (D.nI + (D.nE * D.K + (D.nE * (D.K + 1) + (D.nE * (D.K + 1) + D.nE)))) 0 =
      B := by
  unfold ratsL
  rw [gd_r (List.ofFn D.dem) _ _ (D.nE * D.K + (D.nE * (D.K + 1) + (D.nE * (D.K + 1) + D.nE))) 0
      (by simp),
    gd_r ((List.ofFn fun e => List.ofFn (D.bp e)).flatten) _ _
      (D.nE * (D.K + 1) + (D.nE * (D.K + 1) + D.nE)) 0 (by rw [len_flat]),
    gd_r ((List.ofFn fun e => List.ofFn (D.slope e)).flatten) _ _ (D.nE * (D.K + 1) + D.nE) 0
      (by rw [len_flat]),
    gd_r ((List.ofFn fun e => List.ofFn (D.offset e)).flatten) _ _ D.nE 0 (by rw [len_flat]),
    gd_r (List.ofFn D.ext) _ _ 0 0 (by simp)]
  rfl
theorem n_tail (e : ℕ) (he : e < D.nE) :
    natAt (D.encodeWithBudget B) (4 + e) = (D.tail ⟨e, he⟩ : ℕ) := by
  rw [natAt_x _ _ _ (by omega)]; unfold natsL
  rw [gd_r [D.nV.bits, D.nE.bits, D.nI.bits, D.K.bits] _ _ e _ (by simp),
    gd_app_l _ _ _ _ (by simpa using he), gd_ofFn _ _ _ he, ofBits_bits']
theorem n_head (e : ℕ) (he : e < D.nE) :
    natAt (D.encodeWithBudget B) (4 + D.nE + e) = (D.head ⟨e, he⟩ : ℕ) := by
  rw [natAt_x _ _ _ (by omega)]; unfold natsL
  rw [gd_r [D.nV.bits, D.nE.bits, D.nI.bits, D.K.bits] _ _ (D.nE + e) _ (by simp; omega),
    gd_r (List.ofFn fun e => (D.tail e : ℕ).bits) _ _ e _ (by simp),
    gd_app_l _ _ _ _ (by simpa using he), gd_ofFn _ _ _ he, ofBits_bits']
theorem n_src (i : ℕ) (hi : i < D.nI) :
    natAt (D.encodeWithBudget B) (4 + 2 * D.nE + i) = (D.src ⟨i, hi⟩ : ℕ) := by
  rw [natAt_x _ _ _ (by omega)]; unfold natsL
  rw [gd_r [D.nV.bits, D.nE.bits, D.nI.bits, D.K.bits] _ _ (D.nE + (D.nE + i)) _ (by simp; omega),
    gd_r (List.ofFn fun e => (D.tail e : ℕ).bits) _ _ (D.nE + i) _ (by simp),
    gd_r (List.ofFn fun e => (D.head e : ℕ).bits) _ _ i _ (by simp),
    gd_app_l _ _ _ _ (by simpa using hi), gd_ofFn _ _ _ hi, ofBits_bits']
theorem n_snk (i : ℕ) (hi : i < D.nI) :
    natAt (D.encodeWithBudget B) (4 + 2 * D.nE + D.nI + i) = (D.snk ⟨i, hi⟩ : ℕ) := by
  rw [natAt_x _ _ _ (by omega)]; unfold natsL
  rw [gd_r [D.nV.bits, D.nE.bits, D.nI.bits, D.K.bits] _ _ (D.nE + (D.nE + (D.nI + i))) _
      (by simp; omega),
    gd_r (List.ofFn fun e => (D.tail e : ℕ).bits) _ _ (D.nE + (D.nI + i)) _ (by simp),
    gd_r (List.ofFn fun e => (D.head e : ℕ).bits) _ _ (D.nI + i) _ (by simp),
    gd_r (List.ofFn fun e => (D.src e : ℕ).bits) _ _ i _ (by simp),
    gd_ofFn _ _ _ hi, ofBits_bits']
theorem parse_correct : parse (D.encodeWithBudget B) = toInp D B := by
  unfold parse toInp
  rw [nat0, ce_x, ci_x]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply List.ext_getElem (by simp)
    intro e h1 h2
    have he : e < D.nE := by simpa using h1
    have hK := ck_x D B (by omega)
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    unfold edgeOf
    rw [ce_x, n_tail _ _ _ he, n_head _ _ _ he]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · apply List.ext_getElem (by simp [hK])
      intro k k1 k2
      have hk : k < D.K := by simpa [hK] using k1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [ratAt_x, show iBp (D.encodeWithBudget B) e k = D.nI + (e * D.K + k) by
        simp only [iBp, ci_x, hK]; ring, r_bp _ _ _ _ he hk]
    · apply List.ext_getElem (by simp [hK])
      intro k k1 k2
      have hk : k < D.K + 1 := by simpa [hK] using k1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [ratAt_x, show iSl (D.encodeWithBudget B) e k = D.nI + (D.nE * D.K + (e * (D.K + 1) + k)) by
        simp only [iSl, ci_x, ce_x, hK]; ring, r_sl _ _ _ _ he hk]
    · apply List.ext_getElem (by simp [hK])
      intro k k1 k2
      have hk : k < D.K + 1 := by simpa [hK] using k1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [ratAt_x, show iOf (D.encodeWithBudget B) e k =
          D.nI + (D.nE * D.K + (D.nE * (D.K + 1) + (e * (D.K + 1) + k))) by
        simp only [iOf, ci_x, ce_x, hK]; ring, r_of _ _ _ _ he hk]
    · rw [ratAt_x, show iExt (D.encodeWithBudget B) e =
          D.nI + (D.nE * D.K + (D.nE * (D.K + 1) + (D.nE * (D.K + 1) + e))) by
        simp only [iExt, ci_x, ce_x, hK]; ring, r_ext _ _ _ he]
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < D.nI := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    unfold commOf
    rw [ce_x, ci_x, n_src _ _ _ hi, n_snk _ _ _ hi, ratAt_x, r_dem _ _ _ hi]
  · rw [ratAt_x]
    rcases Nat.eq_zero_or_pos D.nE with h0 | h0
    · have : iExt (D.encodeWithBudget B) D.nE = D.nI + (D.nE * D.K + (D.nE * (D.K + 1) +
          (D.nE * (D.K + 1) + D.nE))) := by simp [iExt, ci_x, ce_x, h0]
      rw [this, r_B]
    · have hK := ck_x D B h0
      rw [show iExt (D.encodeWithBudget B) D.nE =
          D.nI + (D.nE * D.K + (D.nE * (D.K + 1) + (D.nE * (D.K + 1) + D.nE))) by
        simp only [iExt, ci_x, ce_x, hK]; ring, r_B]
end blocks
theorem frames_pt : ComputableInPolyTime frames encBits (encList encBits) :=
  computableInDegree_frames.computableInPolyTime
theorem ratT_pt : ComputableInPolyTime (fun x : List Bool => ratT.run ratT.q₀ x) encBits encBits :=
  (ComputableTidilyInPolyTime.of_linear
    (Transducer.computableTidilyInLinearTimeAndSpace ratT (fun _ => rfl))).computableInPolyTime
theorem getD_eq_drop (T : List (List Bool)) (i : ℕ) : T.getD i [] = (T.drop i).headD [] := by
  induction T generalizing i with
  | nil => simp
  | cons a T ih => cases i <;> simp
theorem getW_pt {γ : Type} {input : γ ↪ List Bool} {T : γ → List (List Bool)} {i : γ → ℕ}
    (hT : ComputableInPolyTime T input (encList encBits))
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => (T a).getD (i a) []) input encBits := by
  simp only [getD_eq_drop]
  exact (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
    ((ComputableTidilyInPolyTime.listDropWithInput hT.tidy hi.tidy).computableInPolyTime)
@[fun_prop] theorem natAt_pt {γ : Type} {input : γ ↪ List Bool} {f : γ → List Bool} {g : γ → ℕ}
    (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => natAt (f a) (g a)) input encNat :=
  ComputableInPolyTime.bitsToNat.comp (getW_pt (frames_pt.comp hf) hg)
@[fun_prop] theorem capAt_pt {γ : Type} {input : γ ↪ List Bool} {f : γ → List Bool} {g : γ → ℕ}
    (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => capAt (f a) (g a)) input encUnary :=
  ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.length_bits.comp hf) (natAt_pt hf hg)
@[fun_prop] theorem ce_pt {γ : Type} {input : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => ce (f a)) input encUnary :=
  capAt_pt hf (ComputableInPolyTime.const 1)
@[fun_prop] theorem ci_pt {γ : Type} {input : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => ci (f a)) input encUnary :=
  capAt_pt hf (ComputableInPolyTime.const 2)
@[fun_prop] theorem ck_pt {γ : Type} {input : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => ck (f a)) input encUnary :=
  capAt_pt hf (ComputableInPolyTime.const 3)
theorem mpre_pt : ComputableInPolyTime mpre encBits encUnary := by
  have h1 := ce_pt (ComputableInPolyTime.id' (encIn := encBits))
  have h2 := ci_pt (ComputableInPolyTime.id' (encIn := encBits))
  unfold mpre
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) h1))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) h2)
theorem rest_pt : ComputableInPolyTime rest encBits encBits := by
  have ht : ComputableInPolyTime (fun x => (frames x).take (mpre x)) encBits (encList encBits) :=
    (ComputableTidilyInPolyTime.listTakeWithInput frames_pt.tidy mpre_pt.tidy).computableInPolyTime
  have hc := (ComputableInPolyTime.encoding_length (encList encBits)).comp ht
  exact ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.id' (encIn := encBits)) hc
theorem toksU_pt : ComputableInPolyTime toksU encBits (encList encBits) :=
  frames_pt.comp (ratT_pt.comp rest_pt)
theorem ratOf_pt : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => ratOf p.1 p.2.1 p.2.2)
    (encPair encBits (encPair encBits encBits)) Encoding.encRat := by
  unfold ratOf
  have ha : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => ofBits p.2.1)
      (encPair encBits (encPair encBits encBits)) encNat :=
    ComputableInPolyTime.bitsToNat.comp
      ((ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.snd encBits (encPair encBits encBits)))
  have hd : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => ofBits p.2.2)
      (encPair encBits (encPair encBits encBits)) encNat :=
    ComputableInPolyTime.bitsToNat.comp
      ((ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.snd encBits (encPair encBits encBits)))
  have hs : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => p.1.headD false)
      (encPair encBits (encPair encBits encBits)) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (ComputableInPolyTime.fst encBits (encPair encBits encBits))
  fun_prop
theorem tokRat_pt {γ : Type} {input : γ ↪ List Bool} {T : γ → List (List Bool)} {i : γ → ℕ}
    (hT : ComputableInPolyTime T input (encList encBits))
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => tokRat (T a) (i a)) input Encoding.encRat := by
  have hg : ∀ k : ℕ, ComputableInPolyTime (fun a => (T a).getD (i a + k) []) input encBits :=
    fun k => getW_pt hT (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const k))
  have h0 := hg 0
  simp only [Nat.add_zero] at h0
  have hc := ratOf_pt.comp (h0.prod ((hg 1).prod (hg 2)))
  unfold tokRat
  exact hc
@[fun_prop] theorem ratAt_pt {γ : Type} {input : γ ↪ List Bool} {f : γ → List Bool} {g : γ → ℕ}
    (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => ratAt (f a) (g a)) input Encoding.encRat :=
  tokRat_pt (toksU_pt.comp hf) (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hg)
theorem parse_pt : ComputableInPolyTime parse encBits encInpB := by
  unfold parse edgeOf commOf iBp iSl iOf iExt
  fun_prop
theorem encRat_pt : ComputableInPolyTime (fun q : ℚ => CarbonPricingTraffic.encRat q)
    Encoding.encRat encBits := by
  have hneg : ComputableInPolyTime (fun q : ℚ => decide (q.num < 0)) Encoding.encRat encBool :=
    ComputableTidilyInPolyTime.intBin_isNeg.computableInPolyTime.comp ComputableInPolyTime.rat_num
  have hA : ComputableInPolyTime (fun q : ℚ => frame q.num.natAbs.bits) Encoding.encRat encBits :=
    (ComputableInPolyTime.bitsFrame encNat).comp
      (ComputableTidilyInPolyTime.intBin_natAbs.computableInPolyTime.comp ComputableInPolyTime.rat_num)
  have hD : ComputableInPolyTime (fun q : ℚ => frame q.den.bits) Encoding.encRat encBits :=
    (ComputableInPolyTime.bitsFrame encNat).comp ComputableInPolyTime.rat_den
  have h := ComputableInPolyTime.bitsCons hneg (ComputableInPolyTime.bitsAppend hA hD)
  simp only [encRat_eq]
  exact h
end CPT2.BITS
namespace CPT2
open Turing.MultiTapeTM
theorem bits_main : ∃ parse : List Bool → Inp,
    (∀ (D : CarbonPricingTraffic.RatNetwork) (B : ℚ), parse (D.encodeWithBudget B) = toInp D B) ∧
    ∀ f : Inp → ℚ, ComputableInPolyTime f encInpB Encoding.encRat →
      CarbonPricingTraffic.PolyTimeBits (fun bits => CarbonPricingTraffic.encRat (f (parse bits))) := by
  refine ⟨BITS.parse, BITS.parse_correct, fun f hf => ?_⟩
  have h := BITS.encRat_pt.comp (hf.comp BITS.parse_pt)
  exact Turing.MultiTapeTM.computableInPolyTime_to_tm2 h
end CPT2
end

open Turing.MultiTapeTM
theorem solution : ∃ parse : List Bool → CPT2.Inp,
    (∀ (D : CarbonPricingTraffic.RatNetwork) (B : ℚ), parse (D.encodeWithBudget B) = CPT2.toInp D B) ∧
    ∀ f : CPT2.Inp → ℚ, ComputableInPolyTime f CPT2.encInpB Encoding.encRat →
      CarbonPricingTraffic.PolyTimeBits (fun bits => CarbonPricingTraffic.encRat (f (parse bits))) :=
  CPT2.bits_main
