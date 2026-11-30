-- Prove2me | Definitions.hex_03.hex_f1.Def_LinearSetReconciliation327_Main_ZR_PhB1
-- name    : LinearSetReconciliation327_Main_ZR_PhB1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:31.478699+00:00
-- url     : https://prove2.me/theorems/03f1f252-3ec1-584d-b1a3-24707f2b5371
-- title:
--   Theorem 6.5 library chunk PhB1
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_97.hex_e8.Def_LinearSetReconciliation327_Main_ZR_D2Base

set_option maxHeartbeats 4000000

section

namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
section Helpers
variable {G : EmuGen} {progs : List Program} {E : RAMEnv}
theorem phb_loop (hG : LenOK G) {c : Ex} {s : St} (hc : c.depth ≤ 16)
    (I : ℕ → (ℕ → ℕ) → Prop) (A : ℕ) (F : (ℕ → ℕ) → Prop)
    (hstep : ∀ k m, I k m → c.eval E m ≠ 0 → 0 < k ∧
      WP G progs E s m (fun c1 m1 => c.size + 1 + c1 + 1 ≤ A ∧ I (k - 1) m1))
    (hexit : ∀ k m, I k m → c.eval E m = 0 → F m) :
    ∀ k m, I k m → WP G progs E (.loop c s) m (fun c' m' => c' ≤ A * k + (c.size + 1) ∧ F m') := by
  intro k
  induction k with
  | zero =>
    intro m hI
    refine wp_loop hc (fun h0 => ⟨by omega, hexit 0 m hI h0⟩) (fun h1 => ?_)
    exact absurd (hstep 0 m hI h1).1 (lt_irrefl 0)
  | succ k ih =>
    intro m hI
    refine wp_loop hc (fun h0 => ⟨by rw [Nat.mul_succ]; omega, hexit _ m hI h0⟩) (fun h1 => ?_)
    refine wp_mono (hstep _ m hI h1).2 ?_
    rintro c1 m1 ⟨hA, hI1⟩
    rw [Nat.add_sub_cancel] at hI1
    refine wp_mono (ih m1 hI1) ?_
    rintro c2 m2 ⟨hc2, hF⟩
    exact ⟨by rw [Nat.mul_succ]; omega, hF⟩
theorem phb_st {a v : Ex} {m : ℕ → ℕ} {Q : ℕ → (ℕ → ℕ) → Prop} (K0 : ℕ)
    (hsz : a.size + v.size + 1 ≤ K0) (ha : a.depth ≤ 16) (hv : v.depth ≤ 15) {A V : ℕ}
    (hA : a.eval E m = A) (hV : v.eval E m = V)
    (h : ∀ c m', c ≤ K0 → m' A = V → (∀ x, x ≠ A → m' x = m x) → Q c m') :
    WP G progs E (.store a v) m Q :=
  wp_store ha hv (by
    rw [hA, hV]
    exact h _ _ hsz (Function.update_self _ _ _) (fun x hx => Function.update_of_ne hx _ _))
end Helpers
section Eval
variable {E : RAMEnv} {m : ℕ → ℕ}
theorem phb_ev_c {v : ℕ} (h : v < 2 ^ E.W) : (Ex.c v).eval E m = v := Nat.mod_eq_of_lt h
theorem phb_ev_detc {k : ℕ} (hk : k < 2 ^ E.W) (hd : E.det k < 2 ^ E.W) :
    (Ex.det (.c k)).eval E m = E.det k := by
  show E.det (k % 2 ^ E.W) % 2 ^ E.W = _
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hd]
theorem phb_ev_add {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x + y < 2 ^ E.W) : (Ex.add a b).eval E m = x + y := by
  show (a.eval E m + b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt h]
theorem phb_ev_mul {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x * y < 2 ^ E.W) : (Ex.mul a b).eval E m = x * y := by
  show (a.eval E m * b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt h]
theorem phb_ev_m {a : Ex} {x : ℕ} (ha : a.eval E m = x) : (Ex.m a).eval E m = m x % 2 ^ E.W := by
  show m (a.eval E m) % 2 ^ E.W = _
  rw [ha]
theorem phb_ev_lt {a b : Ex} {x y : ℕ} (hW : 1 ≤ E.W) (ha : a.eval E m = x) (hb : b.eval E m = y) :
    (Ex.lt a b).eval E m = if x < y then 1 else 0 := by
  show (if a.eval E m < b.eval E m then 1 else 0) % 2 ^ E.W = _
  have : 1 < 2 ^ E.W := Nat.one_lt_two_pow (by omega)
  rw [ha, hb]; split_ifs <;> simp [Nat.mod_eq_of_lt this]
end Eval
def adr (E : RAMEnv) (d ℓ k : ℕ) : ℕ := E.det dFree + d * ℓ + k * d
structure Cx (E : RAMEnv) (d ℓ w s : ℕ) : Prop where
  W8 : 8 ≤ E.W
  vbE : vbOf E = E.det dVB
  vbL : vbOf E + 4096 ≤ E.det dFree
  hd : E.det dD = d
  hl : E.det dEll = ℓ
  hw : E.det dW = w
  hs : s < ℓ
  dpos : 1 ≤ d
  wlt : w < 2 ^ E.W
  arr : E.det dFree + d * ℓ + 8 * d + 2 < 2 ^ E.W
def eR (k : ℕ) : Ex := .m (scalE k)
def eD : Ex := .det (.c dD)
def eEll : Ex := .det (.c dEll)
def eS : Ex := eR sCol
def eKb : Ex := .mod eS (.det (.c dW))
def eBase (k : ℕ) : Ex := .add (.add (.det (.c dFree)) (.mul eD eEll)) (.mul (.c k) eD)
def eA (k : ℕ) (e : Ex) : Ex := .add (eBase k) e
def ePR : Ex := .add (.add (.det (.c dFree)) (.mul (eR 6) eEll)) eS
def pb_eTplPw : Ex := .det (.add (.add (.det (.c dTpl)) (.mul (.c 16) eS)) (.c tPw))
def eBit (e : Ex) : Ex := .band (.shr (.m e) eKb) (.c 1)
def stInc (k : ℕ) : St := .store (scalE k) (.add (eR k) (.c 1))
def stZero (k : ℕ) : St := .store (scalE k) (.c 0)
section CxEval
variable {E : RAMEnv} {m : ℕ → ℕ} {d ℓ w s : ℕ} (C : Cx E d ℓ w s)
include C
theorem Cx.P8 : 256 ≤ 2 ^ E.W :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) C.W8)
theorem Cx.freeP : E.det dFree < 2 ^ E.W := by have := C.arr; omega
theorem Cx.ev_scal {k : ℕ} (hk : k ≤ 4096) : (scalE k).eval E m = vbOf E + k := by
  have h1 := C.vbL; have h2 := C.arr; have h3 := C.P8
  unfold scalE
  refine phb_ev_add (phb_ev_detc (by simp only [dVB]; omega) (by rw [← C.vbE]; omega))
    (phb_ev_c (by omega)) (by rw [← C.vbE]; omega) |>.trans (by rw [C.vbE])
theorem Cx.ev_R {k : ℕ} (hk : k ≤ 4096) : (eR k).eval E m = m (vbOf E + k) % 2 ^ E.W :=
  phb_ev_m (C.ev_scal hk)
theorem Cx.ev_R' {k v : ℕ} (hk : k ≤ 4096) (hv : m (vbOf E + k) = v) (hvP : v < 2 ^ E.W) :
    (eR k).eval E m = v := by
  rw [C.ev_R hk, hv, Nat.mod_eq_of_lt hvP]
theorem Cx.ev_D : eD.eval E m = d := by
  have h2 := C.arr; have h3 := C.P8
  unfold eD; rw [phb_ev_detc (by simp only [dD]; omega) (by rw [C.hd]; omega), C.hd]
theorem Cx.ev_Ell : eEll.eval E m = ℓ := by
  have h2 := C.arr; have h3 := C.P8; have := C.hs
  have : ℓ ≤ d * ℓ := Nat.le_mul_of_pos_left ℓ C.dpos
  unfold eEll; rw [phb_ev_detc (by simp only [dEll]; omega) (by rw [C.hl]; omega), C.hl]
theorem Cx.ev_S (hsc : m (scal E sCol) = s) : eS.eval E m = s := by
  have h2 := C.arr; have := C.hs
  have : ℓ ≤ d * ℓ := Nat.le_mul_of_pos_left ℓ C.dpos
  exact C.ev_R' (by simp [sCol]) hsc (by omega)
theorem Cx.ev_K (hsc : m (scal E sCol) = s) : eKb.eval E m = s % w := by
  have h3 := C.P8; have := C.wlt
  unfold eKb
  show (eS.eval E m % (Ex.det (.c dW)).eval E m) % 2 ^ E.W = _
  rw [C.ev_S hsc, phb_ev_detc (by simp only [dW]; omega) (by rw [C.hw]; omega), C.hw]
  have : s % w ≤ s := Nat.mod_le _ _
  have := C.hs; have := C.arr
  have : ℓ ≤ d * ℓ := Nat.le_mul_of_pos_left ℓ C.dpos
  exact Nat.mod_eq_of_lt (by omega)
theorem Cx.ev_Base {k : ℕ} (hk : k ≤ 7) : (eBase k).eval E m = adr E d ℓ k := by
  have h2 := C.arr; have h3 := C.P8
  have hkd : k * d ≤ 7 * d := Nat.mul_le_mul_right d hk
  unfold eBase adr
  refine phb_ev_add (phb_ev_add (phb_ev_detc (by simp only [dFree]; omega) (by omega))
    (phb_ev_mul C.ev_D C.ev_Ell (by omega)) (by omega)) (phb_ev_mul (phb_ev_c (by omega)) C.ev_D
    (by omega)) (by omega)
theorem Cx.ev_A {k : ℕ} (hk : k ≤ 7) {e : Ex} {i : ℕ} (he : e.eval E m = i) (hi : i ≤ d) :
    (eA k e).eval E m = adr E d ℓ k + i := by
  have h2 := C.arr
  have hkd : k * d ≤ 7 * d := Nat.mul_le_mul_right d hk
  exact phb_ev_add (C.ev_Base hk) he (by unfold adr; omega)
theorem Cx.jl_lt {j : ℕ} (hj : j < d) : j * ℓ + s < d * ℓ := by
  have := C.hs
  have : (j + 1) * ℓ ≤ d * ℓ := Nat.mul_le_mul_right ℓ hj
  rw [Nat.add_mul, one_mul] at this; omega
theorem Cx.ev_PR (hsc : m (scal E sCol) = s) {j : ℕ} (hj6 : m (vbOf E + 6) = j) (hj : j < d) :
    ePR.eval E m = E.det dFree + j * ℓ + s := by
  have h2 := C.arr; have h3 := C.P8
  have := C.jl_lt hj
  unfold ePR
  refine phb_ev_add (phb_ev_add (phb_ev_detc (by simp only [dFree]; omega) (by omega))
    (phb_ev_mul (C.ev_R' (by omega) hj6 (by omega)) C.ev_Ell (by omega)) (by omega))
    (C.ev_S hsc) (by omega)
theorem Cx.ev_Bit (hsc : m (scal E sCol) = s) {e : Ex} {x : ℕ} (he : e.eval E m = x) :
    (eBit e).eval E m = m x % 2 ^ E.W / 2 ^ (s % w) % 2 := by
  have h3 := C.P8
  unfold eBit
  show ((((Ex.m e).eval E m / 2 ^ eKb.eval E m) % 2 ^ E.W) &&& (1 % 2 ^ E.W)) % 2 ^ E.W = _
  rw [phb_ev_m he, C.ev_K hsc, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ E.W), Nat.and_one_is_mod]
  have hW : 2 ∣ 2 ^ E.W := dvd_pow_self 2 (by have := C.W8; omega)
  rw [Nat.mod_mod_of_dvd _ hW]
  have h2 : (m x % 2 ^ E.W / 2 ^ (s % w)) % 2 < 2 := Nat.mod_lt _ two_pos
  exact Nat.mod_eq_of_lt (by omega)
end CxEval
theorem lay_PR (E : RAMEnv) : (lay E).PR = E.det dFree := rfl
theorem Cx.lay_CW {E : RAMEnv} {d ℓ w s : ℕ} (C : Cx E d ℓ w s) : (lay E).CW = adr E d ℓ 0 := by
  show E.det dFree + E.det dD * E.det dEll = _
  rw [C.hd, C.hl]; unfold adr; ring
theorem Cx.lay_CF {E : RAMEnv} {d ℓ w s : ℕ} (C : Cx E d ℓ w s) : (lay E).CF = adr E d ℓ 1 := by
  show E.det dFree + E.det dD * E.det dEll + E.det dD = _
  rw [C.hd, C.hl]; unfold adr; ring
theorem Cx.lay_MM {E : RAMEnv} {d ℓ w s : ℕ} (C : Cx E d ℓ w s) : (lay E).MM = adr E d ℓ 2 := by
  show E.det dFree + E.det dD * E.det dEll + E.det dD + E.det dD = _
  rw [C.hd, C.hl]; unfold adr; ring
theorem Cx.lay_BP {E : RAMEnv} {d ℓ w s : ℕ} (C : Cx E d ℓ w s) : (lay E).BP = adr E d ℓ 3 := by
  show E.det dFree + E.det dD * E.det dEll + E.det dD + E.det dD + E.det dD = _
  rw [C.hd, C.hl]; unfold adr; ring
theorem Cx.lay_top {E : RAMEnv} {d ℓ w s : ℕ} (C : Cx E d ℓ w s) : adr E d ℓ 7 ≤ (lay E).top := by
  show _ ≤ E.det dFree + E.det dD * E.det dEll + E.det dD + E.det dD + E.det dD + E.det dD +
    E.det dD + E.det dD + E.det dD + E.det dEll + 1 + E.det dD * E.det dB + E.det dT
  rw [C.hd, C.hl]; unfold adr; nlinarith
def hintB (E : RAMEnv) (m : ℕ → ℕ) (j : ℕ) : Bool :=
  decide (m ((lay E).CF + j) % 2 ^ E.W = 0) || decide (m ((lay E).MM + j) % 2 ^ E.W ≠ 0)
def oneB (E : RAMEnv) (k : ℕ) (m : ℕ → ℕ) (j : ℕ) : Bool :=
  !hintB E m j && decide (m ((lay E).CW + j) % 2 ^ E.W / 2 ^ k % 2 = 1)
def hintC : Ex := .bor (.lt (.m (eA 1 (eR 6))) (.c 1)) (.lt (.c 0) (.m (eA 2 (eR 6))))
def clsSt : St :=
  .ite hintC (.seq (.store (eA 5 (eR 7)) (eR 6)) (stInc 7))
    (.ite (eBit (eA 0 (eR 6)))
      (.seq (.store (eA 6 (eR 8)) (eR 6)) (.seq (stInc 8) (.store (eA 3 (eR 6)) (.c 1)))) .skip)
def body1 : St :=
  .seq (.store (eA 3 (eR 6)) (.c 0)) (.seq (.store (eA 4 (eR 6)) (.c 0)) (.seq clsSt (stInc 6)))
def ph1 : St := .seq (stZero 7) (.seq (stZero 8) (.seq (stZero 6) (.loop (.lt (eR 6) eD) body1)))
def Rest1 (E : RAMEnv) (d ℓ k : ℕ) (m0 m : ℕ → ℕ) (j : ℕ) : Prop :=
  m (vbOf E + 7) = ((List.range j).filter (hintB E m0)).length ∧
  m (vbOf E + 8) = ((List.range j).filter (oneB E k m0)).length ∧
  (∀ i < ((List.range j).filter (hintB E m0)).length,
    m (adr E d ℓ 5 + i) = ((List.range j).filter (hintB E m0)).getD i 0) ∧
  (∀ i < ((List.range j).filter (oneB E k m0)).length,
    m (adr E d ℓ 6 + i) = ((List.range j).filter (oneB E k m0)).getD i 0) ∧
  (∀ i < j, m (adr E d ℓ 3 + i) = if oneB E k m0 i then 1 else 0) ∧
  (∀ i < j, m (adr E d ℓ 4 + i) = 0) ∧
  (∀ x, x ≠ vbOf E + 6 → x ≠ vbOf E + 7 → x ≠ vbOf E + 8 →
    (x < adr E d ℓ 3 ∨ adr E d ℓ 7 ≤ x) → m x = m0 x)
theorem filt_succ (p : ℕ → Bool) (j : ℕ) :
    (List.range (j + 1)).filter p = (List.range j).filter p ++ (if p j then [j] else []) := by
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : p j <;> simp [List.filter, h]
theorem filt_len_le (p : ℕ → Bool) (j : ℕ) : ((List.range j).filter p).length ≤ j :=
  le_trans (List.length_filter_le _ _) (by simp)
theorem getD_app_left (l : List ℕ) (x : List ℕ) (i : ℕ) (h : i < l.length) :
    (l ++ x).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_single (l : List ℕ) (j : ℕ) : (l ++ [j]).getD l.length 0 = j := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp
section P1
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {d ℓ w s : ℕ}
theorem hintC_eval (C : Cx E d ℓ w s) {m0 m : ℕ → ℕ} {j : ℕ} (hj : j < d)
    (h6 : m (vbOf E + 6) = j) (hCF : m (adr E d ℓ 1 + j) = m0 ((lay E).CF + j))
    (hMM : m (adr E d ℓ 2 + j) = m0 ((lay E).MM + j)) :
    hintC.eval E m = if hintB E m0 j then 1 else 0 := by
  have h2 := C.arr
  have hj' : (eR 6).eval E m = j := C.ev_R' (by omega) h6 (by omega)
  have e1 := phb_ev_m (m := m) (C.ev_A (k := 1) (by omega) hj' hj.le)
  have e2 := phb_ev_m (m := m) (C.ev_A (k := 2) (by omega) hj' hj.le)
  have hP : 1 < 2 ^ E.W := by have := C.P8; omega
  show ((Ex.lt (.m (eA 1 (eR 6))) (.c 1)).eval E m ||| (Ex.lt (.c 0) (.m (eA 2 (eR 6)))).eval E m)
    % 2 ^ E.W = _
  rw [phb_ev_lt (by have := C.W8; omega) e1 (phb_ev_c hP),
    phb_ev_lt (by have := C.W8; omega) (phb_ev_c (by omega)) e2, hCF, hMM]
  unfold hintB
  generalize m0 ((lay E).CF + j) % 2 ^ E.W = a
  generalize m0 ((lay E).MM + j) % 2 ^ E.W = b
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha hb; simp [Nat.mod_eq_of_lt hP]
  · subst ha; rw [if_pos (by omega), if_pos (by omega)]; simp [hb, Nat.mod_eq_of_lt hP]
  · subst hb; rw [if_neg (by omega), if_neg (by omega)]; simp [ha]
  · rw [if_neg (by omega), if_pos (by omega)]; simp [ha, hb, Nat.mod_eq_of_lt hP]
theorem entries_succ {m m' : ℕ → ℕ} (base : ℕ) (L : List ℕ) (b : Bool) (j : ℕ)
    (hL : ∀ i < L.length, m (base + i) = L.getD i 0)
    (hnew : b = true → m' (base + L.length) = j)
    (hfr : ∀ i < L.length, m' (base + i) = m (base + i)) :
    ∀ i < (L ++ if b then [j] else []).length,
      m' (base + i) = (L ++ if b then [j] else []).getD i 0 := by
  intro i hi
  by_cases hiL : i < L.length
  · rw [hfr i hiL, hL i hiL, getD_app_left _ _ _ hiL]
  · cases b
    · simp at hi; omega
    · simp at hi
      have : i = L.length := by omega
      subst this
      rw [hnew rfl]; simp
theorem rest1_step (C : Cx E d ℓ w s) {k : ℕ} {m0 m m' : ℕ → ℕ} {j : ℕ} (hj : j < d)
    (hR : Rest1 E d ℓ k m0 m j) (hBD : m (adr E d ℓ 4 + j) = 0)
    (h7 : m' (vbOf E + 7) = ((List.range j).filter (hintB E m0)).length +
      (if hintB E m0 j then 1 else 0))
    (h8 : m' (vbOf E + 8) = ((List.range j).filter (oneB E k m0)).length +
      (if oneB E k m0 j then 1 else 0))
    (h5 : hintB E m0 j = true →
      m' (adr E d ℓ 5 + ((List.range j).filter (hintB E m0)).length) = j)
    (h6 : oneB E k m0 j = true →
      m' (adr E d ℓ 6 + ((List.range j).filter (oneB E k m0)).length) = j)
    (h3 : m' (adr E d ℓ 3 + j) = if oneB E k m0 j then 1 else 0)
    (hfr : ∀ x, x ≠ vbOf E + 7 → x ≠ vbOf E + 8 → x ≠ adr E d ℓ 3 + j →
      x ≠ adr E d ℓ 5 + ((List.range j).filter (hintB E m0)).length →
      x ≠ adr E d ℓ 6 + ((List.range j).filter (oneB E k m0)).length → m' x = m x) :
    Rest1 E d ℓ k m0 m' (j + 1) := by
  have hv := C.vbL; have ha := C.arr
  obtain ⟨r7, r8, rJ, rP, rBP, rBD, rfr⟩ := hR
  have hHJ := filt_len_le (hintB E m0) j
  have hPJ := filt_len_le (oneB E k m0) j
  unfold Rest1
  rw [filt_succ, filt_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h7]; split_ifs <;> simp
  · rw [h8]; split_ifs <;> simp
  · refine entries_succ _ _ _ _ rJ h5 (fun i hi => hfr _ ?_ ?_ ?_ ?_ ?_) <;> unfold adr <;> omega
  · refine entries_succ _ _ _ _ rP h6 (fun i hi => hfr _ ?_ ?_ ?_ ?_ ?_) <;> unfold adr <;> omega
  · intro i hi
    by_cases hij : i < j
    · rw [hfr _ (by unfold adr; omega) (by unfold adr; omega) (by unfold adr; omega)
        (by unfold adr; omega) (by unfold adr; omega), rBP i hij]
    · have : i = j := by omega
      subst this; exact h3
  · intro i hi
    rw [hfr _ (by unfold adr; omega) (by unfold adr; omega) (by unfold adr; omega)
        (by unfold adr; omega) (by unfold adr; omega)]
    by_cases hij : i < j
    · exact rBD i hij
    · have : i = j := by omega
      subst this; exact hBD
  · intro x x6 x7 x8 hx
    rw [hfr _ x7 x8 (by unfold adr at hx ⊢; omega) (by unfold adr at hx ⊢; omega)
      (by unfold adr at hx ⊢; omega)]
    exact rfr x x6 x7 x8 hx
theorem cls_ok (hG : LenOK G) (C : Cx E d ℓ w s) {m0 m : ℕ → ℕ} {j : ℕ} (hj : j < d)
    (hsc : m (vbOf E + 3) = s) (h6 : m (vbOf E + 6) = j)
    (hR : Rest1 E d ℓ (s % w) m0 m j) (hBP : m (adr E d ℓ 3 + j) = 0)
    (hBD : m (adr E d ℓ 4 + j) = 0)
    (hCF : m (adr E d ℓ 1 + j) = m0 ((lay E).CF + j))
    (hMM : m (adr E d ℓ 2 + j) = m0 ((lay E).MM + j))
    (hCW : m (adr E d ℓ 0 + j) = m0 ((lay E).CW + j)) :
    WP G progs E clsSt m (fun c m' => c ≤ 400 ∧ m' (vbOf E + 6) = j ∧ m' (vbOf E + 3) = s ∧
      Rest1 E d ℓ (s % w) m0 m' (j + 1)) := by
  have hv := C.vbL; have ha := C.arr
  have hP := C.P8
  have h7 := hR.1
  have h8 := hR.2.1
  have hHJ := filt_len_le (hintB E m0) j
  have hPJ := filt_len_le (oneB E (s % w) m0) j
  have hsc' : m (scal E sCol) = s := hsc
  have hj6 : (eR 6).eval E m = j := C.ev_R' (by omega) h6 (by omega)
  have hsz : hintC.size ≤ 100 := by decide
  refine wp_ite (by decide) (fun hc => ?_) (fun hc => ?_)
  · rw [hintC_eval C hj h6 hCF hMM] at hc
    have hb : hintB E m0 j = true := by
      cases h : hintB E m0 j
      · rw [h] at hc; exact absurd rfl hc
      · rfl
    have ho : oneB E (s % w) m0 j = false := by simp [oneB, hb]
    refine wp_seq (phb_st 40 (by decide) (by decide) (by decide)
      (C.ev_A (k := 5) (by omega) (C.ev_R' (by omega) h7 (by omega)) (by omega)) hj6 ?_)
    intro c1 m1 hc1 hm1 hf1
    have h7' : m1 (vbOf E + 7) = ((List.range j).filter (hintB E m0)).length := by
      rw [hf1 _ (by unfold adr; omega)]; exact h7
    refine phb_st 40 (by decide) (by decide) (by decide) (C.ev_scal (k := 7) (by omega))
      (phb_ev_add (C.ev_R' (by omega) h7' (by omega)) (phb_ev_c (by omega)) (by omega)) ?_
    intro c2 m2 hc2 hm2 hf2
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hf2 _ (by omega), hf1 _ (by unfold adr; omega), h6]
    · rw [hf2 _ (by omega), hf1 _ (by unfold adr; omega), hsc]
    · refine rest1_step C hj hR hBD ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hm2, if_pos hb]
      · rw [hf2 _ (by omega), hf1 _ (by unfold adr; omega), h8, ho]; simp
      · intro _; rw [hf2 _ (by unfold adr; omega), hm1]
      · intro h; rw [ho] at h; exact absurd h (by simp)
      · rw [hf2 _ (by unfold adr; omega), hf1 _ (by unfold adr; omega), hBP, ho]; simp
      · intro x x7 _ _ x5 _
        rw [hf2 _ x7, hf1 _ x5]
  · rw [hintC_eval C hj h6 hCF hMM] at hc
    have hb : hintB E m0 j = false := by
      cases h : hintB E m0 j
      · rfl
      · rw [h] at hc; exact absurd hc (by simp)
    have hbit := C.ev_Bit (m := m) hsc' (C.ev_A (k := 0) (by omega) hj6 hj.le)
    rw [hCW] at hbit
    have hoe : oneB E (s % w) m0 j =
        decide (m0 ((lay E).CW + j) % 2 ^ E.W / 2 ^ (s % w) % 2 = 1) := by simp [oneB, hb]
    have hsz2 : (eBit (eA 0 (eR 6))).size ≤ 100 := by decide
    refine wp_ite (by decide) (fun hc2 => ?_) (fun hc2 => ?_)
    · rw [hbit] at hc2
      have ho : oneB E (s % w) m0 j = true := by rw [hoe]; simp; omega
      refine wp_seq (phb_st 40 (by decide) (by decide) (by decide)
        (C.ev_A (k := 6) (by omega) (C.ev_R' (by omega) h8 (by omega)) (by omega)) hj6 ?_)
      intro c1 m1 hc1 hm1 hf1
      have h8' : m1 (vbOf E + 8) = ((List.range j).filter (oneB E (s % w) m0)).length := by
        rw [hf1 _ (by unfold adr; omega)]; exact h8
      refine wp_seq (phb_st 40 (by decide) (by decide) (by decide) (C.ev_scal (k := 8) (by omega))
        (phb_ev_add (C.ev_R' (by omega) h8' (by omega)) (phb_ev_c (by omega)) (by omega)) ?_)
      intro c2 m2 hc2' hm2 hf2
      have h6'' : m2 (vbOf E + 6) = j := by
        rw [hf2 _ (by omega), hf1 _ (by unfold adr; omega), h6]
      refine phb_st 40 (by decide) (by decide) (by decide)
        (C.ev_A (k := 3) (by omega) (C.ev_R' (by omega) h6'' (by omega)) hj.le) (phb_ev_c (by omega)) ?_
      intro c3 m3 hc3 hm3 hf3
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [hf3 _ (by unfold adr; omega), h6'']
      · rw [hf3 _ (by unfold adr; omega), hf2 _ (by omega), hf1 _ (by unfold adr; omega), hsc]
      · refine rest1_step C hj hR hBD ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hf3 _ (by unfold adr; omega), hf2 _ (by omega), hf1 _ (by unfold adr; omega), h7, hb]
          simp
        · rw [hf3 _ (by unfold adr; omega), hm2, if_pos ho]
        · intro h; rw [hb] at h; exact absurd h (by simp)
        · intro _; rw [hf3 _ (by unfold adr; omega), hf2 _ (by unfold adr; omega), hm1]
        · rw [hm3, if_pos ho]
        · intro x _ x8 x3 _ x6
          rw [hf3 _ x3, hf2 _ x8, hf1 _ x6]
    · rw [hbit] at hc2
      have ho : oneB E (s % w) m0 j = false := by rw [hoe]; simp; omega
      refine wp_skip ⟨by omega, h6, hsc, ?_⟩
      refine rest1_step C hj hR hBD ?_ ?_ ?_ ?_ ?_ ?_
      · rw [h7, hb]; simp
      · rw [h8, ho]; simp
      · intro h; rw [hb] at h; exact absurd h (by simp)
      · intro h; rw [ho] at h; exact absurd h (by simp)
      · rw [hBP, ho]; simp
      · intro x _ _ _ _ _; rfl
theorem rest1_upd6 (C : Cx E d ℓ w s) {k : ℕ} {m0 m m' : ℕ → ℕ} {j : ℕ}
    (hR : Rest1 E d ℓ k m0 m j) (h : ∀ x, x ≠ vbOf E + 6 → m' x = m x) : Rest1 E d ℓ k m0 m' j := by
  have hv := C.vbL
  obtain ⟨r7, r8, rJ, rP, rBP, rBD, rfr⟩ := hR
  refine ⟨by rw [h _ (by omega), r7], by rw [h _ (by omega), r8], fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun x x6 x7 x8 hx => ?_⟩
  · rw [h _ (by unfold adr; omega), rJ i hi]
  · rw [h _ (by unfold adr; omega), rP i hi]
  · rw [h _ (by unfold adr; omega), rBP i hi]
  · rw [h _ (by unfold adr; omega), rBD i hi]
  · rw [h _ x6, rfr x x6 x7 x8 hx]
theorem rest1_upd34 (C : Cx E d ℓ w s) {k : ℕ} {m0 m m' : ℕ → ℕ} {j : ℕ} (hj : j < d)
    (hR : Rest1 E d ℓ k m0 m j)
    (h : ∀ x, x ≠ adr E d ℓ 3 + j → x ≠ adr E d ℓ 4 + j → m' x = m x) : Rest1 E d ℓ k m0 m' j := by
  have hv := C.vbL
  have hHJ := filt_len_le (hintB E m0) j
  have hPJ := filt_len_le (oneB E k m0) j
  obtain ⟨r7, r8, rJ, rP, rBP, rBD, rfr⟩ := hR
  refine ⟨by rw [h _ (by unfold adr; omega) (by unfold adr; omega), r7],
    by rw [h _ (by unfold adr; omega) (by unfold adr; omega), r8], fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun x x6 x7 x8 hx => ?_⟩
  · rw [h _ (by unfold adr; omega) (by unfold adr; omega), rJ i hi]
  · rw [h _ (by unfold adr; omega) (by unfold adr; omega), rP i hi]
  · rw [h _ (by unfold adr; omega) (by unfold adr; omega), rBP i hi]
  · rw [h _ (by unfold adr; omega) (by unfold adr; omega), rBD i hi]
  · rw [h _ (by unfold adr at hx ⊢; omega) (by unfold adr at hx ⊢; omega), rfr x x6 x7 x8 hx]
theorem body1_ok (hG : LenOK G) (C : Cx E d ℓ w s) {m0 m : ℕ → ℕ} {j : ℕ} (hj : j < d)
    (hsc : m (vbOf E + 3) = s) (h6 : m (vbOf E + 6) = j)
    (hR : Rest1 E d ℓ (s % w) m0 m j) :
    WP G progs E body1 m (fun c m' => c ≤ 550 ∧ m' (vbOf E + 6) = j + 1 ∧ m' (vbOf E + 3) = s ∧
      Rest1 E d ℓ (s % w) m0 m' (j + 1)) := by
  have hv := C.vbL; have ha := C.arr
  have hP := C.P8
  have hj6 : (eR 6).eval E m = j := C.ev_R' (by omega) h6 (by omega)
  have rfr := hR.2.2.2.2.2.2
  refine wp_seq (phb_st 40 (by decide) (by decide) (by decide)
    (C.ev_A (k := 3) (by omega) hj6 hj.le) (phb_ev_c (by omega)) ?_)
  intro c1 m1 hc1 hm1 hf1
  have h6' : m1 (vbOf E + 6) = j := by rw [hf1 _ (by unfold adr; omega), h6]
  refine wp_seq (phb_st 40 (by decide) (by decide) (by decide)
    (C.ev_A (k := 4) (by omega) (C.ev_R' (by omega) h6' (by omega)) hj.le) (phb_ev_c (by omega)) ?_)
  intro c2 m2 hc2 hm2 hf2
  have e2 : ∀ x, x ≠ adr E d ℓ 3 + j → x ≠ adr E d ℓ 4 + j → m2 x = m x := by
    intro x h3 h4; rw [hf2 _ h4, hf1 _ h3]
  have hrd : ∀ i ≤ 2, m2 (adr E d ℓ i + j) = m (adr E d ℓ i + j) := by
    intro i hi
    have : i * d ≤ 2 * d := Nat.mul_le_mul_right d hi
    exact e2 _ (by unfold adr; omega) (by unfold adr; omega)
  have hm0 : ∀ i ≤ 2, m (adr E d ℓ i + j) = m0 (adr E d ℓ i + j) := by
    intro i hi
    have : i * d ≤ 2 * d := Nat.mul_le_mul_right d hi
    exact rfr _ (by unfold adr; omega) (by unfold adr; omega) (by unfold adr; omega)
      (Or.inl (by unfold adr; omega))
  refine wp_seq (wp_mono (cls_ok hG C hj (by rw [e2 _ (by unfold adr; omega)
      (by unfold adr; omega), hsc])
    (by rw [e2 _ (by unfold adr; omega) (by unfold adr; omega), h6]) (rest1_upd34 C hj hR e2)
    (by rw [hf2 _ (by unfold adr; omega), hm1]) hm2
    (by rw [hrd 1 (by omega), hm0 1 (by omega), C.lay_CF])
    (by rw [hrd 2 (by omega), hm0 2 (by omega), C.lay_MM])
    (by rw [hrd 0 (by omega), hm0 0 (by omega), C.lay_CW])) ?_)
  rintro c3 m3 ⟨hc3, h63, h33, hR3⟩
  refine phb_st 40 (by decide) (by decide) (by decide) (C.ev_scal (k := 6) (by omega))
    (phb_ev_add (C.ev_R' (by omega) h63 (by omega)) (phb_ev_c (by omega)) (by omega)) ?_
  intro c4 m4 hc4 hm4 hf4
  exact ⟨by omega, hm4, by rw [hf4 _ (by omega), h33], rest1_upd6 C hR3 hf4⟩
theorem ph1_ok (hG : LenOK G) (C : Cx E d ℓ w s) {m : ℕ → ℕ} (hsc : m (vbOf E + 3) = s) :
    WP G progs E ph1 m (fun c m1 => c ≤ 600 * d + 200 ∧ m1 (vbOf E + 3) = s ∧
      Rest1 E d ℓ (s % w) m m1 d) := by
  have hv := C.vbL; have ha := C.arr
  have hP := C.P8
  refine wp_seq (phb_st 20 (by decide) (by decide) (by decide) (C.ev_scal (k := 7) (by omega))
    (phb_ev_c (by omega)) ?_)
  intro c1 m1 hc1 hm1 hf1
  refine wp_seq (phb_st 20 (by decide) (by decide) (by decide) (C.ev_scal (k := 8) (by omega))
    (phb_ev_c (by omega)) ?_)
  intro c2 m2 hc2 hm2 hf2
  refine wp_seq (phb_st 20 (by decide) (by decide) (by decide) (C.ev_scal (k := 6) (by omega))
    (phb_ev_c (by omega)) ?_)
  intro c3 m3 hc3 hm3 hf3
  have hR0 : Rest1 E d ℓ (s % w) m m3 0 := by
    refine ⟨by rw [hf3 _ (by omega), hf2 _ (by omega), hm1]; rfl,
      by rw [hf3 _ (by omega), hm2]; rfl, fun i hi => by simp at hi, fun i hi => by simp at hi,
      fun i hi => by omega, fun i hi => by omega, fun x x6 x7 x8 _ => ?_⟩
    rw [hf3 _ x6, hf2 _ x8, hf1 _ x7]
  have hs3 : m3 (vbOf E + 3) = s := by rw [hf3 _ (by omega), hf2 _ (by omega), hf1 _ (by omega), hsc]
  have hcs : (Ex.lt (eR 6) eD).size ≤ 20 := by decide
  have hloop := phb_loop (G := G) (progs := progs) (E := E) hG (c := .lt (eR 6) eD) (s := body1)
    (by decide)
    (fun k mm => ∃ j, j + k = d ∧ mm (vbOf E + 6) = j ∧ mm (vbOf E + 3) = s ∧
      Rest1 E d ℓ (s % w) m mm j) 600
    (fun mm => mm (vbOf E + 3) = s ∧ Rest1 E d ℓ (s % w) m mm d) ?_ ?_ d m3 ⟨0, by omega, hm3, hs3, hR0⟩
  · refine wp_mono hloop ?_
    rintro c4 m4 ⟨hc4, hF⟩
    exact ⟨by omega, hF⟩
  · rintro k mm ⟨j, hjk, h6, h3, hR⟩ hc
    have hjd : j < d := by
      rw [phb_ev_lt (by have := C.W8; omega) (C.ev_R' (by omega) h6 (by omega)) C.ev_D] at hc
      by_contra hn; exact hc (if_neg hn)
    refine ⟨by omega, wp_mono (body1_ok hG C hjd h3 h6 hR) ?_⟩
    rintro c1 m1 ⟨hc1, h61, h31, hR1⟩
    exact ⟨by omega, j + 1, by omega, h61, h31, hR1⟩
  · rintro k mm ⟨j, hjk, h6, h3, hR⟩ hc
    have hjd : ¬ j < d := by
      rw [phb_ev_lt (by have := C.W8; omega) (C.ev_R' (by omega) h6 (by omega)) C.ev_D] at hc
      intro hn; rw [if_pos hn] at hc; exact one_ne_zero hc
    have : j = d := by omega
    subst this
    exact ⟨h3, hR⟩
end P1
section Indep
variable {E : RAMEnv} {d ℓ w s : ℕ}
theorem phb_indep (hcfg : cfgOf E = vbOf E + 128) {e : Ex} {m : ℕ → ℕ} (v : ℕ)
    (H : ∀ m' : ℕ → ℕ, (∀ k < 128, m' (vbOf E + k) = m (vbOf E + k)) → e.eval E m' = v) :
    CfgIndep E e m := by
  intro m' h
  rw [H m' (fun k hk => h _ (Or.inl (by omega))), H m (fun _ _ => rfl)]
theorem phb_indep_S (C : Cx E d ℓ w s) (hcfg : cfgOf E = vbOf E + 128) {m : ℕ → ℕ}
    (hsc : m (scal E sCol) = s) : CfgIndep E eS m :=
  phb_indep hcfg s (fun m' h => C.ev_S (by
    rw [show scal E sCol = vbOf E + 3 from rfl, h 3 (by norm_num)]; exact hsc))
theorem phb_indep_R (C : Cx E d ℓ w s) (hcfg : cfgOf E = vbOf E + 128) {m : ℕ → ℕ} {k : ℕ}
    (hk : k < 128) : CfgIndep E (eR k) m :=
  phb_indep hcfg (m (vbOf E + k) % 2 ^ E.W) (fun m' h => by rw [C.ev_R (by omega), h k hk])
theorem phb_indep_Base (C : Cx E d ℓ w s) (hcfg : cfgOf E = vbOf E + 128) {m : ℕ → ℕ} {k : ℕ}
    (hk : k ≤ 7) : CfgIndep E (eBase k) m :=
  phb_indep hcfg _ (fun m' _ => C.ev_Base hk)
end Indep
section Static
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem phb_X_ge (D : M2 F) (E : RAMEnv) :
    D.P.d * D.P.ell + 8 * D.P.d + E.det dRSmax + 200 ≤
      2 ^ 19 * (D.P.d + 2) * (D.P.ell + D.P.B + 2) * (D.P.n + D.P.resid + E.det dRSmax + 2) := by
  have h1 : D.P.d * D.P.ell + 8 * D.P.d + E.det dRSmax + 200 ≤
      200 * ((D.P.d + 2) * (D.P.ell + D.P.B + 2) * (D.P.n + D.P.resid + E.det dRSmax + 2)) := by
    have a1 : D.P.d * D.P.ell + 8 * D.P.d + 200 ≤ 100 * ((D.P.d + 2) * (D.P.ell + D.P.B + 2)) := by
      nlinarith
    have a2 : (D.P.d + 2) * (D.P.ell + D.P.B + 2) * 1 ≤
        (D.P.d + 2) * (D.P.ell + D.P.B + 2) * (D.P.n + D.P.resid + E.det dRSmax + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have a3 : E.det dRSmax + 2 ≤ 4 * (D.P.n + D.P.resid + E.det dRSmax + 2) := by omega
    have a4 : 4 * 1 ≤ (D.P.d + 2) * (D.P.ell + D.P.B + 2) := by nlinarith
    have a5 : 4 * (D.P.n + D.P.resid + E.det dRSmax + 2) ≤
        (D.P.d + 2) * (D.P.ell + D.P.B + 2) * (D.P.n + D.P.resid + E.det dRSmax + 2) := by
      nlinarith
    nlinarith
  have : (200 : ℕ) ≤ 2 ^ 19 := by norm_num
  calc _ ≤ _ := h1
    _ ≤ 2 ^ 19 * ((D.P.d + 2) * (D.P.ell + D.P.B + 2) * (D.P.n + D.P.resid + E.det dRSmax + 2)) :=
        Nat.mul_le_mul_right _ this
    _ = _ := by ring
theorem phb_cap (hR : Room2 E D) :
    E.det dFree + D.P.d * D.P.ell + 8 * D.P.d + 2 < 2 ^ E.W ∧ fpCap E D + rsM E + 64 < 2 ^ E.W := by
  have := phb_X_ge D E
  have hp := hR.pool
  unfold fpCap rsM
  constructor <;> nlinarith
theorem mkCx (hM : M2OK progs E D) (hR : Room2 E D) {s : ℕ} (hs : s < D.P.ell) :
    Cx E D.P.d D.P.ell D.P.w s := by
  have hcap := phb_cap hR
  have hwk := hR.work
  have hvb : vbOf E = E.det dVB := Nat.mod_eq_of_lt (by omega)
  refine ⟨hR.W_ge, hvb, by rw [hvb]; exact hwk, hM.hd, hM.hell, hM.hw, hs, hM.d_pos, ?_, hcap.1⟩
  have h1 : 2 ^ (2 * D.P.w) ≤ 2 ^ E.W := by have := hR.tbl.1; omega
  have h2 : D.P.w < 2 ^ D.P.w := Nat.lt_two_pow_self
  have h3 : 2 ^ D.P.w ≤ 2 ^ (2 * D.P.w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem lay_top_ge (E : RAMEnv) : E.det dFree ≤ (lay E).top := by
  show _ ≤ E.det dFree + E.det dD * E.det dEll + E.det dD + E.det dD + E.det dD + E.det dD +
    E.det dD + E.det dD + E.det dD + E.det dEll + 1 + E.det dD * E.det dB + E.det dT
  omega
theorem mkCtx (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ}
    (h1 : (lay E).top ≤ m (fpCell E)) (h2 : Fresh m (m (fpCell E))) : CallCtx E D.Mtot m := by
  have hcap := phb_cap hR
  have hwk := hR.work
  have ht := lay_top_ge E
  have hvb : vbOf E = E.det dVB := Nat.mod_eq_of_lt (by omega)
  have hW := hR.W_ge
  have hWP : E.W < 2 ^ E.W := Nat.lt_two_pow_self
  refine ⟨hW, ?_, by rw [hvb]; exact hR.payload.1, by rw [hvb]; omega, h2, hR.payload.2,
    by rw [hM.hTW]; exact Nat.mod_eq_of_lt hWP⟩
  unfold cfgOf; rw [hM.hcfg, hvb]; exact Nat.mod_eq_of_lt (by omega)
theorem mkTpl (hM : M2OK progs E D) (hR : Room2 E D) {s : ℕ} (hs : s < D.P.ell) {m : ℕ → ℕ}
    (hroom : m (fpCell E) + (tplAt E.det s).RS + 64 < 2 ^ E.W) :
    TplOK E D.Mtot m (tplAt E.det s) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hM.tplC ⟨s, hs⟩
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := hR.tpl_lt s (by unfold kapCR; omega)
  obtain ⟨w1, w2, w3⟩ := hR.Ws_le ⟨s, hs⟩
  have hb : boOf D.Ms s + D.Ms ⟨s, hs⟩ ≤ D.boCR := boOf_succ_le D ⟨s, hs⟩
  simp only [kapChild] at t1 t2 t3 t4 t5
  refine ⟨by rw [t1]; exact w2, by rw [t1]; exact w1, by rw [t5, t1]; omega, u6, hroom, ⟨u1, u2⟩,
    u3, u4, u5, u7, by rw [t2, t1, t4], ?_⟩
  rw [t3, t4]
  have : D.Mtot = D.boCR + D.R := rfl
  omega
end Static
noncomputable def body2 : St := .seq (togCall eS (.m (eA 6 (eR 9))) kHup) (stInc 9)
noncomputable def ph2 : St := .seq (stZero 9) (.loop (.lt (eR 9) (eR 8)) body2)
theorem phb_tog {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : EmuOK G)
    {κ row : Ex} {k : ℕ} (hκ : κ.depth ≤ 8) (hrow : row.depth ≤ 8)
    {M : ℕ} {m : ℕ → ℕ} (hctx : CallCtx E M m) (y : Fin M → ZMod 2)
    (hy : ∀ a < wordsOf E.W M, m a = packMem E.W y a)
    {κv : ℕ} (hκv : κ.eval E m = κv)
    (htpl : TplOK E M m (tplAt E.det κv))
    (Ec : RAMEnv) (hag : TplAgree E Ec (tplAt E.det κv))
    (hEcW : Ec.W = (tplAt E.det κv).Wc)
    {N Mb : ℕ} (hMb : (tplAt E.det κv).Mb = Mb)
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin Mb → ZMod 2))
    (htog : TogglesWithin (progs.getD k []) Ec H ((tplAt E.det κv).fuelUp : ℝ))
    (j : Fin N) (hj : row.eval E m = j.val) (hjW : j.val ≤ 2 ^ (tplAt E.det κv).Wc)
    (hκI : CfgIndep E κ m) (hsz : κ.size + row.size ≤ 500)
    (hκa : E.det dTpl + 16 * κv + 16 ≤ 2 ^ E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', (∀ a < wordsOf E.W M,
        m' a = packMem E.W (y + embedBlock (tplAt E.det κv).bo (H (Pi.single j 1))) a) →
      m' (fpCell E) = m (fpCell E) + (tplAt E.det κv).RS →
      Fresh m' (m (fpCell E) + (tplAt E.det κv).RS) →
      (∀ x, wordsOf E.W M ≤ x → x < m (fpCell E) → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) →
        x ≠ fpCell E → m' x = m x) →
      c ≤ callK * ((tplAt E.det κv).fuelUp + 1) → Q c m') :
    WP G progs E (togCall κ row k) m Q := by
  subst hκv
  obtain ⟨H', hT, hEm⟩ := togglesWithin_cast hMb.symm H
  refine wp_togCall hG hκ hrow hctx y hy htpl Ec hag hEcW H' (hT _ _ _ htog) j hj hjW hκI hsz hκa ?_
  intro c m' h1 h2 h3 h4 h5
  refine hQ c m' ?_ h2 h3 h4 h5
  intro a ha; rw [h1 a ha, hEm]
section P2
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
noncomputable def togAcc (D : M2 F) (s : ℕ) (hs : s < D.P.ell) (S : Finset ℕ) :
    Fin D.Mtot → ZMod 2 :=
  embedBlock (boOf D.Ms s) (D.Hs ⟨s, hs⟩ (vecOf D.P.d S))
theorem togAcc_insert (D : M2 F) {s : ℕ} (hs : s < D.P.ell) (S : Finset ℕ) (v : Fin D.P.d)
    (hv : v.val ∉ S) :
    togAcc D s hs (insert v.val S) =
      togAcc D s hs S + embedBlock (boOf D.Ms s) (D.Hs ⟨s, hs⟩ (Pi.single v 1)) := by
  unfold togAcc
  rw [vecOf_insert _ _ _ hv, map_add, embedBlock_add]
theorem take_succ_toFinset (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    (L.take (i + 1)).toFinset = insert L[i] (L.take i).toFinset := by
  ext v
  rw [List.mem_toFinset, Finset.mem_insert, List.mem_toFinset, List.take_succ_eq_append_getElem hi,
    List.mem_append, List.mem_singleton, or_comm]
theorem nodup_take_not_mem (L : List ℕ) (h : L.Nodup) (i : ℕ) (hi : i < L.length) :
    L[i] ∉ L.take i := by
  have h2 : (L.take i ++ [L[i]]).Nodup := by
    rw [← List.take_succ_eq_append_getElem hi]; exact h.sublist (List.take_sublist _ _)
  have h3 := List.nodup_append_comm.1 h2
  exact (List.nodup_cons.1 h3).1
def Fr2 (E : RAMEnv) (M fp0 : ℕ) (m mm : ℕ → ℕ) : Prop :=
  ∀ x, wordsOf E.W M ≤ x → x < fp0 → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → x ≠ fpCell E →
    x ≠ vbOf E + 9 → mm x = m x
theorem ph2_ok (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {s : ℕ} (hs : s < D.P.ell)
    {m : ℕ → ℕ} (L : List ℕ) (hL : ∀ v ∈ L, v < D.P.d) (hLn : L.Nodup)
    (h8 : m (vbOf E + 8) = L.length)
    (hPL : ∀ i < L.length, m (adr E D.P.d D.P.ell 6 + i) = L.getD i 0)
    (hsc : m (vbOf E + 3) = s) (y0 : Fin D.Mtot → ZMod 2) (hy : PayOK E D m y0)
    (htop : (lay E).top ≤ m (fpCell E))
    (hroom : m (fpCell E) + L.length * rsM E + rsM E + 64 < 2 ^ E.W)
    (hfr : Fresh m (m (fpCell E))) :
    WP G progs E ph2 m (fun c m2 =>
      c ≤ L.length * (callK * ((tplAt E.det s).fuelUp + 1) + 100) + 100 ∧
      m2 (fpCell E) = m (fpCell E) + L.length * (tplAt E.det s).RS ∧
      Fresh m2 (m2 (fpCell E)) ∧
      PayOK E D m2 (y0 + togAcc D s hs L.toFinset) ∧
      Fr2 E D.Mtot (m (fpCell E)) m m2) := by
  have C := mkCx hM hR hs
  have hL' : LenOK G := hG.1
  have hv := C.vbL; have ha := C.arr; have hP := C.P8
  have ht7 := C.lay_top
  have hctx0 := mkCtx hM hR htop hfr
  have hwo := hctx0.payload
  have hcfg := hctx0.cfg_eq
  have htg := lay_top_ge E
  have hRS : (tplAt E.det s).RS ≤ rsM E := (hR.tpl_lt s (by unfold kapCR; omega)).2.2.2.2.2.2.2
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hM.tplC ⟨s, hs⟩
  simp only [kapChild] at t1 t2 t3 t4 t5 t6
  obtain ⟨w1, w2, w3⟩ := hR.Ws_le ⟨s, hs⟩
  have hfpC : fpCell E = vbOf E + 2 := rfl
  have hLd : L.length ≤ D.P.d := by
    have := List.toFinset_card_of_nodup hLn
    rw [← this]
    calc L.toFinset.card ≤ (Finset.range D.P.d).card :=
          Finset.card_le_card (fun v hv' => by simpa using hL v (List.mem_toFinset.1 hv'))
      _ = D.P.d := Finset.card_range _
  have hcs : (Ex.lt (eR 9) (eR 8)).size ≤ 20 := by decide
  have hloop := phb_loop (G := G) (progs := progs) (E := E) hL' (c := .lt (eR 9) (eR 8)) (s := body2)
    (by decide)
    (fun k mm => ∃ i, i + k = L.length ∧ mm (vbOf E + 9) = i ∧
      mm (fpCell E) = m (fpCell E) + i * (tplAt E.det s).RS ∧ Fresh mm (mm (fpCell E)) ∧
      PayOK E D mm (y0 + togAcc D s hs (L.take i).toFinset) ∧ Fr2 E D.Mtot (m (fpCell E)) m mm)
    (callK * ((tplAt E.det s).fuelUp + 1) + 100)
    (fun mm => mm (fpCell E) = m (fpCell E) + L.length * (tplAt E.det s).RS ∧ Fresh mm (mm (fpCell E)) ∧
      PayOK E D mm (y0 + togAcc D s hs L.toFinset) ∧ Fr2 E D.Mtot (m (fpCell E)) m mm) ?_ ?_
  · refine wp_seq (phb_st 20 (by decide) (by decide) (by decide) (C.ev_scal (k := 9) (by omega))
      (phb_ev_c (by omega)) ?_)
    intro c1 m1 hc1 hm1 hf1
    refine wp_mono (hloop L.length m1 ⟨0, by omega, hm1, by rw [hf1 _ (by omega)]; simp, ?_, ?_, ?_⟩) ?_
    · rw [hf1 _ (by omega)]; intro x hx; rw [hf1 _ (by omega)]; exact hfr x hx
    · simp only [List.take_zero, List.toFinset_nil]
      intro a ha'
      rw [hf1 _ (by omega), hy a ha']
      congr 1
      unfold togAcc
      have : vecOf D.P.d ∅ = 0 := by funext i; simp [vecOf]
      rw [this, map_zero]
      funext p; simp [embedBlock]
    · intro x _ _ _ _ x9; exact hf1 x x9
    · rintro c2 m2 ⟨hc2, hF⟩
      refine ⟨?_, hF⟩
      have : (Ex.lt (eR 9) (eR 8)).size + 1 ≤ 21 := by omega
      nlinarith
  · rintro k mm ⟨i, hik, h9, hfp, hfrs, hpay, hfr2⟩ hc
    have h8' : mm (vbOf E + 8) = L.length :=
      by rw [hfr2 _ (by omega) (by have := lay_top_ge E; omega) (by omega) (by omega)
        (by omega), h8]
    have hi : i < L.length := by
      rw [phb_ev_lt (by have := C.W8; omega) (C.ev_R' (by omega) h9 (by omega))
        (C.ev_R' (by omega) h8' (by omega))] at hc
      by_contra hn; exact hc (if_neg hn)
    refine ⟨by omega, ?_⟩
    have hLi : L[i] < D.P.d := hL _ (List.getElem_mem hi)
    have hsc' : mm (vbOf E + 3) = s := by
      rw [hfr2 _ (by omega) (by have := lay_top_ge E; omega) (by omega) (by omega)
        (by omega), hsc]
    have hPLi : mm (adr E D.P.d D.P.ell 6 + i) = L[i] := by
      rw [hfr2 _ (by unfold adr; omega) (by unfold adr at ht7 ⊢; omega)
        (by unfold adr; omega) (by unfold adr; omega) (by unfold adr; omega), hPL i hi]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hrow : (Ex.m (eA 6 (eR 9))).eval E mm = L[i] := by
      rw [phb_ev_m (C.ev_A (k := 6) (by omega) (C.ev_R' (by omega) h9 (by omega)) (by omega)),
        hPLi, Nat.mod_eq_of_lt (by omega)]
    have hfpi : m (fpCell E) + i * (tplAt E.det s).RS + (tplAt E.det s).RS + 64 < 2 ^ E.W := by
      have : i * (tplAt E.det s).RS ≤ L.length * rsM E := Nat.mul_le_mul (by omega) hRS
      omega
    have hctx := mkCtx hM hR (by rw [hfp]; omega) hfrs
    refine wp_seq (phb_tog hG (by decide) (by decide) hctx _ hpay (C.ev_S hsc')
      (mkTpl hM hR hs (by rw [hfp]; exact hfpi)) (D.Ecs ⟨s, hs⟩) t6 (by rw [t7, t1]) t4
      (D.Hs ⟨s, hs⟩) (hM.togC ⟨s, hs⟩) ⟨L[i], hLi⟩ hrow (by simp only; rw [t1]; omega)
      (phb_indep_S C hctx.cfg_eq hsc') (by decide)
      (by have := hR.tplBase; unfold kapCR at this; omega) ?_)
    intro c1 m1 hp1 hfp1 hfr1 hfrm1 hc1
    have h91 : m1 (vbOf E + 9) = i := by
      rw [hfrm1 _ (by omega) (by rw [hfp]; have := lay_top_ge E; omega) (by omega) (by omega), h9]
    refine phb_st 20 (by decide) (by decide) (by decide) (C.ev_scal (k := 9) (by omega))
      (phb_ev_add (C.ev_R' (by omega) h91 (by omega)) (phb_ev_c (by omega)) (by omega)) ?_
    intro c2 m2 hc2 hm2 hf2
    refine ⟨?_, i + 1, by omega, hm2, ?_, ?_, ?_, ?_⟩
    · have : (Ex.lt (eR 9) (eR 8)).size + 1 ≤ 21 := by omega
      omega
    · rw [hf2 _ (by omega), hfp1, hfp]; ring
    · rw [hf2 _ (by omega), hfp1]
      intro x hx; rw [hf2 _ (by omega)]; exact hfr1 x hx
    · intro a ha'
      rw [hf2 _ (by omega), hp1 a ha', t3, take_succ_toFinset L i hi,
        togAcc_insert D hs _ ⟨L[i], hLi⟩ (by simpa using nodup_take_not_mem L hLn i hi), add_assoc]
    · intro x x1 x2 x3 x4 x9
      rw [hf2 _ x9, hfrm1 _ x1 (by rw [hfp]; omega) x3 x4]
      exact hfr2 x x1 x2 x3 x4 x9
  · rintro k mm ⟨i, hik, h9, hfp, hfrs, hpay, hfr2⟩ hc
    have h8' : mm (vbOf E + 8) = L.length :=
      by rw [hfr2 _ (by omega) (by have := lay_top_ge E; omega) (by omega) (by omega)
        (by omega), h8]
    have hi : ¬ i < L.length := by
      rw [phb_ev_lt (by have := C.W8; omega) (C.ev_R' (by omega) h9 (by omega))
        (C.ev_R' (by omega) h8' (by omega))] at hc
      intro hn; rw [if_pos hn] at hc; exact one_ne_zero hc
    have : i = L.length := by omega
    subst this
    rw [List.take_length] at hpay
    exact ⟨hfp, hfrs, hpay, hfr2⟩
end P2
end LinearSetReconciliation327.Main.Z
end


