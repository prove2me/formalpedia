-- Prove2me | Definitions.hex_89.hex_56.Def_LinearSetReconciliation327_Main_ZR_PhA1
-- name    : LinearSetReconciliation327_Main_ZR_PhA1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:10.379867+00:00
-- url     : https://prove2.me/theorems/89567f00-764a-51c0-be6d-26511224d483
-- title:
--   Theorem 6.5 library chunk PhA1
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_97.hex_e8.Def_LinearSetReconciliation327_Main_ZR_D2Base

set_option maxHeartbeats 4000000

section

namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
def paD (k : ℕ) : Ex := .det (.c k)
def paC (k : ℕ) : Ex := scalE k
def paR (k : ℕ) : Ex := .m (scalE k)
def paPR : Ex := paD dFree
def paCW : Ex := .add paPR (.mul (paD dD) (paD dEll))
def paCF : Ex := .add paCW (paD dD)
def paMM : Ex := .add paCF (paD dD)
def paSYN : Ex := .add paPR (.add (.mul (paD dD) (paD dEll)) (.mul (.c 7) (paD dD)))
def paXL : Ex := .add paSYN (.add (paD dEll) (.c 1))
def paClrBody : St :=
  .seq (.store (.add paSYN (paR 10)) (.c 0)) (.store (paC 10) (.add (paR 10) (.c 1)))
def paClr : St := .seq (.store (paC 10) (.c 0)) (.loop (.lt (paR 10) (paR 9)) paClrBody)
def paPRaddr : Ex :=
  .add paPR (.add (.add (.mul (paR 6) (paD dEll)) (.mul (paR 11) (paD dW))) (paR 12))
def paUBody : St :=
  .seq (.store (paC 13) (.add (paR 13) (.shl (.band (.m paPRaddr) (.c 1)) (paR 12))))
    (.store (paC 12) (.add (paR 12) (.c 1)))
def paCoefE : Ex := .add (.coeff (.c 0) (.add (.mul (paR 6) (paD dB)) (paR 11))) (.c 1)
def paDsEx : Ex :=
  .det (.add (.add (paD dMul) (.shl (.det (.add (paD dInv) paCoefE)) (paD dW))) (paR 13))
def paPos : Ex := .add (.mul (paR 11) (paD dW)) (paR 12)
def paSynAddr : Ex := .add paSYN (.div (paR 18) (paR 8))
def paBitVal : Ex :=
  .add (.m paSynAddr) (.shl (.band (.shr (paR 14) (paR 12)) (.c 1)) (.mod (paR 18) (paR 8)))
def paBitBody : St :=
  .seq (.store (paC 18) paPos) (.seq (.store paSynAddr paBitVal)
    (.store (paC 12) (.add (paR 12) (.c 1))))
def paULoop : St := .loop (.lt (paR 12) (paD dW)) paUBody
def paBLoop : St := .loop (.lt (paR 12) (paD dW)) paBitBody
def paWordBody : St :=
  .seq (.store (paC 13) (.c 0)) (.seq (.store (paC 12) (.c 0)) (.seq paULoop
  (.seq (.store (paC 14) paDsEx) (.seq (.store (paC 12) (.c 0)) (.seq paBLoop
  (.store (paC 11) (.add (paR 11) (.c 1))))))))
def paSyn : St := .seq (.store (paC 11) (.c 0)) (.loop (.lt (paR 11) (paR 7)) paWordBody)
def paKap : Ex := .add (paD dEll) (paR 7)
def paCall : St := decCall paKap kPdec paSYN (paR 9) (paR 9) (.c 0)
def paOk0 : St :=
  .store (paC 15) (.mul (.lt (.c 0) (paR 146)) (.lt (paR 145) (.add (paR 7) (.c 1))))
def paRowLen : Ex := .div (.sub (.sub (.add (paD dN) (paD dD)) (.c 1)) (paR 6)) (paD dD)
def paEAddr : Ex := .add (paR 144) (paR 10)
def paRead : St := .ite (.lt paEAddr (paR 139)) (vreadSt (paC 17) paEAddr) (.store (paC 17) (.c 0))
def paOkUpd : St := .store (paC 15) (.mul (paR 15) (.lt (paR 17) paRowLen))
def paAccUpd : St :=
  .store (paC 16) (.bxor (paR 16) (.det (.add (.add (paD dPow) (.mul (paR 17) (paD dB))) (paR 7))))
def paXLUpd : St :=
  .store (.add paXL (.add (paR 4) (paR 10))) (.pinv (.c 0) (.add (.mul (paR 17) (paD dD)) (paR 6)))
def paEntBody : St :=
  .seq paRead (.seq paOkUpd (.seq paAccUpd (.seq paXLUpd (.store (paC 10) (.add (paR 10) (.c 1))))))
def paEntLoop : St := .loop (.lt (paR 10) (paR 145)) paEntBody
def paEnt : St :=
  .seq (.store (paC 16) (.c 0)) (.ite (paR 15) (.seq (.store (paC 10) (.c 0)) paEntLoop) .skip)
def paCore : St := .seq paClr (.seq paSyn (.seq paCall (.seq paOk0 paEnt)))
def paCWEx : Ex :=
  .det (.add (.add (paD dMul) (.shl (.add (.coeff (.c 0) (.add (.mul (paR 6) (paD dB)) (paR 7)))
    (.c 1)) (paD dW))) (paR 16))
def paTailW : St :=
  .seq (.store (.add paCW (paR 6)) paCWEx) (.seq (.store (.add paCF (paR 6)) (paR 15))
    (.seq (.store (.add paMM (paR 6)) (.c 0)) (.store (paC 6) (.add (paR 6) (.c 1)))))
def paRowW : St := .seq (.store (paC 4) (.c 0)) (.seq paCore paTailW)
def paTailF : St :=
  .seq (.store (paC 4) (.add (paR 4) (.mul (paR 15) (paR 145)))) (.store (paC 6) (.add (paR 6) (.c 1)))
def paRowF : St := .seq paCore paTailF
def paPre : St :=
  .seq (.store (paC 8) (.det (.add (paD dTpl) (.mul (.c 16) paKap))))
  (.seq (.store (paC 9) (.div (.sub (.add (.mul (paR 7) (paD dW)) (paR 8)) (.c 1)) (paR 8)))
   (.store (paC 6) (.c 0)))
def paRowCond : Ex := .lt (paR 6) (paD dD)
def phInitImpl : St :=
  .seq (.store (paC 2) (.add paXL (.add (.mul (paD dD) (paD dB)) (paD dT)))) (.store (paC 3) (.c 0))
def phWordImpl : St :=
  .seq (.store (paC 7) (.div (paR 3) (paD dW))) (.seq paPre (.loop paRowCond paRowW))
def phFinalImpl : St :=
  .seq (.store (paC 4) (.c 0)) (.seq (.store (paC 7) (paD dB)) (.seq paPre (.loop paRowCond paRowF)))
open LinearSetReconciliation327.Main Finset
section Ev
variable {E : RAMEnv} {m : ℕ → ℕ}
theorem pe_c {v : ℕ} (h : v < 2 ^ E.W) : (Ex.c v).eval E m = v := Nat.mod_eq_of_lt h
theorem pe_add {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x + y < 2 ^ E.W) : (Ex.add a b).eval E m = x + y := by
  show (a.eval E m + b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt h]
theorem pe_sub {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : y ≤ x) (hx : x < 2 ^ E.W) : (Ex.sub a b).eval E m = x - y := by
  show (a.eval E m + 2 ^ E.W - b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, show x + 2 ^ E.W - y = (x - y) + 2 ^ E.W by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
theorem pe_mul {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x * y < 2 ^ E.W) : (Ex.mul a b).eval E m = x * y := by
  show (a.eval E m * b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt h]
theorem pe_div {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x < 2 ^ E.W) : (Ex.div a b).eval E m = x / y := by
  show (a.eval E m / b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) h)]
theorem pe_mod {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x < 2 ^ E.W) : (Ex.mod a b).eval E m = x % y := by
  show (a.eval E m % b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) h)]
theorem pe_band1 {a b : Ex} {x : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = 1)
    (hW : 1 ≤ E.W) : (Ex.band a b).eval E m = x % 2 := by
  show (a.eval E m &&& b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.and_one_is_mod]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
    (by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hW))
theorem pe_shr {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x < 2 ^ E.W) : (Ex.shr a b).eval E m = x / 2 ^ y := by
  show (a.eval E m / 2 ^ b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) h)]
theorem pe_shl {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x * 2 ^ y < 2 ^ E.W) : (Ex.shl a b).eval E m = x * 2 ^ y := by
  show (a.eval E m * 2 ^ b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt h]
theorem pe_lt {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (hW : 1 ≤ E.W) : (Ex.lt a b).eval E m = if x < y then 1 else 0 := by
  show (if a.eval E m < b.eval E m then 1 else 0) % 2 ^ E.W = _
  have : 1 < 2 ^ E.W := Nat.one_lt_two_pow (by omega)
  rw [ha, hb]; split_ifs
  · exact Nat.mod_eq_of_lt this
  · exact Nat.zero_mod _
theorem pe_bxor {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (hx : x < 2 ^ E.W) (hy : y < 2 ^ E.W) : (Ex.bxor a b).eval E m = x ^^^ y := by
  show (a.eval E m ^^^ b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy)]
theorem pe_det {a : Ex} {x : ℕ} (ha : a.eval E m = x) (h : E.det x < 2 ^ E.W) :
    (Ex.det a).eval E m = E.det x := by
  show E.det (a.eval E m) % 2 ^ E.W = _
  rw [ha, Nat.mod_eq_of_lt h]
theorem pe_m {a : Ex} {x : ℕ} (ha : a.eval E m = x) (h : m x < 2 ^ E.W) :
    (Ex.m a).eval E m = m x := by
  show m (a.eval E m) % 2 ^ E.W = _
  rw [ha, Nat.mod_eq_of_lt h]
theorem pe_m' {a : Ex} {x : ℕ} (ha : a.eval E m = x) :
    (Ex.m a).eval E m = m x % 2 ^ E.W := by
  show m (a.eval E m) % 2 ^ E.W = _
  rw [ha]
theorem pe_coeff {k a : Ex} {x y : ℕ} (hk : k.eval E m = x) (ha : a.eval E m = y)
    (h : E.coeff x y < 2 ^ E.W) : (Ex.coeff k a).eval E m = E.coeff x y := by
  show E.coeff (k.eval E m) (a.eval E m) % 2 ^ E.W = _
  rw [hk, ha, Nat.mod_eq_of_lt h]
theorem pe_pinv {k a : Ex} {x y : ℕ} (hk : k.eval E m = x) (ha : a.eval E m = y)
    (h : E.permInv x y < 2 ^ E.W) : (Ex.pinv k a).eval E m = E.permInv x y := by
  show E.permInv (k.eval E m) (a.eval E m) % 2 ^ E.W = _
  rw [hk, ha, Nat.mod_eq_of_lt h]
end Ev
section Facts
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
def InvRoom (E : RAMEnv) (D : M2 F) : Prop := E.det dInv + 2 ^ D.P.w ≤ 2 ^ E.W
noncomputable def paArr (D : M2 F) : ℕ :=
  D.P.d * D.P.ell + 7 * D.P.d + D.P.ell + 1 + D.P.d * D.P.B + D.P.resid
structure PaF (E : RAMEnv) (D : M2 F) : Prop where
  W8 : 8 ≤ E.W
  vb : vbOf E = E.det dVB
  cfg : cfgOf E = vbOf E + 128
  pay : wordsOf E.W D.Mtot + 2 ≤ vbOf E
  work : vbOf E + 4096 ≤ E.det dFree
  arr : E.det dFree + paArr D ≤ fpCap E D
  cap : fpCap E D + E.det dRSmax + 64 < 2 ^ E.W
  big : D.P.n + D.P.N + D.P.d * D.P.B + D.P.d * D.P.ell + D.P.ell + D.P.B + D.P.d + D.P.w
    + D.P.resid ≤ fpCap E D
  mulB : E.det dMul + 2 ^ D.P.w * 2 ^ D.P.w ≤ 2 ^ E.W
  powB : E.det dPow + D.P.N * D.P.B ≤ 2 ^ E.W
  tplB : E.det dTpl + 16 * (D.P.ell + D.P.B + 2) < 2 ^ E.W
  wW : D.P.w + 2 ≤ E.W
  Wp : ∀ a ≤ D.P.B, D.Wp a + 2 ≤ E.W ∧ 1 ≤ D.Wp a ∧ wordsOf (D.Wp a) (a * D.P.w) ≤ 2 ^ D.Wp a
  hTW : E.det dTW % 2 ^ E.W = E.W
  Mtot : D.Mtot + E.W ≤ 2 ^ E.W
  d_pos : 1 ≤ D.P.d
  w_pos : 1 ≤ D.P.w
  B_pos : 1 ≤ D.P.B
  ell : D.P.ell = D.P.B * D.P.w
  N_le : D.P.N ≤ D.P.n
  vbW : E.det dVB < 2 ^ E.W
theorem pa_pool (F0 d e B n t R W : ℕ)
    (h : F0 + 2 ^ 20 * (d + 2) * (e + B + 2) * (n + t + R + 2) < W) :
    F0 + 2 ^ 19 * (d + 2) * (e + B + 2) * (n + t + R + 2) + R + 64 < W ∧
    d * e + 7 * d + e + 1 + d * B + t ≤ 2 ^ 19 * (d + 2) * (e + B + 2) * (n + t + R + 2) ∧
    n + n + d * B + d * e + e + e + B + d + t ≤ 2 ^ 19 * (d + 2) * (e + B + 2) * (n + t + R + 2) := by
  obtain ⟨X, hX⟩ : ∃ X, X = (d + 2) * (e + B + 2) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X * (n + t + R + 2) := ⟨_, rfl⟩
  have e1 : 2 ^ 20 * (d + 2) * (e + B + 2) * (n + t + R + 2) = 2 ^ 20 * Z := by
    rw [hZ, hX]; ring
  have e2 : 2 ^ 19 * (d + 2) * (e + B + 2) * (n + t + R + 2) = 2 ^ 19 * Z := by
    rw [hZ, hX]; ring
  rw [e1] at h
  rw [e2]
  have hX1 : d * e + d * B + 2 * d + 2 * e + 2 * B + 4 ≤ X := by rw [hX]; ring_nf; omega
  have hZ1 : X * (n + t + R + 2) = X * n + X * t + X * R + 2 * X := by ring
  have hXn : n ≤ X * n := Nat.le_mul_of_pos_left _ (by omega)
  have hXt : t ≤ X * t := Nat.le_mul_of_pos_left _ (by omega)
  have hXR : R ≤ X * R := Nat.le_mul_of_pos_left _ (by omega)
  have hZ2 : X * n + X * t + X * R + 2 * X ≤ Z := by rw [hZ, hZ1]
  refine ⟨by omega, by omega, by omega⟩
theorem pa_wordsOf_le (W M : ℕ) (hW : 1 ≤ W) : wordsOf W M ≤ M := by
  unfold wordsOf
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h; rw [Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    have : W * M = W + W * (M - 1) := by
      rw [show W + W * (M - 1) = W * (1 + (M - 1)) by ring, show 1 + (M - 1) = M by omega]
    have : M - 1 ≤ W * (M - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
theorem pa_N_le (P : TopParams) (hd : 1 ≤ P.d) : P.N ≤ P.n := by
  unfold TopParams.N
  rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hd)]
  have : (P.n : ℝ) * 1 ≤ P.n * P.d := by
    apply mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
  linarith
theorem paF_of {progs : List Program} {E : RAMEnv} {D : M2 F} (hM : M2OK progs E D)
    (hR : Room2 E D) : PaF E D := by
  obtain ⟨p1, p2, p3⟩ := pa_pool _ _ _ _ _ _ _ _ hR.pool
  have hwk := hR.work
  have hpay := hR.payload
  have hW8 := hR.W_ge
  have h256 : 256 ≤ 2 ^ E.W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW8)
  have hvbW : E.det dVB < 2 ^ E.W := by omega
  have hvb : vbOf E = E.det dVB := Nat.mod_eq_of_lt hvbW
  obtain ⟨t1, t2⟩ := hR.tbl
  have hww : 2 ^ D.P.w * 2 ^ D.P.w = 2 ^ (2 * D.P.w) := by rw [← pow_add]; ring_nf
  have hwW : D.P.w + 2 ≤ E.W := by
    have hw1 := hM.w_pos
    have h2 : 2 ^ (2 * D.P.w) ≤ 2 ^ E.W := le_trans (Nat.le_add_left _ _) t1
    have h3 : 2 * D.P.w ≤ E.W := (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
    omega
  have hNn := pa_N_le D.P hM.d_pos
  refine ⟨hW8, hvb, ?_, by omega, by omega, ?_, ?_, ?_, by rw [hww]; exact t1, t2, ?_, hwW,
    fun a ha => ⟨(hR.Wp_le a ha).1, (hR.Wp_le a ha).2, hR.pwP_le a ha⟩, ?_, hpay.2, hM.d_pos,
    hM.w_pos, hM.B_pos, rfl, hNn, hvbW⟩
  · unfold cfgOf; rw [hM.hcfg, hvb, Nat.mod_eq_of_lt (by omega)]
  · unfold paArr fpCap; omega
  · unfold fpCap; exact p1
  · have : D.P.w ≤ D.P.ell := by
      rw [show D.P.ell = D.P.B * D.P.w from rfl]; exact Nat.le_mul_of_pos_left _ hM.B_pos
    unfold fpCap; omega
  · have := hR.tplBase; unfold kapCR at this; omega
  · rw [hM.hTW]; exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
end Facts
open LinearSetReconciliation327.Main Finset
section Init
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
structure PaE (E : RAMEnv) (D : M2 F) : Prop where
  eD : ∀ m, (paD dD).eval E m = D.P.d
  eEll : ∀ m, (paD dEll).eval E m = D.P.ell
  eB : ∀ m, (paD dB).eval E m = D.P.B
  eW : ∀ m, (paD dW).eval E m = D.P.w
  eN : ∀ m, (paD dN).eval E m = D.P.n
  eT : ∀ m, (paD dT).eval E m = D.P.resid
  eFree : ∀ m, (paD dFree).eval E m = E.det dFree
  eMul : ∀ m, (paD dMul).eval E m = E.det dMul
  eInv : ∀ m, (paD dInv).eval E m = E.det dInv
  ePow : ∀ m, (paD dPow).eval E m = E.det dPow
  eTpl : ∀ m, (paD dTpl).eval E m = E.det dTpl
  lPR : (lay E).PR = E.det dFree
  lCW : (lay E).CW = E.det dFree + D.P.d * D.P.ell
  lCF : (lay E).CF = E.det dFree + D.P.d * D.P.ell + D.P.d
  lMM : (lay E).MM = E.det dFree + D.P.d * D.P.ell + D.P.d + D.P.d
  lSYN : (lay E).SYN = E.det dFree + (D.P.d * D.P.ell + 7 * D.P.d)
  lXL : (lay E).XL = E.det dFree + (D.P.d * D.P.ell + 7 * D.P.d) + (D.P.ell + 1)
  lEL : (lay E).EL = (lay E).XL + D.P.d * D.P.B
  lTop : (lay E).top = (lay E).XL + D.P.d * D.P.B + D.P.resid
theorem pa_detc {E : RAMEnv} {m : ℕ → ℕ} {k v : ℕ} (hW : 8 ≤ E.W) (hk : k < 256)
    (hv : E.det k = v) (hl : v < 2 ^ E.W) : (paD k).eval E m = v := by
  have h256 : 256 ≤ 2 ^ E.W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  show E.det (k % 2 ^ E.W) % 2 ^ E.W = v
  rw [Nat.mod_eq_of_lt (show k < 2 ^ E.W by omega), hv, Nat.mod_eq_of_lt hl]
theorem paE_of {progs : List Program} {E : RAMEnv} {D : M2 F} (hM : M2OK progs E D)
    (hF : PaF E D) (hinv : InvRoom E D) : PaE E D := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have harr := hF.arr
  have hwk := hF.work
  have hmul := hF.mulB
  have hpow := hF.powB
  have htpl := hF.tplB
  have h2w : 1 ≤ 2 ^ D.P.w * 2 ^ D.P.w := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hNB : 1 ≤ D.P.N * D.P.B := by
    have hN : 1 ≤ D.P.N := by
      unfold TopParams.N
      rw [Nat.one_le_ceil_iff]
      have := hM.d_lt; have := hM.d_pos
      exact div_pos (by exact_mod_cast (show 0 < D.P.n by omega)) (by exact_mod_cast hM.d_pos)
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := hM.B_pos; omega))
  have hinv' : E.det dInv < 2 ^ E.W := by
    unfold InvRoom at hinv; have := Nat.two_pow_pos D.P.w; omega
  unfold paArr at harr
  refine ⟨fun m => pa_detc hW (by decide) hM.hd (by omega),
    fun m => pa_detc hW (by decide) hM.hell (by omega),
    fun m => pa_detc hW (by decide) hM.hB (by omega),
    fun m => pa_detc hW (by decide) hM.hw (by omega),
    fun m => pa_detc hW (by decide) hM.hn (by omega),
    fun m => pa_detc hW (by decide) hM.ht (by omega),
    fun m => pa_detc hW (by decide) rfl (by omega),
    fun m => pa_detc hW (by decide) rfl (by omega),
    fun m => pa_detc hW (by decide) rfl hinv',
    fun m => pa_detc hW (by decide) rfl (by omega),
    fun m => pa_detc hW (by decide) rfl (by omega),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [lay, hM.hd, hM.hell, hM.hB, hM.ht] <;> ring
theorem pa_C {E : RAMEnv} {D : M2 F} (hF : PaF E D) {m : ℕ → ℕ} {k : ℕ} (hk : k < 4096) :
    (paC k).eval E m = vbOf E + k := by
  have hW := hF.W8
  have h256 : 256 ≤ 2 ^ E.W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  have := hF.cap; have := hF.work; have := hF.arr; have := hF.vb
  have h4096 : 4096 < 2 ^ E.W := by unfold fpCap at *; omega
  show (E.det (dVB % 2 ^ E.W) % 2 ^ E.W + k % 2 ^ E.W) % 2 ^ E.W = _
  rw [Nat.mod_eq_of_lt (show dVB < 2 ^ E.W by simp only [dVB]; omega),
    Nat.mod_eq_of_lt hF.vbW, Nat.mod_eq_of_lt (show k < 2 ^ E.W by omega), ← hF.vb]
  exact Nat.mod_eq_of_lt (by unfold fpCap at *; omega)
theorem pa_R {E : RAMEnv} {D : M2 F} (hF : PaF E D) {m : ℕ → ℕ} {k v : ℕ} (hk : k < 4096)
    (hm : m (vbOf E + k) = v) (hv : v < 2 ^ E.W) : (paR k).eval E m = v :=
  pe_m (pa_C hF hk) (by rw [hm]; exact hv) |>.trans hm
theorem pa_R' {E : RAMEnv} {D : M2 F} (hF : PaF E D) {m : ℕ → ℕ} {k : ℕ} (hk : k < 4096) :
    (paR k).eval E m = m (vbOf E + k) % 2 ^ E.W :=
  pe_m' (pa_C hF hk)
theorem pa_fpCap_lt {E : RAMEnv} {D : M2 F} (hF : PaF E D) : fpCap E D < 2 ^ E.W := by
  have := hF.cap; omega
theorem pa_top {E : RAMEnv} {D : M2 F} (hF : PaF E D) (hE : PaE E D) :
    (lay E).top ≤ fpCap E D := by
  have := hF.arr; unfold paArr at this; rw [hE.lTop, hE.lXL]; omega
theorem pa_eSYN {E : RAMEnv} {D : M2 F} (hF : PaF E D) (hE : PaE E D) {m : ℕ → ℕ} :
    paSYN.eval E m = (lay E).SYN := by
  have := hF.arr; have := hF.cap; unfold paArr at *
  have h1 : D.P.d * D.P.ell + 7 * D.P.d < 2 ^ E.W := by omega
  rw [hE.lSYN]
  exact pe_add (hE.eFree m) (pe_add (pe_mul (hE.eD m) (hE.eEll m) (by omega))
    (pe_mul (pe_c (by omega)) (hE.eD m) (by omega)) h1) (by omega)
theorem pa_eXL {E : RAMEnv} {D : M2 F} (hF : PaF E D) (hE : PaE E D) {m : ℕ → ℕ} :
    paXL.eval E m = (lay E).XL := by
  have := hF.arr; have := hF.cap; unfold paArr at *
  rw [hE.lXL]
  exact pe_add (by rw [pa_eSYN hF hE, hE.lSYN]) (pe_add (hE.eEll m) (pe_c (by omega)) (by omega))
    (by omega)
theorem pa_eCW {E : RAMEnv} {D : M2 F} (hF : PaF E D) (hE : PaE E D) {m : ℕ → ℕ} :
    paCW.eval E m = (lay E).CW := by
  have := hF.arr; have := hF.cap; unfold paArr at *
  rw [hE.lCW]
  exact pe_add (hE.eFree m) (pe_mul (hE.eD m) (hE.eEll m) (by omega)) (by omega)
theorem pa_eCF {E : RAMEnv} {D : M2 F} (hF : PaF E D) (hE : PaE E D) {m : ℕ → ℕ} :
    paCF.eval E m = (lay E).CF := by
  have := hF.arr; have := hF.cap; unfold paArr at *
  rw [hE.lCF]
  exact pe_add (by rw [pa_eCW hF hE, hE.lCW]) (hE.eD m) (by omega)
theorem pa_eMM {E : RAMEnv} {D : M2 F} (hF : PaF E D) (hE : PaE E D) {m : ℕ → ℕ} :
    paMM.eval E m = (lay E).MM := by
  have := hF.arr; have := hF.cap; unfold paArr at *
  rw [hE.lMM]
  exact pe_add (by rw [pa_eCF hF hE, hE.lCF]) (hE.eD m) (by omega)
theorem pa_decStart_ge (E : RAMEnv) {M : ℕ} (y : Fin M → ZMod 2) (x : ℕ)
    (hx : wordsOf E.W M ≤ x) : decStart E y x = 0 := by
  simp [decStart, hintMem, Nat.not_lt.2 hx]
theorem pa_decStart_lt (E : RAMEnv) {M : ℕ} (y : Fin M → ZMod 2) (x : ℕ)
    (hx : x < wordsOf E.W M) : decStart E y x = packMem E.W y x := by
  simp [decStart, hintMem, hx]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem wp_phInit_impl (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D)
    (y : Fin D.Mtot → ZMod 2)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (lay E).top → PayOK E D m' y → m' (scal E sCol) = 0 → c ≤ cK →
      Q c m') :
    WP G progs E phInitImpl (decStart E y) Q := by
  have hLen : LenOK G := hG.1
  have hF := paF_of hM hR
  have hW := hF.W8
  have h256 : 256 ≤ 2 ^ E.W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  have hcap := hF.cap
  have harr := hF.arr
  have hwk := hF.work
  have hpay := hF.pay
  have htop : (lay E).top = E.det dFree + paArr D := by
    simp only [lay, paArr, hM.hd, hM.hell, hM.hB, hM.ht]; ring
  have eD : ∀ m, (paD dD).eval E m = D.P.d := fun m => pa_detc hW (by decide) hM.hd (by
    unfold paArr at harr; have := hF.big; omega)
  have eB : ∀ m, (paD dB).eval E m = D.P.B := fun m => pa_detc hW (by decide) hM.hB (by
    have := hF.big; omega)
  have eT : ∀ m, (paD dT).eval E m = D.P.resid := fun m => pa_detc hW (by decide) hM.ht (by
    have := hF.big; omega)
  have eEll : ∀ m, (paD dEll).eval E m = D.P.ell := fun m => pa_detc hW (by decide) hM.hell (by
    have := hF.big; omega)
  have eFr : ∀ m, (paD dFree).eval E m = E.det dFree := fun m => pa_detc hW (by decide) rfl (by
    omega)
  unfold paArr at harr htop
  have eXL : ∀ m, paXL.eval E m = E.det dFree + (D.P.d * D.P.ell + 7 * D.P.d) + (D.P.ell + 1) :=
    fun m => pe_add (pe_add (eFr m) (pe_add (pe_mul (eD m) (eEll m) (by omega))
      (pe_mul (pe_c (by omega)) (eD m) (by omega)) (by omega)) (by omega))
      (pe_add (eEll m) (pe_c (by omega)) (by omega)) (by omega)
  have eTop : ∀ m, (Ex.add paXL (.add (.mul (paD dD) (paD dB)) (paD dT))).eval E m =
      (lay E).top := fun m => by
    rw [pe_add (eXL m) (pe_add (pe_mul (eD m) (eB m) (by omega)) (eT m) (by omega))
      (by omega), htop]; ring
  have hfp : fpCell E = vbOf E + 2 := rfl
  have hsc : scal E sCol = vbOf E + 3 := rfl
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), eTop]
  refine wp_store (by decide) (by decide) ?_
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  refine hQ _ _ ⟨⟨y, ?_⟩, ?_, ?_, ?_⟩ ?_ ?_ ?_
  · intro a ha
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      pa_decStart_lt E y a ha]
  · rw [hfp, Function.update_of_ne (by omega), Function.update_self]
  · rw [hfp, Function.update_of_ne (by omega), Function.update_self]
  · rw [hfp, Function.update_of_ne (by omega), Function.update_self]
    intro x hx
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      pa_decStart_ge E y x (by omega)]
  · intro a ha
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      pa_decStart_lt E y a ha]
  · rw [hsc, Function.update_self]
  · simp only [Ex.size, paC, paXL, paSYN, paPR, paD, scalE, cK]; omega
end Init
open LinearSetReconciliation327.Main Finset
def paTr {M : ℕ} (v : Fin M → ZMod 2) (P : ℕ) : Fin M → ZMod 2 :=
  fun p => if p.val < P then v p else 0
theorem pa_zmod2 (u : ZMod 2) : u = 0 ∨ u = 1 := by
  have key : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  exact key u
theorem pa_zmod2_val_le (u : ZMod 2) : u.val ≤ 1 := by
  rcases pa_zmod2 u with h | h <;> subst h <;> decide
theorem pa_packMem_tr_zero (W : ℕ) {M : ℕ} (v : Fin M → ZMod 2) (q : ℕ) :
    packMem W (paTr v 0) q = 0 := by
  unfold packMem paTr
  apply Finset.sum_eq_zero
  intro p _
  simp
theorem pa_tr_full {M : ℕ} (v : Fin M → ZMod 2) {P : ℕ} (h : M ≤ P) : paTr v P = v := by
  funext p; simp [paTr, show p.val < P by omega]
theorem pa_packMem_tr_succ (W : ℕ) {M : ℕ} (v : Fin M → ZMod 2) (P : ℕ) (hP : P < M) (q : ℕ) :
    packMem W (paTr v (P + 1)) q = packMem W (paTr v P) q +
      (if P / W = q then (v ⟨P, hP⟩).val * 2 ^ (P % W) else 0) := by
  unfold packMem
  have hx : (if P / W = q then (v ⟨P, hP⟩).val * 2 ^ (P % W) else 0) =
      ∑ p : Fin M, if p = ⟨P, hP⟩ then
        (if P / W = q then (v ⟨P, hP⟩).val * 2 ^ (P % W) else 0) else 0 := by
    rw [Finset.sum_ite_eq']; simp
  rw [hx, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p = ⟨P, hP⟩
  · subst hp
    have h1 : paTr v (P + 1) ⟨P, hP⟩ = v ⟨P, hP⟩ := by simp [paTr]
    have h2 : paTr v P ⟨P, hP⟩ = 0 := by simp [paTr]
    rw [h1, h2, if_pos rfl]
    rcases pa_zmod2 (v ⟨P, hP⟩) with h | h <;> rw [h] <;> by_cases hq : P / W = q <;>
      simp [hq] <;> decide
  · have hne : p.val ≠ P := fun h => hp (Fin.ext h)
    have h1 : paTr v (P + 1) p = paTr v P p := by
      unfold paTr
      by_cases hl : p.val < P
      · rw [if_pos hl, if_pos (by omega)]
      · rw [if_neg hl, if_neg (by omega)]
    rw [h1, if_neg hp, Nat.add_zero]
theorem pa_geom (W : ℕ) : ∑ i ∈ range W, 2 ^ i + 1 = 2 ^ W := by
  induction W with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
theorem pa_packMem_lt (W : ℕ) (hW : 0 < W) {M : ℕ} (v : Fin M → ZMod 2) (q : ℕ) :
    packMem W v q < 2 ^ W := by
  classical
  unfold packMem
  have hR : (∑ p : Fin M, if p.val / W = q ∧ v p = 1 then 2 ^ (p.val % W) else 0)
      = ∑ b ∈ (Finset.univ.filter (fun p : Fin M => p.val / W = q ∧ v p = 1)).image
          (fun p => p.val % W), 2 ^ b := by
    rw [Finset.sum_image]
    · rw [Finset.sum_filter]
    · intro p hp p' hp' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hp'
      have heq' : p.val % W = p'.val % W := heq
      refine Fin.ext ?_
      rw [← Nat.div_add_mod p.val W, hp.1, ← Nat.div_add_mod p'.val W, hp'.1, heq']
  rw [hR]
  have hsub : (Finset.univ.filter (fun p : Fin M => p.val / W = q ∧ v p = 1)).image
      (fun p => p.val % W) ⊆ range W := by
    intro b hb
    simp only [Finset.mem_image] at hb
    obtain ⟨p, -, rfl⟩ := hb
    exact Finset.mem_range.2 (Nat.mod_lt _ hW)
  calc _ ≤ ∑ b ∈ range W, 2 ^ b := Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ W := by
      have := pa_geom W; omega
theorem pa_packMem_ge (W : ℕ) (hW : 0 < W) {M : ℕ} (v : Fin M → ZMod 2) (q : ℕ)
    (hq : wordsOf W M ≤ q) : packMem W v q = 0 := by
  unfold packMem
  apply Finset.sum_eq_zero
  intro p _
  have : p.val / W < wordsOf W M := by
    unfold wordsOf
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW, Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self p.val W
    have := p.isLt
    omega
  rw [if_neg (by omega)]
theorem pa_div_lt_wordsOf {W n p : ℕ} (hW : 0 < W) (hp : p < n) : p / W < wordsOf W n := by
  unfold wordsOf
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW, Nat.add_mul, one_mul]
  have := Nat.div_mul_le_self p W
  omega
theorem pa_step_regs_le {P : Program} {Ec : RAMEnv} {s : RAMState} {B : ℕ} (hB : 2 ^ Ec.W ≤ B)
    (h : ∀ i, s.regs i ≤ B) : ∀ i, (step P Ec s).regs i ≤ B := by
  intro i
  have hw : ∀ (d : Fin 16) (v : ℕ), Function.update s.regs d (v % 2 ^ Ec.W) i ≤ B := by
    intro d v; rw [Function.update_apply]; split_ifs
    · exact le_trans (Nat.mod_lt _ (by positivity)).le hB
    · exact h i
  unfold step
  split <;> first | exact h i | exact hw _ _
theorem pa_iter_regs_le {P : Program} {Ec : RAMEnv} {s : RAMState} {B : ℕ} (hB : 2 ^ Ec.W ≤ B)
    (h : ∀ i, s.regs i ≤ B) (k : ℕ) : ∀ i, ((step P Ec)^[k] s).regs i ≤ B := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact pa_step_regs_le hB ih
theorem pa_foldl_xor_lt (L : List ℕ) (f : ℕ → ℕ) (W acc : ℕ) (hacc : acc < 2 ^ W)
    (hf : ∀ v, f v < 2 ^ W) : L.foldl (fun a v => a ^^^ f v) acc < 2 ^ W := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons v L ih => exact ih _ (Nat.xor_lt_two_pow hacc (hf v))
theorem pa_map_range_getD (L : List ℕ) :
    (List.range L.length).map (fun i => L.getD i 0) = L := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
open LinearSetReconciliation327.Main Finset
theorem pa_loop {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : LenOK G) {c : Ex} {s : St}
    (hc : c.depth ≤ 16) (N : ℕ) (I : ℕ → (ℕ → ℕ) → ℕ → Prop) (Q : ℕ → (ℕ → ℕ) → Prop)
    (hexit : ∀ n m acc, I n m acc → c.eval E m = 0 → Q (acc + (c.size + 1)) m)
    (hcond : ∀ n m acc, I n m acc → c.eval E m ≠ 0 → n < N)
    (hbody : ∀ n m acc, I n m acc → c.eval E m ≠ 0 →
      WP G progs E s m (fun c1 m1 => I (n + 1) m1 (acc + (c.size + 1 + c1 + 1)))) :
    ∀ n m acc, I n m acc → WP G progs E (.loop c s) m (fun c' m' => Q (acc + c') m') := by
  suffices H : ∀ r n, N - n ≤ r → ∀ m acc, I n m acc →
      WP G progs E (.loop c s) m (fun c' m' => Q (acc + c') m') from fun n => H _ n le_rfl
  intro r
  induction r with
  | zero =>
    intro n hr m acc hI
    refine wp_loop hc (fun h0 => hexit n m acc hI h0) (fun h0 => ?_)
    have := hcond n m acc hI h0; omega
  | succ r ih =>
    intro n hr m acc hI
    refine wp_loop hc (fun h0 => hexit n m acc hI h0) (fun h0 => ?_)
    have hn := hcond n m acc hI h0
    refine wp_mono (hbody n m acc hI h0) ?_
    intro c1 m1 hI1
    refine wp_mono (ih (n + 1) (by omega) m1 _ hI1) ?_
    intro c2 m2 hQ
    have e : acc + (c.size + 1 + c1 + 1) + c2 = acc + (c.size + 1 + c1 + 1 + c2) := by ring
    rw [e] at hQ; exact hQ
theorem pa_lt_ne {E : RAMEnv} {m : ℕ → ℕ} {a b : Ex} {x y : ℕ} (ha : a.eval E m = x)
    (hb : b.eval E m = y) (hW : 1 ≤ E.W) (h : (Ex.lt a b).eval E m ≠ 0) : x < y := by
  rw [pe_lt ha hb hW] at h; by_contra h'; rw [if_neg h'] at h; exact h rfl
theorem pa_lt_eq {E : RAMEnv} {m : ℕ → ℕ} {a b : Ex} {x y : ℕ} (ha : a.eval E m = x)
    (hb : b.eval E m = y) (hW : 1 ≤ E.W) (h : (Ex.lt a b).eval E m = 0) : y ≤ x := by
  rw [pe_lt ha hb hW] at h; by_contra h'; rw [if_pos (by omega)] at h; exact one_ne_zero h
section RowS
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
def paW (E : RAMEnv) (D : M2 F) (x : ℕ) : Prop :=
  (vbOf E + 10 ≤ x ∧ x < vbOf E + 192) ∨ ((lay E).SYN ≤ x ∧ x < (lay E).XL)
def Gd (E : RAMEnv) (D : M2 F) (x : Finset ℕ) (m : ℕ → ℕ) (a : ℕ) : Prop :=
  x ⊆ range D.P.n ∧ ZOK E D x m (a * D.P.w)
structure PaRow (E : RAMEnv) (D : M2 F) (m : ℕ → ℕ) (j : Fin D.P.d) (a : ℕ) : Prop where
  a_le : a ≤ D.P.B
  c6 : m (vbOf E + 6) = j.val
  c7 : m (vbOf E + 7) = a
  c8 : m (vbOf E + 8) = D.Wp a
  c9 : m (vbOf E + 9) = wordsOf (D.Wp a) (a * D.P.w)
  nx : m (vbOf E + 4) + a ≤ D.P.d * D.P.B
  fplo : (lay E).top ≤ m (fpCell E)
  fphi : m (fpCell E) + rsM E ≤ fpCap E D
  fresh : Fresh m (m (fpCell E))
  pay : ∃ y', PayOK E D m y'
variable {E : RAMEnv} {D : M2 F}
theorem pa_notW_low (hF : PaF E D) (hE : PaE E D) {x : ℕ} (h : x < vbOf E + 10) :
    ¬ paW E D x := by
  have := hF.work; have := hE.lSYN
  rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> omega
theorem pa_notW_mid (_hF : PaF E D) (_hE : PaE E D) {x : ℕ} (h1 : vbOf E + 192 ≤ x)
    (h2 : x < (lay E).SYN) : ¬ paW E D x := by
  rintro (⟨-, h⟩ | ⟨h, -⟩) <;> omega
theorem pa_notW_xl (hF : PaF E D) (hE : PaE E D) {x : ℕ} (h : (lay E).XL ≤ x) :
    ¬ paW E D x := by
  have := hF.work; have := hE.lXL; have := hE.lSYN
  rintro (⟨-, h1⟩ | ⟨-, h1⟩) <;> omega
theorem pa_notW_top (hF : PaF E D) (hE : PaE E D) {x : ℕ} (h : (lay E).top ≤ x) :
    ¬ paW E D x := by
  have := hF.work; have := hE.lTop; have := hE.lXL; have := hE.lSYN
  rintro (⟨-, h1⟩ | ⟨-, h1⟩) <;> omega
theorem pa_W_sc {k : ℕ} (h1 : 10 ≤ k) (h2 : k < 192) : paW E D (vbOf E + k) :=
  Or.inl ⟨by omega, by omega⟩
theorem pa_W_syn (hE : PaE E D) {q : ℕ} (h : q ≤ D.P.ell) : paW E D ((lay E).SYN + q) := by
  right; rw [hE.lXL, hE.lSYN]; constructor <;> omega
theorem pa_PR_notW (hF : PaF E D) (hE : PaE E D) {j s : ℕ} (hj : j < D.P.d) (hs : s < D.P.ell) :
    ¬ paW E D ((lay E).PR + j * D.P.ell + s) := by
  have : j * D.P.ell + s < D.P.d * D.P.ell := by
    have : (j + 1) * D.P.ell ≤ D.P.d * D.P.ell := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at this; omega
  apply pa_notW_mid hF hE
  · rw [hE.lPR]; have := hF.work; omega
  · rw [hE.lPR, hE.lSYN]; omega
theorem PaRow.frame (hF : PaF E D) (hE : PaE E D) {m m' : ℕ → ℕ} {j : Fin D.P.d} {a : ℕ}
    (hr : PaRow E D m j a) (hfr : ∀ x, ¬ paW E D x → m' x = m x) : PaRow E D m' j a := by
  have hl : ∀ k, k < 10 → m' (vbOf E + k) = m (vbOf E + k) := fun k hk =>
    hfr _ (pa_notW_low hF hE (by omega))
  have hfp : m' (fpCell E) = m (fpCell E) := hl 2 (by norm_num)
  have hpay := hF.pay
  refine ⟨hr.a_le, by rw [hl 6 (by norm_num)]; exact hr.c6, by rw [hl 7 (by norm_num)]; exact hr.c7,
    by rw [hl 8 (by norm_num)]; exact hr.c8, by rw [hl 9 (by norm_num)]; exact hr.c9,
    by rw [hl 4 (by norm_num)]; exact hr.nx, by rw [hfp]; exact hr.fplo,
    by rw [hfp]; exact hr.fphi, ?_, ?_⟩
  · rw [hfp]; intro x hx
    rw [hfr _ (pa_notW_top hF hE (le_trans hr.fplo hx))]; exact hr.fresh x hx
  · obtain ⟨y', hy'⟩ := hr.pay
    exact ⟨y', fun b hb => by rw [hfr _ (pa_notW_low hF hE (by omega))]; exact hy' b hb⟩
theorem Gd.frame (hF : PaF E D) (hE : PaE E D) {x : Finset ℕ} {m m' : ℕ → ℕ} {a : ℕ}
    (hg : Gd E D x m a) (hfr : ∀ x, ¬ paW E D x → m' x = m x) : Gd E D x m' a := by
  refine ⟨hg.1, fun j s' h1 h2 => ?_⟩
  rw [hfr _ (pa_PR_notW hF hE j.isLt h2)]; exact hg.2 j s' h1 h2
theorem pa_len_le (hF : PaF E D) {a : ℕ} (ha : a ≤ D.P.B) :
    wordsOf (D.Wp a) (a * D.P.w) ≤ D.P.ell := by
  have := pa_wordsOf_le (D.Wp a) (a * D.P.w) (hF.Wp a ha).2.1
  have : a * D.P.w ≤ D.P.B * D.P.w := Nat.mul_le_mul_right _ ha
  rw [hF.ell]; omega
end RowS
section Clr
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_clr (hG : LenOK G) (hF : PaF E D) (hE : PaE E D) {m : ℕ → ℕ} {j : Fin D.P.d} {a : ℕ}
    (hr : PaRow E D m j a) :
    WP G progs E paClr m (fun c m' => c ≤ 50 * D.P.ell + 50 ∧ (∀ x, ¬ paW E D x → m' x = m x) ∧
      ∀ q < wordsOf (D.Wp a) (a * D.P.w), m' ((lay E).SYN + q) = 0) := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hL := pa_len_le hF hr.a_le
  set Len := wordsOf (D.Wp a) (a * D.P.w) with hLen
  have hLP : Len < 2 ^ E.W := by omega
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  set m0 := Function.update m (vbOf E + 10) 0 with hm0
  have h0 : ∀ x, ¬ paW E D x → m0 x = m x := fun x hx => by
    rw [hm0, Function.update_of_ne (fun h => hx (by rw [h]; exact pa_W_sc (by norm_num) (by norm_num)))]
  have r9 : ∀ m' : ℕ → ℕ, (∀ x, ¬ paW E D x → m' x = m x) → (paR 9).eval E m' = Len :=
    fun m' hm' => pa_R hF (by norm_num) (by
      rw [hm' _ (pa_notW_low hF hE (by omega))]; exact hr.c9) hLP
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun q m' acc => m' (vbOf E + 10) = q ∧ q ≤ Len ∧
    (∀ x, ¬ paW E D x → m' x = m x) ∧ (∀ q' < q, m' ((lay E).SYN + q') = 0) ∧ acc ≤ 46 * q
  refine wp_mono (pa_loop (E := E) (progs := progs) hG (by decide) Len I
    (fun c m' => c ≤ 50 * D.P.ell + 40 ∧ (∀ x, ¬ paW E D x → m' x = m x) ∧
      ∀ q < Len, m' ((lay E).SYN + q) = 0) ?_ ?_ ?_ 0 m0 0 ⟨by rw [hm0, Function.update_self], by omega, h0,
      fun q h => absurd h (by omega), le_refl _⟩) ?_
  · rintro q m' acc ⟨h10, hq, hfr, hz, hacc⟩ hc
    have hq' : Len ≤ q := pa_lt_eq (pa_R hF (by norm_num) h10 (by omega)) (r9 m' hfr) (by omega) hc
    refine ⟨?_, hfr, fun q' hq'' => hz q' (by omega)⟩
    have : 46 * q ≤ 46 * D.P.ell := Nat.mul_le_mul_left _ (by omega)
    simp only [Ex.size, paR, scalE]; omega
  · rintro q m' acc ⟨h10, hq, hfr, hz, hacc⟩ hc
    exact pa_lt_ne (pa_R hF (by norm_num) h10 (by omega)) (r9 m' hfr) (by omega) hc
  · rintro q m' acc ⟨h10, hq, hfr, hz, hacc⟩ hc
    have hqL : q < Len := pa_lt_ne (pa_R hF (by norm_num) h10 (by omega)) (r9 m' hfr) (by omega) hc
    have hsyn := pa_eSYN hF hE (m := m')
    have hSq : (lay E).SYN + q < 2 ^ E.W := by
      have := hF.arr; unfold paArr at this; rw [hE.lSYN]; rw [hE.lSYN] at hsyn; omega
    refine wp_seq (wp_store (by decide) (by decide) ?_)
    rw [pe_add hsyn (pa_R hF (by norm_num) h10 (by omega)) hSq, pe_c (by omega)]
    refine wp_store (by decide) (by decide) ?_
    have h10' : (Function.update m' ((lay E).SYN + q) 0) (vbOf E + 10) = q := by
      rw [Function.update_of_ne (by have := hF.work; rw [hE.lSYN]; omega)]; exact h10
    rw [pa_C hF (by norm_num), pe_add (pa_R hF (by norm_num) h10' (by omega)) (pe_c (by omega))
      (by omega)]
    refine ⟨by rw [Function.update_self], by omega, fun x hx => ?_, fun q' hq' => ?_, ?_⟩
    · rw [Function.update_of_ne (fun h => hx (by rw [h]; exact pa_W_sc (by norm_num) (by norm_num))),
        Function.update_of_ne (fun h => hx (by rw [h]; exact pa_W_syn hE (by omega)))]
      exact hfr x hx
    · have hne : (lay E).SYN + q' ≠ vbOf E + 10 := by
        have := hF.work; rw [hE.lSYN]; omega
      rw [Function.update_of_ne hne, Function.update_apply]
      split_ifs with h
      · rfl
      · exact hz q' (by omega)
    · simp only [Ex.size, paR, paC, scalE, paSYN, paPR, paD]; omega
  · rintro c m' ⟨hc, hfr, hz⟩
    refine ⟨?_, hfr, hz⟩
    simp only [Ex.size, paC, scalE] at hc ⊢; omega
end Clr
open LinearSetReconciliation327.Main Finset
theorem pa_bits_lt (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w : ℕ) :
    ∑ k ∈ range w, f k * 2 ^ k < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ]
    have := hf w
    have : f w * 2 ^ w ≤ 2 ^ w := by nlinarith [Nat.one_le_two_pow (n := w)]
    omega
def paU (m : ℕ → ℕ) (base k : ℕ) : ℕ := ∑ k' ∈ range k, (m (base + k') % 2) * 2 ^ k'
theorem paU_lt (m : ℕ → ℕ) (base k : ℕ) : paU m base k < 2 ^ k :=
  pa_bits_lt _ (fun k' => by have := Nat.mod_lt (m (base + k')) (by norm_num : 0 < 2); omega) k
theorem paU_succ (m : ℕ → ℕ) (base k : ℕ) :
    paU m base (k + 1) = paU m base k + (m (base + k) % 2) * 2 ^ k := by
  unfold paU; rw [sum_range_succ]
section Syn
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_upd_sc {m : ℕ → ℕ} {k v x : ℕ} (hk1 : 10 ≤ k) (hk2 : k < 192) (hx : ¬ paW E D x) :
    Function.update m (vbOf E + k) v x = m x :=
  Function.update_of_ne (fun h => hx (by rw [h]; exact pa_W_sc hk1 hk2)) _ _
theorem pa_syn_ne (hF : PaF E D) (hE : PaE E D) {q k : ℕ} (hk : k < 4096) :
    (lay E).SYN + q ≠ vbOf E + k := by
  have := hF.work; rw [hE.lSYN]; omega
theorem pa_jl {d l j s : ℕ} (hj : j < d) (hs : s < l) : j * l + s < d * l := by
  have : (j + 1) * l ≤ d * l := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, one_mul] at this; omega
theorem pa_aw {B w a k : ℕ} (ha : a < B) (hk : k < w) : a * w + k < B * w := pa_jl ha hk
theorem pa_uloop (hG : LenOK G) (hF : PaF E D) (hE : PaE E D) {mu : ℕ → ℕ} {j : Fin D.P.d}
    {a a' : ℕ} (hr : PaRow E D mu j a) (h11 : mu (vbOf E + 11) = a') (ha' : a' < a)
    (h12 : mu (vbOf E + 12) = 0) (h13 : mu (vbOf E + 13) = 0) :
    WP G progs E paULoop mu (fun c m' => c ≤ 100 * D.P.w + 20 ∧
      (∀ x, x ≠ vbOf E + 12 → x ≠ vbOf E + 13 → m' x = mu x) ∧
      m' (vbOf E + 13) = paU mu ((lay E).PR + (j.val * D.P.ell + a' * D.P.w)) D.P.w) := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hwW := hF.wW
  have hpw : 2 ^ D.P.w ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpw' : 4 * 2 ^ D.P.w ≤ 2 ^ E.W := by
    rw [show E.W = 2 + (E.W - 2) by omega, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have haB := hr.a_le
  set base := (lay E).PR + (j.val * D.P.ell + a' * D.P.w) with hbase
  have hjB := j.isLt
  have hell := hF.ell
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun k m acc => m (vbOf E + 12) = k ∧ k ≤ D.P.w ∧
    m (vbOf E + 13) = paU mu base k ∧ (∀ x, x ≠ vbOf E + 12 → x ≠ vbOf E + 13 → m x = mu x) ∧
    acc ≤ 90 * k
  have r12 : ∀ m : ℕ → ℕ, ∀ k, m (vbOf E + 12) = k → k ≤ D.P.w → (paR 12).eval E m = k :=
    fun m k h hk => pa_R hF (by norm_num) h (by omega)
  refine wp_mono (pa_loop (E := E) (progs := progs) hG (by decide) D.P.w I
    (fun c m' => c ≤ 100 * D.P.w + 20 ∧ (∀ x, x ≠ vbOf E + 12 → x ≠ vbOf E + 13 → m' x = mu x) ∧
      m' (vbOf E + 13) = paU mu base D.P.w) ?_ ?_ ?_ 0 mu 0
      ⟨h12, by omega, by rw [h13]; rfl, fun _ _ _ => rfl, le_refl _⟩) ?_
  · rintro k m acc ⟨h12', hk, h13', hfr, hacc⟩ hc
    have hk' := pa_lt_eq (r12 m k h12' hk) (hE.eW m) (by omega) hc
    have hkw : k = D.P.w := by omega
    subst hkw
    refine ⟨?_, hfr, h13'⟩
    simp only [Ex.size, paR, scalE, paD]; omega
  · rintro k m acc ⟨h12', hk, h13', hfr, hacc⟩ hc
    exact pa_lt_ne (r12 m k h12' hk) (hE.eW m) (by omega) hc
  · rintro k m acc ⟨h12', hk, h13', hfr, hacc⟩ hc
    have hkw := pa_lt_ne (r12 m k h12' hk) (hE.eW m) (by omega) hc
    have h6 : m (vbOf E + 6) = j.val := by rw [hfr _ (by omega) (by omega)]; exact hr.c6
    have h11' : m (vbOf E + 11) = a' := by rw [hfr _ (by omega) (by omega)]; exact h11
    have hs : a' * D.P.w + k < D.P.ell := by rw [hell]; exact pa_aw (by omega) hkw
    have hjl := pa_jl hjB hs
    have eAddr : paPRaddr.eval E m = base + k := by
      have := hF.arr; unfold paArr at this; have := hF.work
      have e1 : paPRaddr.eval E m = E.det dFree + (j.val * D.P.ell + a' * D.P.w + k) :=
        pe_add (hE.eFree m) (pe_add (pe_add (pe_mul (pa_R hF (by norm_num) h6 (by omega))
          (hE.eEll m) (by omega)) (pe_mul (pa_R hF (by norm_num) h11' (by omega)) (hE.eW m)
          (by omega)) (by omega)) (r12 m k h12' hk) (by omega)) (by omega)
      rw [e1, hbase, hE.lPR]; ring
    have hbit : (m (base + k) % 2) * 2 ^ k ≤ 2 ^ k := by
      have := Nat.mod_lt (m (base + k)) (by norm_num : 0 < 2)
      nlinarith [Nat.one_le_two_pow (n := k)]
    have hk2 : 2 ^ k ≤ 2 ^ D.P.w := Nat.pow_le_pow_right (by norm_num) hk
    have hU := paU_lt mu base k
    have eBit : (Ex.shl (.band (.m paPRaddr) (.c 1)) (paR 12)).eval E m =
        (m (base + k) % 2) * 2 ^ k := by
      refine pe_shl (pe_band1 (pe_m' eAddr) (pe_c (by omega)) (by omega)) (r12 m k h12' hk)
        (by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]; omega) |>.trans ?_
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
    have hmb : m (base + k) = mu (base + k) := by
      have := hF.work; rw [hE.lPR] at hbase
      exact hfr _ (by omega) (by omega)
    refine wp_seq (wp_store (by decide) (by decide) ?_)
    rw [pa_C hF (by norm_num), pe_add (pa_R hF (by norm_num) h13' (by omega)) eBit (by omega)]
    refine wp_store (by decide) (by decide) ?_
    have h12'' : (Function.update m (vbOf E + 13) (paU mu base k + m (base + k) % 2 * 2 ^ k))
        (vbOf E + 12) = k := by rw [Function.update_of_ne (by omega)]; exact h12'
    rw [pa_C hF (by norm_num), pe_add (r12 _ k h12'' hk) (pe_c (by omega)) (by omega)]
    refine ⟨by rw [Function.update_self], by omega, ?_, fun x h1 h2 => ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self, paU_succ, hmb]
    · rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hfr x h1 h2
    · simp only [Ex.size, paR, paC, scalE, paPRaddr, paPR, paD]; omega
  · rintro c m' ⟨hc, hfr, h13'⟩
    exact ⟨by omega, hfr, h13'⟩
end Syn
end LinearSetReconciliation327.Main.Z
end


