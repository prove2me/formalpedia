-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.fn_eval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:33.342448+00:00
-- url     : https://prove2.me/submissions/9bc09c1a-e0e8-4709-8888-b361f11855f6

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR
import Definitions.hex_0d.hex_6d.Def_RecoveryStorage3SUM_I1U3

set_option autoImplicit false

namespace RS3_PR9e

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RecoveryStorage3SUM.PR

/-! ## Pure: the pair list -/

theorem pairs_getElem? {α β : Type*} (l1 : List α) (l2 : List β) (d1 : α) (d2 : β) (x : ℕ) :
    (l1.flatMap fun a => l2.map fun b => (a, b))[x]? =
      if x < l1.length * l2.length then
        some (l1.getD (x / l2.length) d1, l2.getD (x % l2.length) d2) else none := by
  induction l1 generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.getElem?_append, List.length_map]
    by_cases hx : x < l2.length
    · have h0 : x / l2.length = 0 := Nat.div_eq_of_lt hx
      have h1 : x % l2.length = x := Nat.mod_eq_of_lt hx
      rw [if_pos hx, if_pos (by simp; nlinarith), h0, h1]
      simp [List.getD_eq_getElem?_getD, hx]
    · rw [if_neg hx, ih]
      have hn : 0 < l2.length ∨ l2.length = 0 := by omega
      rcases hn with hn | hn
      · obtain ⟨y, rfl⟩ : ∃ y, x = l2.length + y := ⟨x - l2.length, by omega⟩
        have e1 : (l2.length + y) / l2.length = y / l2.length + 1 := by
          rw [Nat.add_comm, Nat.add_div_right _ hn]
        have e2 : (l2.length + y) % l2.length = y % l2.length := Nat.add_mod_left _ _
        simp only [List.length_cons, e1, e2, Nat.add_sub_cancel_left]
        by_cases h : y < l.length * l2.length
        · rw [if_pos h, if_pos (by rw [Nat.add_mul]; omega)]; simp
        · rw [if_neg h, if_neg (by rw [Nat.add_mul]; omega)]
      · simp [hn]

theorem paddedMap_eq (X B R : Finset ℤ) (p x : ℕ) :
    paddedMap X B R p x = if x < X.card * B.card then
      (if (X.sort (· ≤ ·)).getD (x / B.card) 0 + (B.sort (· ≤ ·)).getD (x % B.card) 0 ∉
          markedSet R B then
        residue p ((X.sort (· ≤ ·)).getD (x / B.card) 0 + (B.sort (· ≤ ·)).getD (x % B.card) 0)
       else p + x % p) else p + x % p := by
  unfold paddedMap partPairs
  rw [pairs_getElem? _ _ 0 0 x, Finset.length_sort, Finset.length_sort]
  split_ifs <;> simp_all


/-! ## The eval block -/

def t1 : Fin NV := 56
def t2 : Fin NV := 57
def t3 : Fin NV := 59
def t4 : Fin NV := 60
def t5 : Fin NV := 61
def t6 : Fin NV := 62
def t7 : Fin NV := 63

def evPair : HS := seqs [.udiv t5 EIN vN, .umod t6 EIN vN, .aget t5 aXI t5, .mul t7 t5 vN,
  .add t7 t7 t6, .aget t7 aMK t7, .aget t5 aAS t5, .aget t6 aBSO t6, .add t5 t5 t6, .setc t6 1,
  .sub t7 t7 t6]

def evIn : HS := .seq (seqs [.umod t3 EIN vP, .add t3 t3 vP, .mul t4 vXL vN, .sub t4 EIN t4])
  (.ite t4 (.seq evPair (.ite t7 (resHS EOUT t5 vP t6) (.mov EOUT t3))) (.mov EOUT t3))

def gEval : HS := .ite EIN (.setc EOUT 0)
  (.seq (.add t1 vP vP) (.seq (.sub t2 EIN t1) (.ite t2 evIn (.setc EOUT 0))))

theorem gEval_free : gEval.EvalFree ∧ gEval.CoinFree := by
  constructor <;> simp [gEval, evIn, evPair, resHS, seqs, HS.EvalFree, HS.CoinFree]

theorem gEval_wv (y : Fin NV) (h1 : (y : ℕ) < 56) (h2 : y ≠ EOUT) : gEval.wv y = false := by
  revert y; decide

theorem gEval_wa (t : Fin NA) : gEval.wa t = false := by revert t; decide

theorem gEval_we : gEval.we = false := by decide

/-- The host value computed by `gEval`. -/
def hostVal (Z : ZS) (x : ℤ) (p n L : ℤ) : ℤ :=
  if x < 0 then 0 else if x - 2 * p < 0 then
    (if x - L * n < 0 then
      (if Z.a aMK (Z.a aXI (x / n).toNat * n + x % n).toNat - 1 < 0 then
        (Z.a aAS (Z.a aXI (x / n).toNat).toNat + Z.a aBSO (x % n).toNat) % p
       else x % p + p)
     else x % p + p)
  else 0

section
variable {E : Env} {w : ℕ}

/-- The inner part, on any state `Y` with the right inputs and arrays. -/
theorem evIn_host (Z Y : ZS) (x : ℤ) (p n L : ℕ) (hw : 16 ≤ w)
    (hEIN : Y.v EIN = x) (hvP : Y.v vP = p) (hvN : Y.v vN = n) (hvXL : Y.v vXL = L)
    (hYa : Y.a = Z.a) (hp : 1 ≤ p) (hp2 : 2 * (p : ℤ) < 2 ^ (w - 2)) (hx0 : 0 ≤ x)
    (hx2 : x < 2 * p) (hn : 1 ≤ n) (hnn : ((n * n : ℕ) : ℤ) < 2 ^ (w - 2))
    (hwin : Win w (n * n)) (hL : L ≤ n)
    (hxi : ∀ ia < L, 0 ≤ Z.a aXI ia ∧ Z.a aXI ia < n)
    (hmk : ∀ k < n * n, 0 ≤ Z.a aMK k ∧ Z.a aMK k ≤ 1)
    (hab : ∀ i < n, ∀ j < n, -(2 ^ (w - 2) : ℤ) < Z.a aAS i + Z.a aBSO j ∧
      Z.a aAS i + Z.a aBSO j < 2 ^ (w - 2)) :
    zok w evIn Y ∧ (zsl evIn Y).v EOUT =
      (if x - L * n < 0 then
        (if Z.a aMK (Z.a aXI (x / n).toNat * n + x % n).toNat - 1 < 0 then
          (Z.a aAS (Z.a aXI (x / n).toNat).toNat + Z.a aBSO (x % n).toNat) % p
         else x % p + p)
       else x % p + p) := by
  have hw0 : 0 < w := by omega
  have h12 : (2:ℤ) ^ (w - 1) = 2 * 2 ^ (w - 2) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0:ℤ) < 2 ^ (w - 2) := by positivity
  have hrng : ∀ v : ℤ, -(2 ^ (w - 2) : ℤ) ≤ v → v < 2 ^ (w - 2) → (iv w v).toInt = v :=
    fun v h1 h2 => toInt_iv' hw0 (by linarith) (by linarith)
  have hnn' : (n : ℤ) * n < 2 ^ (w - 2) := by exact_mod_cast hnn
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hnle : (n : ℤ) ≤ n * n := by nlinarith
  have hL' : (L : ℤ) ≤ n := by exact_mod_cast hL
  by_cases hin : x - L * n < 0
  · -- pair branch
    have hq0 : 0 ≤ x / n := Int.ediv_nonneg hx0 (by omega)
    have hqL : x / n < L := by
      rw [Int.ediv_lt_iff_lt_mul (by omega)]; linarith
    have hr0 : 0 ≤ x % n := Int.emod_nonneg _ (by omega)
    have hrn : x % n < n := Int.emod_lt_of_pos _ (by omega)
    have hqL' : (x / n).toNat < L := by omega
    obtain ⟨hi0, hin'⟩ := hxi _ hqL'
    set i := Z.a aXI (x / n).toNat with hi
    have hidx0 : 0 ≤ i * n + x % n := by positivity
    have hidx1 : i * n + x % n < n * n := by nlinarith
    have hidxN : (i * n + x % n).toNat < n * n := by
      have : ((n * n : ℕ) : ℤ) = n * n := by push_cast; ring
      omega
    obtain ⟨hm0, hm1⟩ := hmk _ hidxN
    have hitn : i.toNat < n := by omega
    have hrn' : (x % n).toNat < n := by omega
    obtain ⟨hab1, hab2⟩ := hab _ hitn _ hrn'
    have hwinle : ∀ k : ℕ, k ≤ n * n → Win w k := fun k hk => hwin.mono hk
    have hx1 : x < 2 ^ (w - 1) := by linarith
    have hn2 : (n : ℤ) < 2 ^ (w - 1) := by linarith
    have hp1 : (p : ℤ) < 2 ^ (w - 1) := by linarith
    have hnn2 : (n * n : ℕ) = n * n := rfl
    constructor
    · simp +decide only [evIn, evPair, seqs, zok, zsl, ZS.setv_v, ZS.setv_a, hEIN, hvP, hvN, hvXL,
        hYa, if_true, if_false, if_pos hin, ← hi]
      refine ⟨⟨⟨hx0, hx1, by positivity, hp1⟩, trivial⟩, hrng _ (by nlinarith) (by linarith),
        ⟨⟨hx0, hx1, by positivity, hn2⟩, ⟨hx0, hx1, by positivity, hn2⟩,
          ⟨hq0, by linarith, hwinle _ (by
            have := Nat.le_mul_self n; omega)⟩, trivial, trivial,
          ⟨hidx0, by linarith, hwinle _ hidxN.le⟩,
          ⟨hi0, by linarith, hwinle _ (by have := Nat.le_mul_self n; omega)⟩,
          ⟨hr0, by linarith, hwinle _ (by have := Nat.le_mul_self n; omega)⟩, trivial⟩,
        hrng _ (by linarith) (by linarith), ?_⟩
      split_ifs
      · apply zok_res hw0 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
        all_goals simp +decide only [ZS.setv_v, hvP, if_true, if_false]
        all_goals first | linarith | omega
      all_goals trivial
    · simp +decide only [evIn, evPair, seqs, zsl, ZS.setv_v, ZS.setv_a, hEIN, hvP, hvN, hvXL,
        hYa, if_true, if_false, if_pos hin, ← hi]
      split_ifs
      · rw [zsl_res EOUT t5 vP t6 (by decide) (by decide) (by decide) (by decide) (by decide) _
          (by simp +decide only [ZS.setv_v, hvP, if_true, if_false]; omega)]
        simp +decide only [ZS.setv_v, hvP, if_true, if_false]
      · simp +decide only [ZS.setv_v, if_true, if_false]
  · have hx1 : x < 2 ^ (w - 1) := by linarith
    have hp1 : (p : ℤ) < 2 ^ (w - 1) := by linarith
    constructor
    · simp +decide only [evIn, evPair, seqs, zok, zsl, ZS.setv_v, ZS.setv_a, hEIN, hvP, hvN, hvXL,
        hYa, if_true, if_false, if_neg hin]
      have hLn : (0:ℤ) ≤ L * n := by positivity
      exact ⟨⟨⟨hx0, hx1, by positivity, hp1⟩, trivial⟩, hrng _ (by nlinarith) (by linarith),
        trivial⟩
    · simp +decide only [evIn, evPair, seqs, zok, zsl, ZS.setv_v, ZS.setv_a, hEIN, hvP, hvN, hvXL,
        hYa, if_true, if_false, if_neg hin]

theorem evIn_wv (y : Fin NV) (h1 : (y : ℕ) < 56) (h2 : y ≠ EOUT) : evIn.wv y = false := by
  revert y; decide

theorem evIn_wa (t : Fin NA) : evIn.wa t = false := by revert t; decide

theorem evIn_we : evIn.we = false := by decide

theorem evIn_cost : zcost evIn ≤ 250 := by
  have h := cA_le
  simp only [evIn, evPair, seqs, zcost, cC_1, resHS, cC_0]
  have := h aXI; have := h aMK; have := h aAS; have := h aBSO
  omega

theorem gEval_host (Z : ZS) (x : ℤ) (p n L : ℕ) (hw : 16 ≤ w)
    (hEIN : Z.v EIN = x) (hvP : Z.v vP = p) (hvN : Z.v vN = n) (hvXL : Z.v vXL = L)
    (hp : 1 ≤ p) (hp2 : 2 * (p : ℤ) < 2 ^ (w - 2)) (hx1 : -(2 ^ (w - 2) : ℤ) ≤ x)
    (hx2 : x < 2 ^ (w - 2)) (hn : 1 ≤ n) (hnn : ((n * n : ℕ) : ℤ) < 2 ^ (w - 2))
    (hwin : Win w (n * n)) (hL : L ≤ n)
    (hxi : ∀ ia < L, 0 ≤ Z.a aXI ia ∧ Z.a aXI ia < n)
    (hmk : ∀ k < n * n, 0 ≤ Z.a aMK k ∧ Z.a aMK k ≤ 1)
    (hab : ∀ i < n, ∀ j < n, -(2 ^ (w - 2) : ℤ) < Z.a aAS i + Z.a aBSO j ∧
      Z.a aAS i + Z.a aBSO j < 2 ^ (w - 2)) :
    ZRuns E w gEval Z 300 (fun Z' => Z'.v EOUT = hostVal Z x p n L ∧
      (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ EOUT → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by
  have hw0 : 0 < w := by omega
  have h12 : (2:ℤ) ^ (w - 1) = 2 * 2 ^ (w - 2) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0:ℤ) < 2 ^ (w - 2) := by positivity
  have hrng : ∀ v : ℤ, -(2 ^ (w - 2) : ℤ) ≤ v → v < 2 ^ (w - 2) → (iv w v).toInt = v :=
    fun v h1 h2 => toInt_iv' hw0 (by linarith) (by linarith)
  have hne : ∀ y : Fin NV, (y : ℕ) < 56 → y ≠ t1 ∧ y ≠ t2 ∧ y ≠ EOUT ∨ y = EOUT := by
    intro y hy
    by_cases h : y = EOUT
    · exact Or.inr h
    · refine Or.inl ⟨?_, ?_, h⟩ <;> (rintro rfl; exact absurd hy (by decide))
  refine (ZRuns.ite (x := EIN) (by rw [hEIN]; exact hrng x hx1 hx2) (ka := 2) (kb := 260)
    (fun h => ?_) (fun h => ?_)).mono (by norm_num) (fun _ h => h)
  · rw [hEIN] at h
    refine (zsl_runs (.setc EOUT 0) Z trivial ?_).mono (by simp [zcost, cC_0]) (fun _ h => h)
    refine ⟨by simp [zsl, hostVal, h], fun y _ hy => ?_, rfl, rfl⟩
    simp [zsl, hy]
  · rw [hEIN] at h
    set Z2 := (Z.setv t1 (p + p)).setv t2 (x - (p + p)) with hZ2
    have e2 : ∀ y : Fin NV, (y : ℕ) < 56 → Z2.v y = Z.v y := by
      intro y hy
      rcases hne y hy with ⟨a1, a2, _⟩ | rfl
      · simp [Z2, a1, a2]
      · simp +decide [Z2]
    refine ZRuns.seq' (k1 := 1) (k2 := 258) (zsl_runs (.add t1 vP vP) Z trivial
      (P := fun Z' => Z' = Z.setv t1 (p + p)) (by simp [zsl, hvP])) (fun Z1 h1 => ?_)
      (by norm_num)
    subst h1
    refine ZRuns.seq' (k1 := 1) (k2 := 257) (zsl_runs (.sub t2 EIN t1) _ trivial
      (P := fun Z' => Z' = Z2) ?_) (fun Z1 h1 => ?_) (by norm_num)
    · simp +decide [zsl, hEIN, Z2]
    subst h1
    have hv2 : Z2.v t2 = x - 2 * p := by simp [Z2]; ring
    refine (ZRuns.ite (x := t2) (by rw [hv2]; exact hrng _ (by linarith) (by linarith))
      (ka := 250) (kb := 2) (fun h2 => ?_) (fun h2 => ?_)).mono (by norm_num) (fun _ h => h)
    · rw [hv2] at h2
      have H := evIn_host Z Z2 x p n L hw (by simp +decide [Z2, hEIN])
        (by rw [e2 _ (by decide), hvP]) (by rw [e2 _ (by decide), hvN])
        (by rw [e2 _ (by decide), hvXL]) rfl hp hp2 (by omega) (by linarith) hn hnn hwin hL hxi
        hmk hab
      refine (zsl_runs evIn Z2 H.1 ?_).mono evIn_cost (fun _ h => h)
      refine ⟨?_, fun y hy hyE => ?_, ?_, ?_⟩
      · rw [H.2]; simp only [hostVal, if_neg h, if_pos h2]
      · rw [zsl_v_frame _ _ (evIn_wv y hy hyE), e2 y hy]
      · funext t; rw [zsl_a_frame _ _ (evIn_wa t)]; rfl
      · rw [zsl_e_frame _ evIn_we]; rfl
    · rw [hv2] at h2
      refine (zsl_runs (.setc EOUT 0) Z2 trivial ?_).mono (by simp [zcost, cC_0]) (fun _ h => h)
      refine ⟨by simp [zsl, hostVal, h, h2], fun y hy hyE => ?_, rfl, rfl⟩
      simp only [zsl, ZS.setv_v, if_neg hyE]; exact e2 y hy
end

end RS3_PR9e

namespace RS3_PR9e

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RecoveryStorage3SUM.PR

theorem sq_le_bigI (cfg : VCfg) (n : ℕ) : n * n ≤ bigI cfg n := by
  unfold bigI
  have h1 : 1 ≤ (cfg.cJ + cfg.cK + cfg.cA + 12) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

theorem getD_mem_of_lt {l : List ℤ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem bso_mem (X : PCtx) {j : ℕ} (h : j < X.bso.length) : X.bso.getD j 0 ∈ X.bs := by
  have := getD_mem_of_lt h
  simpa [PCtx.bso] using this

theorem bso_len (X : PCtx) (hG : X.Good) : X.bso.length = X.n := by
  simp only [PCtx.bso, Finset.length_sort]
  rw [List.toFinset_card_of_nodup hG.1.bs_nodup, hG.1.bs_length]

theorem hostVal_eq (X : PCtx) (hG : X.Good) (p : ℕ) (Xs : Finset ℤ) (xi : List ℤ) (wg : ℕ)
    (Z : ZS) (x : ℤ) (hp : 1 ≤ p) (hxi : ∀ i ∈ xi, 0 ≤ i ∧ i < X.n)
    (hvals : valsOf X.as xi = Xs.sort (· ≤ ·))
    (hXI : ∀ i < xi.length, Z.a aXI i = xi.getD i 0) (hAS : ∀ i < X.n, Z.a aAS i = X.as.getD i 0)
    (hBSO : ∀ i < X.n, Z.a aBSO i = X.bso.getD i 0)
    (hMK : ∀ ia ib, ia < X.n → ib < X.n → Z.a aMK (ia * X.n + ib) =
      if X.as.getD ia 0 + X.bso.getD ib 0 ∈ markedSet X.Rl.toFinset X.bs.toFinset then 1 else 0)
    (hwg : 2 * p < 2 ^ wg) :
    hostVal Z x p X.n xi.length = ((evalV (2 * p) (X.fnF Xs p) x % 2 ^ wg : ℕ) : ℤ) := by
  have hBc : X.bs.toFinset.card = X.n := by
    rw [List.toFinset_card_of_nodup hG.1.bs_nodup, hG.1.bs_length]
  have hXc : Xs.card = xi.length := by
    have := congrArg List.length hvals
    simp only [valsOf, List.length_map, Finset.length_sort] at this; omega
  have hn : 0 < X.n ∨ X.n = 0 := by omega
  unfold hostVal
  rw [show evalV (2 * p) (X.fnF Xs p) x = if 0 ≤ x ∧ x < ((2 * p : ℕ) : ℤ) then
    X.fnF Xs p x.toNat else 0 from rfl]
  by_cases hx0 : x < 0
  · rw [if_pos hx0, if_neg (by omega)]; simp
  by_cases hx2 : x - 2 * p < 0
  swap
  · rw [if_neg hx0, if_neg hx2, if_neg (by push_cast; omega)]; simp
  rw [if_neg hx0, if_pos hx2, if_pos (show 0 ≤ x ∧ x < ((2 * p : ℕ) : ℤ) by push_cast; omega)]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, by omega⟩
  simp only [Int.toNat_natCast]
  have hk2 : k < 2 * p := by omega
  have hval : ∀ v : ℕ, v < 2 * p → v % 2 ^ wg = v := fun v hv => Nat.mod_eq_of_lt (by omega)
  unfold PCtx.fnF
  rw [paddedMap_eq, hXc, hBc]
  by_cases hin : (k : ℤ) - xi.length * X.n < 0
  · have hin' : k < xi.length * X.n := by
      have : ((xi.length * X.n : ℕ) : ℤ) = xi.length * X.n := by push_cast; ring
      omega
    rw [if_pos hin, if_pos hin']
    rcases hn with hn | hn
    swap
    · simp [hn] at hin'
    have hq : (k : ℤ) / X.n = ((k / X.n : ℕ) : ℤ) := by push_cast; rfl
    have hr : (k : ℤ) % X.n = ((k % X.n : ℕ) : ℤ) := by push_cast; rfl
    have hqL : k / X.n < xi.length := by
      rw [Nat.div_lt_iff_lt_mul hn]; exact hin'
    have hrn : k % X.n < X.n := Nat.mod_lt _ hn
    rw [hq, hr, Int.toNat_natCast, Int.toNat_natCast, hXI _ hqL]
    have hmem := hxi _ (getD_mem_of_lt hqL)
    obtain ⟨i, hi⟩ : ∃ i : ℕ, xi.getD (k / X.n) 0 = i := ⟨(xi.getD (k / X.n) 0).toNat, by omega⟩
    rw [hi] at hmem ⊢
    have hin2 : i < X.n := by omega
    have hsortA : (Xs.sort (· ≤ ·)).getD (k / X.n) 0 = X.as.getD i 0 := by
      rw [← hvals]; unfold valsOf
      rw [List.getD_eq_getElem _ _ (by simpa using hqL), List.getElem_map]
      rw [List.getD_eq_getElem _ _ hqL] at hi
      rw [hi]; simp
    have hsortB : (X.bs.toFinset.sort (· ≤ ·)).getD (k % X.n) 0 = X.bso.getD (k % X.n) 0 := rfl
    rw [hsortA, hsortB]
    have e1 : ((i : ℤ) * X.n + ((k % X.n : ℕ) : ℤ)).toNat = i * X.n + k % X.n := by
      push_cast; omega
    rw [Int.toNat_natCast, e1, hMK i _ hin2 hrn, hAS i hin2, hBSO _ hrn]
    by_cases hm : X.as.getD i 0 + X.bso.getD (k % X.n) 0 ∈
        markedSet X.Rl.toFinset X.bs.toFinset
    · rw [if_pos hm, if_neg (by norm_num), if_neg (not_not.2 hm)]
      rw [hval _ (by have := Nat.mod_lt k (show 0 < p by omega); omega)]
      push_cast; ring
    · rw [if_neg hm, if_pos (by norm_num), if_pos hm]
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
      have hres : residue p (X.as.getD i 0 + X.bso.getD (k % X.n) 0) < p := by
        unfold residue
        have := Int.emod_lt_of_pos (X.as.getD i 0 + X.bso.getD (k % X.n) 0) hp0
        have := Int.emod_nonneg (X.as.getD i 0 + X.bso.getD (k % X.n) 0) hp0.ne'
        omega
      rw [hval _ (by omega)]
      unfold residue
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')]
  · have hin' : ¬ k < xi.length * X.n := by
      have : ((xi.length * X.n : ℕ) : ℤ) = xi.length * X.n := by push_cast; ring
      omega
    rw [if_neg hin, if_neg hin']
    rw [hval _ (by have := Nat.mod_lt k (show 0 < p by omega); omega)]
    push_cast; ring

end RS3_PR9e

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RecoveryStorage3SUM.PR RS3_PR9e in
theorem solution : ∃ ev : HS, ev.EvalFree ∧ ev.CoinFree ∧ ∃ κe : ℕ,
    ∀ X : PCtx, X.Good → X.cfg.n0 < X.n → ∀ (p : ℕ) (Xs : Finset ℤ) (xi : List ℤ) (wg : ℕ)
      (Z : ZS) (x : ℤ), 1 ≤ p → (∀ i ∈ xi, 0 ≤ i ∧ i < X.n) → xi.length ≤ X.n →
      valsOf X.as xi = Xs.sort (· ≤ ·) →
      Z.v vP = p → Z.v vN = X.n → Z.v vXL = xi.length →
      (∀ i < xi.length, Z.a aXI i = xi.getD i 0) → (∀ i < X.n, Z.a aAS i = X.as.getD i 0) →
      (∀ i < X.n, Z.a aBSO i = X.bso.getD i 0) →
      (∀ ia ib, ia < X.n → ib < X.n → Z.a aMK (ia * X.n + ib) =
        if X.as.getD ia 0 + X.bso.getD ib 0 ∈ markedSet X.Rl.toFinset X.bs.toFinset then 1
        else 0) →
      2 * p < 2 ^ wg → wg + 2 ≤ X.w → InGr wg x → Z.v EIN = x →
      ZRuns X.E X.w ev Z κe (fun Z' =>
        Z'.v EOUT = ((evalV (2 * p) (X.fnF Xs p) x % 2 ^ wg : ℕ) : ℤ) ∧
        (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ EOUT → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by
  refine ⟨gEval, gEval_free.1, gEval_free.2, 300, ?_⟩
  intro X hG hn0 p Xs xi wg Z x hp hxi hxl hvals hvP hvN hvXL hXI hAS hBSO hMK hwg hww hx hEIN
  have hG' := hG
  obtain ⟨hleg, hW, -, -, -⟩ := hG
  have hw16 : 16 ≤ X.w := hW.1
  have hpos : (0:ℤ) < 2 ^ (X.w - 2) := by positivity
  have hwgle : (2:ℤ) ^ wg ≤ 2 ^ (X.w - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hwg' : (2 * p : ℤ) < 2 ^ wg := by exact_mod_cast hwg
  have hwin : Win X.w (X.n * X.n) := hW.2.2.1.mono (by have := sq_le_bigI X.cfg X.n; omega)
  have hWb := Win_bnd hwin
  have h12 : (2:ℤ) ^ (X.w - 1) = 2 * 2 ^ (X.w - 2) := by rw [← pow_succ']; congr 1; omega
  have hx' : -(2 ^ (X.w - 2) : ℤ) ≤ x ∧ x < 2 ^ (X.w - 2) := by
    obtain ⟨h1, h2⟩ := hx
    have : (2:ℤ) ^ (wg - 1) ≤ 2 ^ (X.w - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    constructor <;> linarith
  have hHb := hW.2.1
  have habs : ∀ v ∈ X.as ++ X.bs, |v| ≤ (X.H : ℤ) * ((X.n : ℤ) + 2) ^ X.kp := by
    intro v hv
    rcases List.mem_append.1 hv with h | h
    · exact hleg.as_bounded v h
    · exact hleg.bs_bounded v h
  have hHb' : 8 * ((X.H : ℤ) * ((X.n : ℤ) + 2) ^ X.kp) < 2 ^ (X.w - 2) := by
    have h := hHb; zify at h; linarith
  refine (gEval_host Z x p X.n xi.length hw16 hEIN hvP hvN hvXL hp (by linarith) hx'.1 hx'.2
    (by omega) (by push_cast at hWb ⊢; linarith) hwin hxl ?_ ?_ ?_).mono le_rfl ?_
  · intro ia hia
    rw [hXI ia hia]
    have := hxi _ (getD_mem_of_lt hia)
    exact ⟨this.1, this.2⟩
  · intro k hk
    have hn : 0 < X.n := by omega
    have hq : k / X.n < X.n := by rw [Nat.div_lt_iff_lt_mul hn]; exact hk
    have := hMK (k / X.n) (k % X.n) hq (Nat.mod_lt _ hn)
    rw [Nat.div_add_mod'] at this
    rw [this]; split_ifs <;> norm_num
  · intro i hi j hj
    rw [hAS i hi, hBSO j hj]
    have ha := habs _ (List.mem_append_left _ (getD_mem_of_lt (by rw [hleg.as_length]; exact hi)))
    have hb := habs _ (List.mem_append_right _ (bso_mem X (by
      rw [bso_len X hG']; exact hj)))
    rw [abs_le] at ha hb
    constructor <;> linarith
  · rintro Z' ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, h3, h4⟩
    rw [h1]
    exact hostVal_eq X hG' p Xs xi wg Z x hp
      hxi hvals hXI hAS hBSO hMK hwg
