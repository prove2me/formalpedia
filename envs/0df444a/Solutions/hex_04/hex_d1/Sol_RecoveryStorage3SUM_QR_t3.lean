-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:02:45.430448+00:00
-- url     : https://prove2.me/submissions/e4d62975-9cd3-4942-b177-c3a8dd77387d

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT
import Theorems.hex_3c.hex_fe.Thm_RecoveryStorage3SUM_QR_tcount

set_option autoImplicit false

namespace RS3_QT_t3

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

abbrev vT : Fin NV := 40
abbrev vTC : Fin NV := 41
abbrev vO1 : Fin NV := 42
abbrev vBASE : Fin NV := 43
abbrev vA : Fin NV := 44
abbrev vD : Fin NV := 45
abbrev vRHO : Fin NV := 46
abbrev vTMP : Fin NV := 47
abbrev vAH : Fin NV := 48
abbrev vH : Fin NV := 49
abbrev vLIM : Fin NV := 50
abbrev vCA : Fin NV := 51
abbrev vX : Fin NV := 52
abbrev vX' : Fin NV := 54
abbrev vS : Fin NV := 55
abbrev vSC : Fin NV := 56
abbrev vONEI : Fin NV := 57
abbrev vIDX : Fin NV := 59
abbrev vB : Fin NV := 60
abbrev vX1 : Fin NV := 61
abbrev vX2 : Fin NV := 62
abbrev vX3 : Fin NV := 63
abbrev vNZ : Fin NV := 26
abbrev vY : Fin NV := 37
abbrev vY2 : Fin NV := 38

def ib1 : HS := seqs [.sub vIDX vH vONEI, .setc vY2 8, .add vY vIDX vY2, .eget vB vY,
  .add vY vA vMX, .mul vY vY vUB, .add vY vY vGB, .setc vY2 1, .add vY vY vY2, .eget vX1 vY,
  .add vY vB vMX, .mul vY vY vUB, .add vY vY vGB, .setc vY2 2, .add vY vY vY2, .eget vX2 vY,
  .add vY vA vB, .add vY vY vMX, .add vY vY vMX, .mul vY vY vUB, .add vY vY vGB, .eget vX3 vY]
def ib2 : HS := seqs [.setc vNZ 1, .add vY vA vB, .sub vY vY vC,
  .ite vY .skip (seqs [.sub vY vC vA, .sub vY vY vB, .ite vY .skip (.setc vNZ 0)])]
def ib3 : HS := seqs [.setc vY2 1, .sub vY vY2 vX3, .mul vY vY vX1, .mul vY vY vX2,
  .mul vY vY vNZ, .add vCNT vCNT vY, .setc vY2 3, .mul vY vIDX vY2, .setc vY2 2, .add vY vY vY2,
  .mul vY vY vUB, .add vY vY vBASE, .eget vH vY]
def ib : HS := .seq ib1 (.seq ib2 ib3)
def ob1 : HS := seqs [.aget vA aDISC vT, .sub vD vR vA]
def ob2 : HS := resHS vRHO vD vP vTMP
def ob3 : HS := seqs [.setc vY2 3, .mul vAH vRHO vY2, .mul vAH vAH vUB, .add vAH vAH vBASE,
  .eget vH vAH, .add vY vAH vUB, .eget vCA vY, .sub vX vA vAS,
  .ite vX (.mov vLIM vCA) (.seq (.sub vX' vAS vA) (.ite vX' (.setc vLIM 0) (.mov vLIM vMS)))]
def obInc : HS := seqs [.add vT vT vO1, .sub vTC vT vND]
def ob : HS := seqs [ob1, ob2, ob3, forLoop vS vLIM vSC vONEI ib, obInc]
def pre3 : HS := seqs [.setc vCNT 0, .setc vO1 1, .setc vT 0, .sub vTC vT vND,
  .mul vBASE vNC vKL, .setc vY2 2, .add vBASE vBASE vY2, .mul vBASE vJ vBASE, .setc vY2 4,
  .add vBASE vBASE vY2, .add vBASE vBASE vGB]
def t3HS : HS := .seq pre3 (.loop vTC ob)

theorem t3HS_free : t3HS.CoinFree ∧ t3HS.EvalFree := by
  simp [t3HS, pre3, ob, ob1, ob2, ob3, obInc, ib, ib1, ib2, ib3, resHS, forLoop, seqs,
    HS.CoinFree, HS.EvalFree]

/-! ## Straight-line pieces -/

theorem ib1_v (Z : ZS) :
    (zsl ib1 Z).v vIDX = Z.v vH - Z.v vONEI ∧
    (zsl ib1 Z).v vB = Z.e (Z.v vH - Z.v vONEI + 8).toNat ∧
    (zsl ib1 Z).v vX1 = Z.e ((Z.v vA + Z.v vMX) * Z.v vUB + Z.v vGB + 1).toNat ∧
    (zsl ib1 Z).v vX2 = Z.e ((Z.e (Z.v vH - Z.v vONEI + 8).toNat + Z.v vMX) * Z.v vUB +
      Z.v vGB + 2).toNat ∧
    (zsl ib1 Z).v vX3 = Z.e ((Z.v vA + Z.e (Z.v vH - Z.v vONEI + 8).toNat + Z.v vMX + Z.v vMX) *
      Z.v vUB + Z.v vGB).toNat := by
  simp +decide [ib1, seqs, zsl]

theorem ib1_zok (w : ℕ) (Z : ZS)
    (h1 : 0 ≤ Z.v vH - Z.v vONEI + 8) (h1' : Z.v vH - Z.v vONEI + 8 < 2 ^ (w - 1))
    (h2 : 0 ≤ (Z.v vA + Z.v vMX) * Z.v vUB + Z.v vGB + 1)
    (h2' : (Z.v vA + Z.v vMX) * Z.v vUB + Z.v vGB + 1 < 2 ^ (w - 1))
    (h3 : 0 ≤ (Z.e (Z.v vH - Z.v vONEI + 8).toNat + Z.v vMX) * Z.v vUB + Z.v vGB + 2)
    (h3' : (Z.e (Z.v vH - Z.v vONEI + 8).toNat + Z.v vMX) * Z.v vUB + Z.v vGB + 2 < 2 ^ (w - 1))
    (h4 : 0 ≤ (Z.v vA + Z.e (Z.v vH - Z.v vONEI + 8).toNat + Z.v vMX + Z.v vMX) * Z.v vUB + Z.v vGB)
    (h4' : (Z.v vA + Z.e (Z.v vH - Z.v vONEI + 8).toNat + Z.v vMX + Z.v vMX) * Z.v vUB + Z.v vGB <
      2 ^ (w - 1)) :
    zok w ib1 Z := by
  simp +decide [ib1, seqs, zok, zsl]
  exact ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, ⟨h4, h4'⟩⟩

theorem ib2_v (Z : ZS) :
    (zsl ib2 Z).v vNZ = if Z.v vA + Z.v vB = Z.v vC then 0 else 1 := by
  simp only [ib2, seqs, zsl]
  simp +decide
  split_ifs <;> first | rfl | omega

theorem ib2_zok (w : ℕ) (hw : 0 < w) (Z : ZS)
    (h1 : -(2 ^ (w - 1) : ℤ) < Z.v vA + Z.v vB - Z.v vC)
    (h2 : Z.v vA + Z.v vB - Z.v vC < 2 ^ (w - 1)) : zok w ib2 Z := by
  simp +decide [ib2, seqs, zok, zsl]
  exact ⟨bmod_id hw (by linarith) h2, fun _ => bmod_id hw (by linarith) (by linarith)⟩

theorem ib3_v (Z : ZS) :
    (zsl ib3 Z).v vCNT = Z.v vCNT + (1 - Z.v vX3) * Z.v vX1 * Z.v vX2 * Z.v vNZ ∧
    (zsl ib3 Z).v vH = Z.e ((Z.v vIDX * 3 + 2) * Z.v vUB + Z.v vBASE).toNat := by
  simp +decide [ib3, seqs, zsl]

theorem ib3_zok (w : ℕ) (Z : ZS)
    (h1 : 0 ≤ (Z.v vIDX * 3 + 2) * Z.v vUB + Z.v vBASE)
    (h1' : (Z.v vIDX * 3 + 2) * Z.v vUB + Z.v vBASE < 2 ^ (w - 1)) : zok w ib3 Z := by
  simp +decide [ib3, seqs, zok, zsl]
  exact ⟨h1, h1'⟩

theorem ob1_v (Z : ZS) :
    (zsl ob1 Z).v vA = Z.a aDISC (Z.v vT).toNat ∧
    (zsl ob1 Z).v vD = Z.v vR - Z.a aDISC (Z.v vT).toNat := by
  simp +decide [ob1, seqs, zsl]

theorem ob1_zok (w : ℕ) (Z : ZS) (h0 : 0 ≤ Z.v vT) (h1 : Z.v vT < 2 ^ (w - 1))
    (h2 : Win w (Z.v vT).toNat) : zok w ob1 Z := by
  simp +decide [ob1, seqs, zok]
  exact ⟨h0, h1, h2⟩

theorem ob2_eq (Z : ZS) (hp : 0 < Z.v vP) :
    zsl ob2 Z = (Z.setv vRHO (Z.v vD % Z.v vP)).setv vTMP 0 :=
  zsl_res vRHO vD vP vTMP (by decide) (by decide) (by decide) (by decide) (by decide) Z hp

theorem ob2_zok (w : ℕ) (hw : 0 < w) (Z : ZS) (h1 : -(2 ^ (w - 1) : ℤ) < Z.v vD)
    (h2 : Z.v vD < 2 ^ (w - 1)) (hp : 0 < Z.v vP) (hp2 : Z.v vP < 2 ^ (w - 1)) : zok w ob2 Z :=
  zok_res hw vRHO vD vP vTMP (by decide) (by decide) (by decide) (by decide) (by decide) Z h1 h2
    hp hp2

theorem ob3_v (Z : ZS) :
    (zsl ob3 Z).v vH = Z.e (Z.v vRHO * 3 * Z.v vUB + Z.v vBASE).toNat ∧
    (zsl ob3 Z).v vLIM = (if Z.v vA - Z.v vAS < 0 then
      Z.e (Z.v vRHO * 3 * Z.v vUB + Z.v vBASE + Z.v vUB).toNat
      else if Z.v vAS - Z.v vA < 0 then 0 else Z.v vMS) := by
  simp only [ob3, seqs, zsl]
  simp +decide
  split_ifs <;> simp +decide

theorem ob3_zok (w : ℕ) (hw : 0 < w) (Z : ZS)
    (h1 : 0 ≤ Z.v vRHO * 3 * Z.v vUB + Z.v vBASE)
    (h1' : Z.v vRHO * 3 * Z.v vUB + Z.v vBASE + Z.v vUB < 2 ^ (w - 1)) (hub : 0 ≤ Z.v vUB)
    (h2 : -(2 ^ (w - 1) : ℤ) < Z.v vA - Z.v vAS) (h2' : Z.v vA - Z.v vAS < 2 ^ (w - 1)) :
    zok w ob3 Z := by
  simp +decide [ob3, seqs, zok, zsl]
  refine ⟨⟨h1, by linarith⟩, ⟨by linarith, h1'⟩, bmod_id hw (by linarith) h2', ?_⟩
  intro _
  exact bmod_id hw (by linarith) (by linarith)

theorem obInc_v (Z : ZS) :
    (zsl obInc Z).v vT = Z.v vT + Z.v vO1 ∧ (zsl obInc Z).v vTC = Z.v vT + Z.v vO1 - Z.v vND := by
  simp +decide [obInc, seqs, zsl]

theorem pre3_v (Z : ZS) :
    (zsl pre3 Z).v vCNT = 0 ∧ (zsl pre3 Z).v vO1 = 1 ∧ (zsl pre3 Z).v vT = 0 ∧
    (zsl pre3 Z).v vTC = 0 - Z.v vND ∧
    (zsl pre3 Z).v vBASE = Z.v vJ * (Z.v vNC * Z.v vKL + 2) + 4 + Z.v vGB := by
  simp +decide [pre3, seqs, zsl]

/-! ## Write sets -/

def IW (y : Fin NV) : Prop := y = vS ∨ y = vSC ∨ y = vONEI ∨ y = vIDX ∨ y = vY ∨ y = vY2 ∨
  y = vB ∨ y = vX1 ∨ y = vX2 ∨ y = vX3 ∨ y = vNZ ∨ y = vCNT ∨ y = vH

def OW (y : Fin NV) : Prop := y = vNZ ∨ y = vCNT ∨ y = vY ∨ y = vY2 ∨ 40 ≤ (y : ℕ)

theorem ib_frame (Z : ZS) (y : Fin NV) (hy : ¬ IW y) : (zsl ib Z).v y = Z.v y :=
  zsl_v_frame ib y (by revert hy; revert y; unfold IW; decide) Z

theorem ob123_frame (Z : ZS) (y : Fin NV) (hy : ¬ OW y) :
    (zsl ob3 (zsl ob2 (zsl ob1 Z))).v y = Z.v y := by
  have w1 : ob1.wv y = false := by revert hy; revert y; unfold OW; decide
  have w2 : ob2.wv y = false := by revert hy; revert y; unfold OW; decide
  have w3 : ob3.wv y = false := by revert hy; revert y; unfold OW; decide
  rw [zsl_v_frame ob3 y w3, zsl_v_frame ob2 y w2, zsl_v_frame ob1 y w1]

theorem obInc_frame (Z : ZS) (y : Fin NV) (hy : ¬ OW y) : (zsl obInc Z).v y = Z.v y :=
  zsl_v_frame obInc y (by revert hy; revert y; unfold OW; decide) Z

theorem pre3_frame (Z : ZS) (y : Fin NV) (hy : ¬ OW y) : (zsl pre3 Z).v y = Z.v y :=
  zsl_v_frame pre3 y (by revert hy; revert y; unfold OW; decide) Z

theorem IW_OW (y : Fin NV) (h : IW y) : OW y := by
  revert h; revert y; unfold IW OW; decide

theorem ib_e (Z : ZS) : (zsl ib Z).e = Z.e := zsl_e_frame _ (by decide) _
theorem ib_a (Z : ZS) : (zsl ib Z).a = Z.a := by
  funext t; exact zsl_a_frame _ t (by revert t; decide) Z
theorem ob123_e (Z : ZS) : (zsl ob3 (zsl ob2 (zsl ob1 Z))).e = Z.e := by
  rw [zsl_e_frame ob3 (by decide), zsl_e_frame ob2 (by decide), zsl_e_frame ob1 (by decide)]
theorem ob123_a (Z : ZS) : (zsl ob3 (zsl ob2 (zsl ob1 Z))).a = Z.a := by
  funext t
  rw [zsl_a_frame ob3 t (by revert t; decide), zsl_a_frame ob2 t (by revert t; decide),
    zsl_a_frame ob1 t (by revert t; decide)]
theorem obInc_e (Z : ZS) : (zsl obInc Z).e = Z.e := zsl_e_frame _ (by decide) _
theorem obInc_a (Z : ZS) : (zsl obInc Z).a = Z.a := by
  funext t; exact zsl_a_frame _ t (by revert t; decide) Z
theorem pre3_e (Z : ZS) : (zsl pre3 Z).e = Z.e := zsl_e_frame _ (by decide) _
theorem pre3_a (Z : ZS) : (zsl pre3 Z).a = Z.a := by
  funext t; exact zsl_a_frame _ t (by revert t; decide) Z

/-! ## Amortized while loop -/

theorem zwhileA {E : Env} {w : ℕ} (x : Fin NV) (body : HS) (Inv : ZS → Prop) (μ : ZS → ℕ)
    (hr : ∀ Z, Inv Z → (iv w (Z.v x)).toInt = Z.v x)
    (hstep : ∀ Z, Inv Z → Z.v x < 0 →
      ∃ k, ZRuns E w body Z k (fun Z' => Inv Z' ∧ μ Z' + k + 5 ≤ μ Z)) :
    ∀ Z, Inv Z → ZRuns E w (.loop x body) Z (μ Z + 5) (fun Z' => Inv Z' ∧ ¬ Z'.v x < 0) := by
  intro Z
  induction hm : μ Z using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
    intro hI c
    have hx : (iv w (Z.v x)).toInt = Z.v x := hr Z hI
    by_cases hc : Z.v x < 0
    · obtain ⟨k, hk⟩ := hstep Z hI hc
      obtain ⟨t1, A1, c1, E1, ⟨hc1, Z1, rfl, hI1, hμ⟩, ht1⟩ := hk c
      subst c1
      obtain ⟨t2, A2, c2, E2, p2, ht2⟩ := ih (μ Z1) (by omega) Z1 rfl hI1 c
      refine ⟨t1 + 5 + t2, A2, c2, HExec.loopT x body _ c _ c _ c2 t1 t2
        (by show (iv w (Z.v x)).toInt < 0; rw [hx]; exact hc) E1 E2, p2, ?_⟩
      omega
    · exact ⟨5, _, c, HExec.loopF _ _ _ _ (by show ¬ (iv w (Z.v x)).toInt < 0; rw [hx]; exact hc),
        ⟨rfl, Z, rfl, hI, hc⟩, by omega⟩

/-! ## Pure lemmas -/

theorem countP_take_flatMap {α β : Type} [LinearOrder α] (g : α → List β) (Q : β → Bool) :
    ∀ (l : List α), l.Pairwise (· < ·) → ∀ n : ℕ,
    ((l.flatMap g).take n).countP Q =
      (l.map fun a => ((g a).take
        (n - ((l.filter (fun a' => decide (a' < a))).map fun a' => (g a').length).sum)).countP Q).sum
  | [], _, n => by simp
  | a :: t, h, n => by
    rw [List.pairwise_cons] at h
    rw [List.flatMap_cons, List.take_append, List.countP_append,
      countP_take_flatMap g Q t h.2 (n - (g a).length)]
    simp only [List.map_cons, List.sum_cons, List.filter_cons, lt_irrefl, decide_false,
      Bool.false_eq_true, ite_false]
    have h0 : List.filter (fun a' => decide (a' < a)) t = [] := by
      rw [List.filter_eq_nil_iff]; intro b hb; have := h.1 b hb; simp; exact le_of_lt this
    rw [h0]
    simp only [List.map_nil, List.sum_nil, Nat.sub_zero]
    congr 1
    apply congrArg; apply List.map_congr_left; intro b hb
    have := h.1 b hb
    simp [this, Nat.sub_sub]

theorem sort_lt (D : Finset ℤ) : (D.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort D (· ≤ ·)).and (Finset.sort_nodup D (· ≤ ·))).imp
    fun h => lt_of_le_of_ne h.1 h.2

theorem mem_discK_as (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : Fin X.JJ) (r u : ℕ) (a : ℤ)
    (ha : a ∈ discK X Rl runs dr j r u) : a ∈ X.as.toFinset := by
  unfold discK at ha
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
  obtain ⟨k, i, ha⟩ := ha
  split_ifs at ha with h1
  · unfold discOne at ha
    split at ha
    · simp at ha
    · split_ifs at ha with h2
      · split at ha
        · rename_i ab hab
          rw [Finset.mem_singleton] at ha
          subst ha
          have hm := List.mem_of_getElem? hab
          unfold partPairs at hm
          simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at hm
          obtain ⟨a', ha', b, _, hb⟩ := hm
          rw [← hb]
          unfold part at ha'
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha'
          obtain ⟨x, _, hx⟩ := ha'
          rw [← hx]; exact x.2
        · simp at ha
      · simp at ha
  · simp at ha

theorem abs_le_Mx (X : QCtx) (a : ℤ) (ha : a ∈ X.as.toFinset) : |a| ≤ (X.Mx : ℤ) := by
  have hb := X.hleg.as_bounded a (List.mem_toFinset.mp ha)
  unfold PolyBounded at hb
  unfold QCtx.Mx; push_cast; exact hb

theorem card_discOne_le (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : Fin X.JJ) (r : ℕ) (k : Fin X.KK)
    (i : Fin X.LL) : (discOne X Rl runs dr j r k i).card ≤ 1 := by
  unfold discOne
  split
  · simp
  · split_ifs
    · split <;> simp
    · simp

theorem card_discK_le (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : Fin X.JJ) (r u : ℕ) :
    (discK X Rl runs dr j r u).card ≤ X.KK * X.LL := by
  unfold discK
  refine Finset.card_biUnion_le.trans ?_
  calc _ ≤ ∑ _k : Fin X.KK, X.LL := Finset.sum_le_sum fun k _ => by
        refine Finset.card_biUnion_le.trans ?_
        calc _ ≤ ∑ _i : Fin X.LL, 1 := Finset.sum_le_sum fun i _ => by
              split_ifs
              · exact card_discOne_le X Rl runs dr j r k i
              · simp
          _ = X.LL := by simp
    _ = X.KK * X.LL := by simp

section limA

variable (X : QCtx) (D : Finset ℤ) (p r : ℕ)

theorem sLE_eq (a : ℤ) (ha : a ∈ D) :
    sLE X D p r a = (∑ a' ∈ D.filter (· < a), cntA X p r a') + cntA X p r a := by
  unfold sLE
  have : D.filter (· ≤ a) = insert a (D.filter (· < a)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hv, hle⟩; rcases lt_or_eq_of_le hle with h | h
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl h
    · rintro (h | ⟨hv, h⟩)
      · subst h; exact ⟨ha, le_refl _⟩
      · exact ⟨hv, le_of_lt h⟩
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem sLE_le_total (v : ℤ) : sLE X D p r v ≤ ∑ a ∈ D, cntA X p r a := by
  unfold sLE; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem limA_eq (ha : ∀ a ∈ D, |a| ≤ (X.Mx : ℤ)) (a : ℤ) (haD : a ∈ D) :
    limA X D p r a = min (cntA X p r a) (X.LL - ∑ a' ∈ D.filter (· < a), cntA X p r a') := by
  have hS := sLE_eq X D p r a haD
  unfold limA mStar
  by_cases h1 : (∑ a ∈ D, cntA X p r a) ≤ X.LL
  · have hA : aStar X D p r = (X.Mx : ℤ) + 1 := by unfold aStar; rw [if_pos h1]
    have hlt : a < aStar X D p r := by
      rw [hA]; have := ha a haD; have := le_abs_self a; linarith
    rw [if_pos hlt]
    have := sLE_le_total X D p r a
    omega
  · have hDne : D.Nonempty := by
      rcases D.eq_empty_or_nonempty with h | h
      · exfalso; apply h1; rw [h]; simp
      · exact h
    have hne : (D.filter fun v => X.LL ≤ sLE X D p r v).Nonempty := by
      refine ⟨D.max' hDne, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨D.max'_mem hDne, ?_⟩
      have : sLE X D p r (D.max' hDne) = ∑ a ∈ D, cntA X p r a := by
        unfold sLE; congr 1; ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hv; exact D.le_max' v hv
      omega
    set m := (D.filter fun v => X.LL ≤ sLE X D p r v).min' hne with hm
    have hA : aStar X D p r = m := by unfold aStar; rw [if_neg h1, dif_pos hne]
    have hmmem := (D.filter fun v => X.LL ≤ sLE X D p r v).min'_mem hne
    rw [← hm, Finset.mem_filter] at hmmem
    have hmin : ∀ v ∈ D, X.LL ≤ sLE X D p r v → m ≤ v := fun v hv hL =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hv, hL⟩)
    rw [hA]
    rcases lt_trichotomy a m with h | h | h
    · rw [if_pos h]
      have : sLE X D p r a < X.LL := by
        by_contra hc; push Not at hc; have := hmin a haD hc; exact absurd h (not_lt.mpr this)
      omega
    · rw [if_neg (by rw [h]; exact lt_irrefl _), if_pos h]
      rw [h]
      have hS' := sLE_eq X D p r m hmmem.1
      omega
    · rw [if_neg (not_lt.mpr (le_of_lt h)), if_neg (ne_of_gt h)]
      have hsub : D.filter (· ≤ m) ⊆ D.filter (· < a) := by
        intro v; simp only [Finset.mem_filter]; rintro ⟨hv, hle⟩; exact ⟨hv, lt_of_le_of_lt hle h⟩
      have h2 : sLE X D p r m ≤ ∑ a' ∈ D.filter (· < a), cntA X p r a' :=
        Finset.sum_le_sum_of_subset hsub
      omega

theorem aStar_abs (ha : ∀ a ∈ D, |a| ≤ (X.Mx : ℤ)) : |aStar X D p r| ≤ (X.Mx : ℤ) + 1 := by
  unfold aStar
  split_ifs with h1 h2
  · rw [abs_of_nonneg (by positivity)]
  · have := Finset.min'_mem _ h2
    rw [Finset.mem_filter] at this
    have := ha _ this.1; linarith
  · rw [abs_of_nonneg (by positivity)]

theorem sum_limA_le (ha : ∀ a ∈ D, |a| ≤ (X.Mx : ℤ)) :
    ∑ a ∈ D, limA X D p r a ≤ X.LL := by
  have key := countP_take_flatMap (fun a => List.replicate (cntA X p r a) (0 : ℕ))
    (fun _ => true) (D.sort (· ≤ ·)) (sort_lt D) X.LL
  have hle : (((D.sort (· ≤ ·)).flatMap fun a => List.replicate (cntA X p r a) (0 : ℕ)).take
      X.LL).countP (fun _ => true) ≤ X.LL :=
    (List.countP_le_length).trans (List.length_take_le _ _)
  rw [key] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  apply Finset.sum_congr rfl
  intro a haD
  rw [limA_eq X D p r ha a haD, List.countP_true, List.length_take, List.length_replicate]
  simp only [List.length_replicate]
  rw [← List.sum_toFinset _ ((Finset.sort_nodup _ _).filter _), List.toFinset_filter,
    Finset.sort_toFinset, min_comm]
  simp

theorem limA_le (ha : ∀ a ∈ D, |a| ≤ (X.Mx : ℤ)) (a : ℤ) (haD : a ∈ D) :
    limA X D p r a ≤ cntA X p r a := by
  rw [limA_eq X D p r ha a haD]; exact min_le_left _ _

end limA

theorem rootP_le_sq (n u v : ℕ) (hv : 0 < v) (huv : u ≤ 2 * v) :
    RecoveryStorage3SUM.Variant.rootP n u v ≤ (n + 2) ^ 2 := by
  unfold RecoveryStorage3SUM.Variant.rootP RecoveryStorage3SUM.Variant.iroot
  set r := Nat.findGreatest (fun r => r ^ v ≤ n ^ u) (n ^ u)
  have hr : r ^ v ≤ n ^ u :=
    Nat.findGreatest_spec (P := fun r => r ^ v ≤ n ^ u) (m := 0) (Nat.zero_le _)
      (by simp [Nat.pos_iff_ne_zero.mp hv])
  by_contra h
  push Not at h
  have h1 : ((n + 2) ^ 2) ^ v < r ^ v := Nat.pow_lt_pow_left h (by omega)
  have h2 : n ^ u ≤ (n + 2) ^ (2 * v) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) huv)
  rw [← pow_mul] at h1
  omega


theorem bnds3 (X : QCtx) (hS : X.S.OK) :
    (∀ k m, k < X.ub → m ≤ 6 * (X.Mx + X.Rp + X.n + 1) → X.cell k m < 2 ^ (X.w - 1)) ∧
    8 * (X.Mx + X.Rp + X.n + X.KK * X.LL + 2) < 2 ^ (X.w - 1) ∧
    (∀ k, k ≤ X.KK * X.LL → Win X.w k) ∧ 8 ≤ X.w := by
  obtain ⟨hc, hac, -, -, -, -, -, -, hb⟩ := hS
  have hn : X.as.length = X.n := X.hleg.as_length
  set n := X.n with hn_def
  set L := Nat.log 2 (n + 2) + 1 with hL
  set E := 2 ^ L with hE
  have hEn : n + 2 < E := Nat.lt_pow_succ_log_self (by norm_num) _
  have hE2 : 2 ≤ E := by omega
  have hE1 : 1 ≤ E := by omega
  have hLE : L < E := Nat.lt_two_pow_self
  have hL1 : 1 ≤ L := by omega
  have hlgX : RecoveryStorage3SUM.Variant.lg X.as.length = L := by
    rw [hn]; rfl
  have hw : 2 ^ X.w = E ^ X.S.b := by
    show 2 ^ (X.S.b * L) = _
    rw [mul_comm, pow_mul]
  have hwL : X.w = X.S.b * L := rfl
  clear_value E L
  set γ := X.S.cfg.cJ + X.S.cfg.cK + Nat.log 2 (X.S.q + 1) + Nat.log 2 X.S.H + X.S.kp + 20 with hγ
  set T := E ^ γ with hT
  have hpow : ∀ a, a ≤ γ → E ^ a ≤ T := fun a ha => Nat.pow_le_pow_right hE1 ha
  have hc2 : ∀ c : ℕ, c < E ^ c := fun c =>
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hE2 c)
  have hJJ : X.JJ ≤ T := by
    show X.S.cfg.cJ * RecoveryStorage3SUM.Variant.lg X.as.length ≤ T
    rw [hlgX]
    calc X.S.cfg.cJ * L ≤ E ^ X.S.cfg.cJ * E ^ 1 :=
          Nat.mul_le_mul (hc2 _).le (by simpa using hLE.le)
      _ = E ^ (X.S.cfg.cJ + 1) := by rw [pow_add]
      _ ≤ T := hpow _ (by omega)
  have hKK : X.KK ≤ T := by
    show X.S.cfg.cK * RecoveryStorage3SUM.Variant.lg X.as.length ≤ T
    rw [hlgX]
    calc X.S.cfg.cK * L ≤ E ^ X.S.cfg.cK * E ^ 1 :=
          Nat.mul_le_mul (hc2 _).le (by simpa using hLE.le)
      _ = E ^ (X.S.cfg.cK + 1) := by rw [pow_add]
      _ ≤ T := hpow _ (by omega)
  have hsq : (n + 2) ^ 2 ≤ E ^ 2 := Nat.pow_le_pow_left hEn.le 2
  have hLL : X.LL ≤ T := by
    show 6 * (max 1 (RecoveryStorage3SUM.Variant.rootP X.as.length (X.S.cfg.c - 2 * X.S.cfg.a)
      (2 * X.S.cfg.c)) * RecoveryStorage3SUM.Variant.lg X.as.length ^ 2) ≤ T
    rw [hlgX, hn]
    have hr := rootP_le_sq n (X.S.cfg.c - 2 * X.S.cfg.a) (2 * X.S.cfg.c) (by omega) (by omega)
    have hm : max 1 (RecoveryStorage3SUM.Variant.rootP n (X.S.cfg.c - 2 * X.S.cfg.a)
        (2 * X.S.cfg.c)) ≤ E ^ 2 := by
      apply max_le _ (hr.trans hsq); exact Nat.one_le_pow _ _ (by omega)
    have h6 : 6 ≤ E ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hE2 3)
    have hL2 : L ^ 2 ≤ E ^ 2 := Nat.pow_le_pow_left hLE.le 2
    calc 6 * (max 1 _ * L ^ 2) ≤ E ^ 3 * (E ^ 2 * E ^ 2) :=
          Nat.mul_le_mul h6 (Nat.mul_le_mul hm hL2)
      _ = E ^ 7 := by rw [← pow_add, ← pow_add]
      _ ≤ T := hpow _ (by omega)
  have hRp : X.Rp ≤ E ^ 5 := by
    show RecoveryStorage3SUM.Variant.rootP X.as.length (3 * X.S.cfg.c + 2 * X.S.cfg.a)
      (2 * X.S.cfg.c) * RecoveryStorage3SUM.Variant.lg X.as.length ^ 3 ≤ E ^ 5
    rw [hlgX, hn]
    have hr := rootP_le_sq n (3 * X.S.cfg.c + 2 * X.S.cfg.a) (2 * X.S.cfg.c) (by omega) (by omega)
    calc _ ≤ E ^ 2 * E ^ 3 := Nat.mul_le_mul (hr.trans hsq) (Nat.pow_le_pow_left hLE.le 3)
      _ = E ^ 5 := by rw [← pow_add]
  have hRT : X.Rp ≤ T := le_trans hRp (hpow _ (by omega))
  have hnT : n + 2 ≤ T := le_trans hEn.le (by simpa using hpow 1 (by omega))
  have hq : X.S.q + 1 < E ^ (Nat.log 2 (X.S.q + 1) + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_left hE2 _)
  have hcs : X.cs.length ≤ T := by
    have h1 := X.hq.cs_length
    calc X.cs.length ≤ X.S.q * n := h1
      _ ≤ E ^ (Nat.log 2 (X.S.q + 1) + 1) * E ^ 1 :=
          Nat.mul_le_mul (by omega) (by simp; omega)
      _ = E ^ (Nat.log 2 (X.S.q + 1) + 2) := by rw [← pow_add]
      _ ≤ T := hpow _ (by omega)
  have hH : X.S.H < E ^ (Nat.log 2 X.S.H + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_left hE2 _)
  have hMx : X.Mx ≤ T := by
    show X.S.H * (n + 2) ^ X.S.kp ≤ T
    calc X.S.H * (n + 2) ^ X.S.kp ≤ E ^ (Nat.log 2 X.S.H + 1) * E ^ X.S.kp :=
          Nat.mul_le_mul hH.le (Nat.pow_le_pow_left hEn.le _)
      _ = E ^ (Nat.log 2 X.S.H + 1 + X.S.kp) := by rw [← pow_add]
      _ ≤ T := hpow _ (by omega)
  have hA' : X.as'.length ≤ n := by
    rw [← List.toFinset_card_of_nodup X.hq.as'_nodup, ← hn]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro x hx; simp only [List.mem_toFinset] at hx ⊢; exact X.hq.as'_subset x hx
  have hB' : X.bs'.length ≤ n := by
    have hbn : X.bs.length = n := X.hleg.bs_length
    rw [← List.toFinset_card_of_nodup X.hq.bs'_nodup, ← hbn]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro x hx; simp only [List.mem_toFinset] at hx ⊢; exact X.hq.bs'_subset x hx
  have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hbig : 1024 * T ^ 5 ≤ 2 ^ X.w := by
    have hb' : γ * 5 + 10 ≤ X.S.b := by
      unfold b0 at hb; omega
    rw [hw]
    calc 1024 * T ^ 5 ≤ E ^ 10 * T ^ 5 :=
          Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hE2 10))
      _ = E ^ (γ * 5 + 10) := by rw [pow_add, pow_mul, mul_comm]
      _ ≤ E ^ X.S.b := Nat.pow_le_pow_right hE1 hb'
  have hw8 : 8 ≤ X.w := by
    rw [hwL]
    have : 8 ≤ X.S.b := by unfold b0 at hb; omega
    exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have hwpow : 2 ^ X.w = 2 * 2 ^ (X.w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hWw : X.W * X.w < 2 ^ X.w := by
    have h0 := X.hsto.1
    have := (X.mP 0).isLt
    show X.ws.length * X.w < _
    unfold QCtx.ws; rw [← h0]; exact this
  have hW8 : 8 * X.W < 2 ^ X.w :=
    lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hw8) hWw
  have hub : X.ub ≤ 8 * T ^ 4 := by
    show 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL) ≤ 8 * T ^ 4
    have h1 : X.cs.length * X.KK * X.LL ≤ T ^ 3 := by
      calc X.cs.length * X.KK * X.LL ≤ T * T * T := Nat.mul_le_mul (Nat.mul_le_mul hcs hKK) hLL
        _ = T ^ 3 := by ring
    have h2 : X.JJ * (2 + X.cs.length * X.KK * X.LL) ≤ T * (2 + T ^ 3) :=
      Nat.mul_le_mul hJJ (by omega)
    have h3 : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) _
    have h4 : 1 ≤ T ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h5 : T * (2 + T ^ 3) = 2 * T + T ^ 4 := by ring
    omega
  have h3 : T ≤ T ^ 5 := Nat.le_self_pow (by norm_num) _
  have h4 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hKL : X.KK * X.LL ≤ T ^ 5 := by
    calc X.KK * X.LL ≤ T * T := Nat.mul_le_mul hKK hLL
      _ = T ^ 2 := by ring
      _ ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  refine ⟨?_, by omega, ?_, hw8⟩
  · intro k m hk hm
    show X.W + 4 + X.as'.length + X.bs'.length + X.cs.length + k + X.ub * m < _
    have hm' : m ≤ 18 * T := by omega
    have h1 : X.ub * m ≤ 8 * T ^ 4 * (18 * T) := Nat.mul_le_mul hub hm'
    have h2 : 8 * T ^ 4 * (18 * T) = 144 * T ^ 5 := by ring
    omega
  · intro k hk
    unfold Win
    omega


theorem p_mem (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) :
    Nat.Prime (runs j).1 ∧ X.Rp ≤ (runs j).1 ∧ (runs j).1 < 2 * X.Rp := by
  have hwf := X.hwf
  rw [hst] at hwf
  have h := hwf.2.2.2.2.1 j
  simp only [RecoveryStorage3SUM.Param.passingAttemptsP, Finset.mem_filter,
    RecoveryStorage3SUM.Param.attemptSpaceP, Finset.mem_product,
    RecoveryStorage3SUM.Param.primeSpaceP, Finset.mem_Ico] at h
  exact ⟨h.1.1.2, h.1.1.1.1, h.1.1.1.2⟩


theorem qm_cells {w : ℕ} (hw : 0 < w) (ws : List ℤ) (mP : ℤ → BitVec w) (hS : RecoveryStorage3SUM.FN.StoredAs ws mP)
    (q : List ℤ) :
    ∀ a < ws.length, queryMemory w mP q ((a : ℤ) + 1) = iv w (ws.getD a 0) := by
  obtain ⟨h0, hc⟩ := hS
  have hL : storedLength mP = ws.length * w := h0
  intro a ha
  have hW : storedWords w (storedLength mP) = ws.length := by
    rw [hL]; unfold storedWords
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul]; omega
  unfold queryMemory
  rw [if_neg (by omega), if_neg (by omega), if_pos (by rw [hW]; omega)]
  have ht : ((a : ℤ) + 1).toNat - 1 = a := by omega
  rw [ht, hc a ha]
  have hlt : (BitVec.ofInt w (ws.getD a 0)).toNat < 2 ^ (storedLength mP - a * w) := by
    refine lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hL]
    have : (a + 1) * w ≤ ws.length * w := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this
    omega
  rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ws_ok (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) :
    7 + X.n ≤ X.W ∧ ∀ t < X.n, X.ws.getD (7 + t) 0 = (Bsort X).getD t 0 := by
  have hcard : X.bs.toFinset.card = X.n := by
    rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  have hlen : (Bsort X).length = X.n := by
    unfold Bsort; rw [Finset.length_sort, hcard]
  have hws : X.ws = ([2, (X.as.length : ℤ), (X.JJ : ℤ), (X.KK : ℤ), (X.LL : ℤ), (X.TT : ℤ),
      (Rl.length : ℤ)] ++ Bsort X) ++ (Rl ++ ((List.finRange X.JJ).flatMap fun j =>
        [((runs j).1 : ℤ)] ++
          ((List.finRange X.KK).flatMap fun k => (List.finRange X.LL).flatMap fun i =>
            ((RecoveryStorage3SUM.Adaptive.part ((runs j).2 k) i).card : ℤ) ::
              (RecoveryStorage3SUM.Adaptive.part ((runs j).2 k) i).sort (· ≤ ·)) ++
          ((List.finRange X.KK).flatMap fun k => (List.finRange X.LL).flatMap fun i =>
            let ws := RecoveryStorage3SUM.FN.storedList (2 * (runs j).1) (X.cfg.T X.as.length) X.cfg.D
              (RecoveryStorage3SUM.Variant.gMap X.bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))
            (ws.length : ℤ) :: ws))) := by
    unfold QCtx.ws; rw [hst]; simp only [RecoveryStorage3SUM.Variant.storedWords, List.append_assoc]
    rfl
  constructor
  · unfold QCtx.W; rw [hws]; simp only [List.length_append, hlen]; simp
  · intro t ht
    rw [hws, List.getD_append _ _ _ _ (by simp [hlen]; omega), List.getD_append_right _ _ _ _ (by simp)]
    congr 1; simp

theorem z0_B (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (hMx : X.Mx < 2 ^ (X.w - 1)) (hw : 0 < X.w) (t : ℕ) (ht : t < X.n) :
    X.Z0.e (8 + t) = (Bsort X).getD t 0 ∧ |(Bsort X).getD t 0| ≤ X.Mx := by
  obtain ⟨hW, hg⟩ := ws_ok X Rl runs dr hst
  have hlen : (Bsort X).length = X.n := by
    unfold Bsort
    rw [Finset.length_sort, List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  have hmem : (Bsort X).getD t 0 ∈ X.bs := by
    have h1 : (Bsort X).getD t 0 ∈ Bsort X := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    unfold Bsort at h1; rw [Finset.mem_sort, List.mem_toFinset] at h1; exact h1
  have hb := X.hleg.bs_bounded _ hmem
  unfold PolyBounded at hb
  have hbM : |(Bsort X).getD t 0| ≤ X.Mx := by
    unfold QCtx.Mx; push_cast; exact hb
  refine ⟨?_, hbM⟩
  have hq := qm_cells hw X.ws X.mP X.hsto X.qi (7 + t) (by unfold QCtx.W at hW; omega)
  show (X.m0 ((8 + t : ℕ) : ℤ)).toInt = _
  have hc : ((8 + t : ℕ) : ℤ) = ((7 + t : ℕ) : ℤ) + 1 := by push_cast; ring
  unfold QCtx.m0
  rw [hc, hq, hg t ht]
  have h1 := abs_le.mp hbM
  apply toInt_iv' hw
  · have : (X.Mx : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast hMx
    linarith [h1.1]
  · have : (X.Mx : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast hMx
    linarith [h1.2]


/-! ## Inner loop -/

section inner
variable (X : QCtx) (Rl : List ℤ)

noncomputable def nxf (j : ℕ) : ℕ → ℕ := fun t => X.cell (X.gRun j) (3 * t + 2)

open Classical in
noncomputable def PP (c a : ℤ) : ℕ → Bool := fun t => decide (PairOK X Rl c a ((Bsort X).getD t 0))

def InInv (j : ℕ) (c a : ℤ) (BL : List ℕ) (Zb : ZS) (k : ℕ) (Z : ZS) : Prop :=
  Z.e = Zb.e ∧ Z.a = Zb.a ∧ (∀ y, ¬ IW y → Z.v y = Zb.v y) ∧
  Z.v vCNT = Zb.v vCNT + ((BL.take k).countP (PP X Rl c a) : ℤ) ∧
  llist Zb.e (nxf X j) (Z.v vH) (X.n + 1 - k) = BL.drop k

structure InBase (j : ℕ) (c a : ℤ) (BL : List ℕ) (Zb : ZS) : Prop where
  hB : ∀ t < X.n, Zb.e (8 + t) = (Bsort X).getD t 0
  hBb : ∀ t < X.n, |(Bsort X).getD t 0| ≤ (X.Mx : ℤ)
  hbit : BitOK X Rl Zb.e
  hBL : ∀ t ∈ BL, t < X.n
  hBLlen : BL.length ≤ X.n
  hA : Zb.v vA = a
  hBASE : Zb.v vBASE = (X.gb : ℤ) + X.gRun j
  hGB : Zb.v vGB = X.gb
  hUB : Zb.v vUB = X.ub
  hMX : Zb.v vMX = X.Mx
  hC : Zb.v vC = c
  ha : |a| ≤ (X.Mx : ℤ)
  hc : |c| ≤ (X.Mx : ℤ)
  hcell : ∀ k m, k < X.ub → m ≤ 6 * (X.Mx + X.Rp + X.n + 1) → X.cell k m < 2 ^ (X.w - 1)
  hbig : 8 * (X.Mx + X.Rp + X.n + X.KK * X.LL + 2) < 2 ^ (X.w - 1)
  hgb : 8 + X.n ≤ X.gb
  hj : X.gRun j < X.ub
  hw : 0 < X.w

theorem cell_int (k m : ℕ) : ((X.cell k m : ℕ) : ℤ) = X.gb + k + X.ub * m := by
  unfold QCtx.cell; push_cast; ring

theorem ib_step (j : ℕ) (c a : ℤ) (BL : List ℕ) (Zb : ZS) (hb : InBase X Rl j c a BL Zb) (k : ℕ)
    (hk : k < BL.length) (Z : ZS) (hI : InInv X Rl j c a BL Zb k Z) (hone : Z.v vONEI = 1) :
    zok X.w ib Z ∧ InInv X Rl j c a BL Zb (k + 1) (zsl ib Z) := by
  obtain ⟨he, ha, hv, hcnt, hll⟩ := hI
  have hkn : k < X.n := lt_of_lt_of_le hk hb.hBLlen
  have hdrop : BL.drop k = BL[k] :: BL.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hf : X.n + 1 - k = (X.n - k) + 1 := by omega
  rw [hf, hdrop] at hll
  simp only [llist] at hll
  split_ifs at hll with hh
  obtain ⟨hidx, hrest⟩ := List.cons.inj hll
  have hidxn : BL[k] < X.n := hb.hBL _ (List.getElem_mem hk)
  have hH : Z.v vH - 1 = ((BL[k] : ℕ) : ℤ) := by rw [← hidx]; omega
  have vA' : Z.v vA = a := by rw [hv vA (by unfold IW; decide)]; exact hb.hA
  have vB' : Z.v vBASE = (X.gb : ℤ) + X.gRun j := by
    rw [hv vBASE (by unfold IW; decide)]; exact hb.hBASE
  have vG' : Z.v vGB = X.gb := by rw [hv vGB (by unfold IW; decide)]; exact hb.hGB
  have vU' : Z.v vUB = X.ub := by rw [hv vUB (by unfold IW; decide)]; exact hb.hUB
  have vM' : Z.v vMX = X.Mx := by rw [hv vMX (by unfold IW; decide)]; exact hb.hMX
  have vC' : Z.v vC = c := by rw [hv vC (by unfold IW; decide)]; exact hb.hC
  set idx := BL[k] with hidx_def
  set b := (Bsort X).getD idx 0 with hb_def
  have hbM := hb.hBb idx hidxn
  have haM := hb.ha
  have hcM := hb.hc
  have hbval : Z.e (Z.v vH - Z.v vONEI + 8).toNat = b := by
    rw [hone, hH, he]
    have : ((idx : ℤ) + 8).toNat = 8 + idx := by omega
    rw [this]; exact hb.hB idx hidxn
  obtain ⟨ha1, ha2⟩ := abs_le.mp haM
  have hbM' : |b| ≤ (X.Mx : ℤ) := hbM
  obtain ⟨hb1, hb2⟩ := abs_le.mp hbM'
  obtain ⟨hc1, hc2⟩ := abs_le.mp hcM
  have hbig : (8 : ℤ) * (X.Mx + X.Rp + X.n + X.KK * X.LL + 2) < 2 ^ (X.w - 1) := by
    exact_mod_cast hb.hbig
  have hcl : ∀ k m, k < X.ub → m ≤ 6 * (X.Mx + X.Rp + X.n + 1) →
      ((X.cell k m : ℕ) : ℤ) < 2 ^ (X.w - 1) := fun k m h1 h2 => by
    exact_mod_cast hb.hcell k m h1 h2
  have hub0 : 5 ≤ X.ub := by unfold QCtx.ub; omega
  have hR0 : (0 : ℤ) ≤ X.Rp := by positivity
  have hn0 : (0 : ℤ) ≤ X.n := by positivity
  have hKL0 : (0 : ℤ) ≤ (X.KK : ℤ) * X.LL := by positivity
  -- addresses
  have m1 : ((a + X.Mx).toNat : ℤ) = a + X.Mx := Int.toNat_of_nonneg (by linarith)
  have m2 : ((b + X.Mx).toNat : ℤ) = b + X.Mx := Int.toNat_of_nonneg (by linarith)
  have m3 : ((a + b + 2 * X.Mx).toNat : ℤ) = a + b + 2 * X.Mx := Int.toNat_of_nonneg (by linarith)
  have hA1 : (Z.v vA + Z.v vMX) * Z.v vUB + Z.v vGB + 1 = ((X.cell 1 (a + X.Mx).toNat : ℕ) : ℤ) := by
    rw [cell_int, m1, vA', vM', vU', vG']; push_cast; ring
  have hA2 : (b + Z.v vMX) * Z.v vUB + Z.v vGB + 2 = ((X.cell 2 (b + X.Mx).toNat : ℕ) : ℤ) := by
    rw [cell_int, m2, vM', vU', vG']; push_cast; ring
  have hA3 : (Z.v vA + b + Z.v vMX + Z.v vMX) * Z.v vUB + Z.v vGB =
      ((X.cell 0 (a + b + 2 * X.Mx).toNat : ℕ) : ℤ) := by
    rw [cell_int, m3, vA', vM', vU', vG']; push_cast; ring
  have hA4 : ((Z.v vH - Z.v vONEI) * 3 + 2) * Z.v vUB + Z.v vBASE =
      ((nxf X j idx : ℕ) : ℤ) := by
    unfold nxf; rw [cell_int, hone, hH, vU', vB']; push_cast; ring
  have k1 : (a + X.Mx).toNat ≤ 2 * X.Mx := by rw [Int.toNat_le]; push_cast; linarith
  have k2 : (b + X.Mx).toNat ≤ 2 * X.Mx := by rw [Int.toNat_le]; push_cast; linarith
  have k3 : (a + b + 2 * X.Mx).toNat ≤ 4 * X.Mx := by rw [Int.toNat_le]; push_cast; linarith
  have hc1b : X.cell 1 (a + X.Mx).toNat < 2 ^ (X.w - 1) := hb.hcell _ _ (by omega) (by omega)
  have hc2b : X.cell 2 (b + X.Mx).toNat < 2 ^ (X.w - 1) := hb.hcell _ _ (by omega) (by omega)
  have hc3b : X.cell 0 (a + b + 2 * X.Mx).toNat < 2 ^ (X.w - 1) := hb.hcell _ _ (by omega)
    (by omega)
  have hc4b : nxf X j idx < 2 ^ (X.w - 1) := hb.hcell _ _ hb.hj (by omega)
  have hgbw : X.gb < 2 ^ (X.w - 1) := lt_of_le_of_lt (by unfold QCtx.cell; omega)
    (hb.hcell 0 0 (by omega) (by omega))
  -- bit values
  have hX1 : Z.e (X.cell 1 (a + X.Mx).toNat) = if a ∈ X.as'.toFinset then 1 else 0 := by
    rw [he]; exact hb.hbit.2.1 a haM
  have hX2 : Z.e (X.cell 2 (b + X.Mx).toNat) = if b ∈ X.bs'.toFinset then 1 else 0 := by
    rw [he]; exact hb.hbit.2.2 b hbM
  have hX3 : Z.e (X.cell 0 (a + b + 2 * X.Mx).toNat) =
      if a + b ∈ markedSet Rl.toFinset X.bs.toFinset then 1 else 0 := by
    rw [he]; exact hb.hbit.1 (a + b) (by rw [abs_le]; constructor <;> linarith)
  -- run the pieces
  obtain ⟨z1, z2, z3, z4, z5⟩ := ib1_v Z
  rw [hbval] at z4 z5
  set Z1 := zsl ib1 Z with hZ1
  have f1 : ∀ y : Fin NV, ib1.wv y = false → Z1.v y = Z.v y := fun y hy => zsl_v_frame ib1 y hy Z
  have hZ1e : Z1.e = Z.e := zsl_e_frame _ (by decide) _
  set Z2 := zsl ib2 Z1 with hZ2
  have f2 : ∀ y : Fin NV, ib2.wv y = false → Z2.v y = Z1.v y := fun y hy => zsl_v_frame ib2 y hy Z1
  have hZ2e : Z2.e = Z1.e := zsl_e_frame _ (by decide) _
  have nz := ib2_v Z1
  rw [f1 vA (by decide), f1 vC (by decide), z2, hbval, vA', vC'] at nz
  obtain ⟨y1, y2⟩ := ib3_v Z2
  have hZ3 : zsl ib Z = zsl ib3 Z2 := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hgb8 : ((idx : ℕ) : ℤ) + 8 < 2 ^ (X.w - 1) := by
      have h1 : idx + 8 < X.gb := by have := hb.hgb; omega
      have h2 : ((idx + 8 : ℕ) : ℤ) < ((2 ^ (X.w - 1) : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at h2; exact h2
    refine ib1_zok X.w Z (by rw [hone, hH]; positivity) (by rw [hone, hH]; exact hgb8)
      (by rw [hA1]; exact Int.natCast_nonneg _) (by rw [hA1]; exact_mod_cast hc1b) ?_ ?_ ?_ ?_
    · rw [hbval, hA2]; exact Int.natCast_nonneg _
    · rw [hbval, hA2]; exact_mod_cast hc2b
    · rw [hbval, hA3]; exact Int.natCast_nonneg _
    · rw [hbval, hA3]; exact_mod_cast hc3b
  · refine ib2_zok X.w hb.hw Z1 ?_ ?_ <;>
      rw [f1 vA (by decide), f1 vC (by decide), z2, hbval, vA', vC'] <;> linarith
  · refine ib3_zok X.w Z2 ?_ ?_ <;>
      rw [f2 vIDX (by decide), f2 vUB (by decide), f2 vBASE (by decide), f1 vUB (by decide),
        f1 vBASE (by decide), z1, hA4]
    · exact Int.natCast_nonneg _
    · exact_mod_cast hc4b
  · refine ⟨?_, ?_, fun y hy => ?_, ?_, ?_⟩
    · rw [ib_e, he]
    · rw [ib_a, ha]
    · rw [ib_frame Z y hy, hv y hy]
    · have hind : ((1 : ℤ) - (if a + b ∈ markedSet Rl.toFinset X.bs.toFinset then 1 else 0)) *
          (if a ∈ X.as'.toFinset then 1 else 0) * (if b ∈ X.bs'.toFinset then 1 else 0) *
          (if a + b = c then 0 else 1) = ((if PP X Rl c a idx = true then 1 else 0 : ℕ) : ℤ) := by
        simp only [PP, PairOK, ← hb_def]
        by_cases e1 : a ∈ X.as'.toFinset <;> by_cases e2 : b ∈ X.bs'.toFinset <;>
          by_cases e3 : a + b ∈ markedSet Rl.toFinset X.bs.toFinset <;> by_cases e4 : a + b = c <;>
          simp [e1, e2, e3, e4]
      rw [hZ3, y1, f2 vCNT (by decide), f1 vCNT (by decide), hcnt, f2 vX1 (by decide),
        f2 vX2 (by decide), f2 vX3 (by decide), nz, z3, z4, z5, hA1, hA2, hA3]
      simp only [Int.toNat_natCast]
      rw [hX1, hX2, hX3, hind, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
        List.countP_append, List.countP_singleton]
      push_cast; ring
    · rw [hZ3, y2, f2 vIDX (by decide), f2 vUB (by decide), f2 vBASE (by decide),
        f1 vUB (by decide), f1 vBASE (by decide), z1, hA4, Int.toNat_natCast, hZ2e, hZ1e, he]
      rw [Nat.add_sub_add_right]
      rw [hidx] at hrest
      exact hrest

theorem inner_runs (E : Env) (j : ℕ) (c a : ℤ) (BL : List ℕ) (Zb : ZS)
    (hb : InBase X Rl j c a BL Zb) (lim : ℕ) (hlim : lim ≤ BL.length) (hLIM : Zb.v vLIM = lim)
    (hH : llist Zb.e (nxf X j) (Zb.v vH) (X.n + 1) = BL) :
    ZRuns E X.w (forLoop vS vLIM vSC vONEI ib) Zb (lim * (zcost ib + 7) + 12)
      (InInv X Rl j c a BL Zb lim) := by
  have hN : (lim : ℤ) < 2 ^ (X.w - 1) := by
    have h1 := hb.hbig
    have h2 := hb.hBLlen
    have : lim < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  refine (zfor (E := E) vS vLIM vSC vONEI (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ib lim (zcost ib) hN (InInv X Rl j c a BL Zb) ?_ ?_ Zb ?_ hLIM).mono
    le_rfl (fun Z' h => h.1)
  · rintro k Z x u hx ⟨he, ha, hv, hcnt, hll⟩
    have hx' : IW x := by rcases hx with rfl | rfl | rfl <;> unfold IW <;> decide
    have h36 : vCNT ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
    have h49 : vH ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨he, ha, fun y hy => ?_, ?_, ?_⟩
    · rw [ZS.setv_v, if_neg (show ¬ y = x from fun e => hy (by rw [e]; exact hx'))]; exact hv y hy
    · rw [ZS.setv_v, if_neg h36]; exact hcnt
    · rw [ZS.setv_v, if_neg h49]; exact hll
  · intro k hk Z hI _ hone _
    obtain ⟨hzok, hI'⟩ := ib_step X Rl j c a BL Zb hb k (by omega) Z hI hone
    exact zsl_runs ib Z hzok ⟨hI', zsl_v_frame ib vS (by decide) Z,
      zsl_v_frame ib vLIM (by decide) Z, zsl_v_frame ib vONEI (by decide) Z⟩
  · exact ⟨rfl, rfl, fun _ _ => rfl, by simp, by simpa using hH⟩

end inner

/-! ## Outer loop -/

def OK3 (y : Fin NV) : Prop := y = vT ∨ y = vO1 ∨ y = vBASE ∨ y = vCNT ∨ ¬ OW y

theorem ob123_fr (Z : ZS) (y : Fin NV) (hy : OK3 y) :
    (zsl ob3 (zsl ob2 (zsl ob1 Z))).v y = Z.v y := by
  have w1 : ob1.wv y = false := by revert hy; revert y; unfold OK3 OW; decide
  have w2 : ob2.wv y = false := by revert hy; revert y; unfold OK3 OW; decide
  have w3 : ob3.wv y = false := by revert hy; revert y; unfold OK3 OW; decide
  rw [zsl_v_frame ob3 y w3, zsl_v_frame ob2 y w2, zsl_v_frame ob1 y w1]

section outer
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

structure OutBase (j : Fin X.JJ) (p : ℕ) (c : ℤ) (r : ℕ) (D : Finset ℤ) (l : List ℤ)
    (Zt : ZS) : Prop where
  hp0 : 0 < p
  hp1 : p < 2 * X.Rp
  hpj : p = (runs j).1
  hrp : r < p
  hnd : l.Nodup
  hlD : l.toFinset = D
  hlen : l.length ≤ X.KK * X.LL
  hDISC : ∀ t < l.length, Zt.a aDISC t = l.getD t 0
  hND : Zt.v vND = l.length
  hR : Zt.v vR = r
  hP : Zt.v vP = p
  hC : Zt.v vC = c
  hAS : Zt.v vAS = aStar X D p r
  hMS : Zt.v vMS = mStar X D p r
  hGB : Zt.v vGB = X.gb
  hUB : Zt.v vUB = X.ub
  hMX : Zt.v vMX = X.Mx
  hB : ∀ t < X.n, Zt.e (8 + t) = (Bsort X).getD t 0
  hBb : ∀ t < X.n, |(Bsort X).getD t 0| ≤ (X.Mx : ℤ)
  hbit : BitOK X Rl Zt.e
  hBk : Bk X runs j Zt.e
  hDabs : ∀ a ∈ D, |a| ≤ (X.Mx : ℤ)
  hc : |c| ≤ (X.Mx : ℤ)
  hcell : ∀ k m, k < X.ub → m ≤ 6 * (X.Mx + X.Rp + X.n + 1) → X.cell k m < 2 ^ (X.w - 1)
  hbig : 8 * (X.Mx + X.Rp + X.n + X.KK * X.LL + 2) < 2 ^ (X.w - 1)
  hWin : ∀ k, k ≤ X.KK * X.LL → Win X.w k
  hgb : 8 + X.n ≤ X.gb
  hj : X.gRun j < X.ub
  hw : 0 < X.w
  hcard : X.bs.toFinset.card = X.n

noncomputable def Fa (p : ℕ) (c : ℤ) (r : ℕ) (D : Finset ℤ) (a : ℤ) : ℕ :=
  ((bucketIdx X p (residue p ((r : ℤ) - a))).take (limA X D p r a)).countP (PP X Rl c a)

def C1 : ℕ := zcost ob1 + zcost ob2 + zcost ob3 + zcost obInc + 17

noncomputable def Fc (p r : ℕ) (D : Finset ℤ) (a : ℤ) : ℕ := C1 + limA X D p r a * (zcost ib + 7)

def OutInv (j : Fin X.JJ) (p : ℕ) (c : ℤ) (r : ℕ) (D : Finset ℤ) (l : List ℤ) (Zt Z : ZS) :
    Prop :=
  Z.e = Zt.e ∧ Z.a = Zt.a ∧ (∀ y, ¬ OW y → Z.v y = Zt.v y) ∧
  Z.v vBASE = (X.gb : ℤ) + X.gRun j ∧ Z.v vO1 = 1 ∧
  ∃ t : ℕ, t ≤ l.length ∧ Z.v vT = t ∧ Z.v vTC = (t : ℤ) - l.length ∧
    Z.v vCNT = (((l.take t).map (Fa X Rl p c r D)).sum : ℤ)

noncomputable def mu (p r : ℕ) (D : Finset ℤ) (l : List ℤ) (Z : ZS) : ℕ :=
  ((l.drop (Z.v vT).toNat).map (Fc X p r D)).sum

theorem ob123_spec (j : Fin X.JJ) (p : ℕ) (c : ℤ) (r : ℕ) (D : Finset ℤ) (l : List ℤ) (Zt : ZS)
    (hb : OutBase X Rl runs j p c r D l Zt) (Z : ZS) (hI : OutInv X Rl j p c r D l Zt Z)
    (t : ℕ) (htlt : t < l.length) (hT : Z.v vT = t) :
    zok X.w ob1 Z ∧ zok X.w ob2 (zsl ob1 Z) ∧ zok X.w ob3 (zsl ob2 (zsl ob1 Z)) ∧
    InBase X Rl j c (l.getD t 0) (bucketIdx X p (residue p ((r : ℤ) - l.getD t 0)))
      (zsl ob3 (zsl ob2 (zsl ob1 Z))) ∧
    (zsl ob3 (zsl ob2 (zsl ob1 Z))).v vLIM = limA X D p r (l.getD t 0) ∧
    llist (zsl ob3 (zsl ob2 (zsl ob1 Z))).e (nxf X j) ((zsl ob3 (zsl ob2 (zsl ob1 Z))).v vH)
      (X.n + 1) = bucketIdx X p (residue p ((r : ℤ) - l.getD t 0)) := by
  obtain ⟨he, ha, hv, hBASE, -, -⟩ := hI
  have zR : Z.v vR = r := by rw [hv vR (by unfold OW; decide)]; exact hb.hR
  have zP : Z.v vP = p := by rw [hv vP (by unfold OW; decide)]; exact hb.hP
  have zAS : Z.v vAS = aStar X D p r := by rw [hv vAS (by unfold OW; decide)]; exact hb.hAS
  have zMS : Z.v vMS = mStar X D p r := by rw [hv vMS (by unfold OW; decide)]; exact hb.hMS
  have zUB : Z.v vUB = X.ub := by rw [hv vUB (by unfold OW; decide)]; exact hb.hUB
  set a := l.getD t 0 with ha_def
  have haD : a ∈ D := by
    rw [← hb.hlD, List.mem_toFinset, ha_def, List.getD_eq_getElem _ _ htlt]
    exact List.getElem_mem _
  have haM := hb.hDabs a haD
  obtain ⟨ha1, ha2⟩ := abs_le.mp haM
  have hASM := aStar_abs X D p r hb.hDabs
  obtain ⟨hs1, hs2⟩ := abs_le.mp hASM
  have hbig : (8 : ℤ) * (X.Mx + X.Rp + X.n + X.KK * X.LL + 2) < 2 ^ (X.w - 1) := by
    exact_mod_cast hb.hbig
  have hn0 : (0 : ℤ) ≤ X.n := by positivity
  have hKL0 : (0 : ℤ) ≤ (X.KK : ℤ) * X.LL := by positivity
  have hM0 : (0 : ℤ) ≤ X.Mx := by positivity
  have hp1 : (p : ℤ) < 2 * X.Rp := by exact_mod_cast hb.hp1
  have hrp : (r : ℤ) < p := by exact_mod_cast hb.hrp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hb.hp0
  have htKL : (t : ℤ) ≤ (X.KK : ℤ) * X.LL := by
    have := hb.hlen; exact_mod_cast (by omega : t ≤ X.KK * X.LL)
  -- ob1
  obtain ⟨u1, u2⟩ := ob1_v Z
  rw [hT, Int.toNat_natCast, ha, hb.hDISC t htlt, ← ha_def] at u1 u2
  rw [zR] at u2
  have hz1 : zok X.w ob1 Z := ob1_zok X.w Z (by rw [hT]; positivity) (by rw [hT]; linarith)
    (by rw [hT, Int.toNat_natCast]; exact hb.hWin t (by have := hb.hlen; omega))
  -- ob2
  have f1P : (zsl ob1 Z).v vP = p := by rw [zsl_v_frame ob1 vP (by decide), zP]
  have hz2 : zok X.w ob2 (zsl ob1 Z) := ob2_zok X.w hb.hw _ (by rw [u2]; linarith)
    (by rw [u2]; linarith) (by rw [f1P]; exact hp0) (by rw [f1P]; linarith)
  have e2 := ob2_eq (zsl ob1 Z) (by rw [f1P]; exact hp0)
  set ρ := residue p ((r : ℤ) - a) with hρ_def
  have hρ : ((ρ : ℕ) : ℤ) = ((r : ℤ) - a) % p := by
    rw [hρ_def, residue, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hρp : ρ < p := by
    have := Int.emod_lt_of_pos ((r : ℤ) - a) hp0
    have h2 : ((ρ : ℕ) : ℤ) < p := by rw [hρ]; exact this
    exact_mod_cast h2
  obtain ⟨Z2, hZ2⟩ : ∃ Z2, Z2 = zsl ob2 (zsl ob1 Z) := ⟨_, rfl⟩
  rw [← hZ2] at e2 ⊢
  have z2RHO : Z2.v vRHO = ρ := by rw [e2]; simp +decide [u2, f1P, hρ]
  have z2A : Z2.v vA = a := by rw [e2]; simp +decide [u1]
  have z2 : ∀ y : Fin NV, OK3 y → Z2.v y = Z.v y := by
    intro y hy
    have w1 : ob1.wv y = false := by revert hy; revert y; unfold OK3 OW; decide
    have w2 : ob2.wv y = false := by revert hy; revert y; unfold OK3 OW; decide
    rw [hZ2, zsl_v_frame ob2 y w2, zsl_v_frame ob1 y w1]
  have z2e : Z2.e = Zt.e := by
    rw [hZ2, zsl_e_frame ob2 (by decide), zsl_e_frame ob1 (by decide), he]
  have z2UB : Z2.v vUB = X.ub := by rw [z2 vUB (by unfold OK3 OW; decide), zUB]
  have z2BASE : Z2.v vBASE = (X.gb : ℤ) + X.gRun j := by
    rw [z2 vBASE (by unfold OK3 OW; decide), hBASE]
  have z2AS : Z2.v vAS = aStar X D p r := by rw [z2 vAS (by unfold OK3 OW; decide), zAS]
  have z2MS : Z2.v vMS = mStar X D p r := by rw [z2 vMS (by unfold OK3 OW; decide), zMS]
  -- ob3
  have hub5 : 5 ≤ X.ub := by unfold QCtx.ub; omega
  have hjub := hb.hj
  have hcH : X.cell (X.gRun j) (3 * ρ) < 2 ^ (X.w - 1) := hb.hcell _ _ hjub (by
    have := hb.hp1; omega)
  have hcC : X.cell (X.gRun j) (3 * ρ + 1) < 2 ^ (X.w - 1) := hb.hcell _ _ hjub (by
    have := hb.hp1; omega)
  have hAH : Z2.v vRHO * 3 * Z2.v vUB + Z2.v vBASE = ((X.cell (X.gRun j) (3 * ρ) : ℕ) : ℤ) := by
    rw [z2RHO, z2UB, z2BASE, cell_int]; push_cast; ring
  have hAC : Z2.v vRHO * 3 * Z2.v vUB + Z2.v vBASE + Z2.v vUB =
      ((X.cell (X.gRun j) (3 * ρ + 1) : ℕ) : ℤ) := by
    rw [z2RHO, z2UB, z2BASE, cell_int]; push_cast; ring
  have hz3 : zok X.w ob3 Z2 := ob3_zok X.w hb.hw Z2 (by rw [hAH]; exact Int.natCast_nonneg _)
    (by rw [hAC]; exact_mod_cast hcC) (by rw [z2UB]; positivity)
    (by rw [z2A, z2AS]; linarith) (by rw [z2A, z2AS]; linarith)
  obtain ⟨v1, v2⟩ := ob3_v Z2
  rw [hAH, Int.toNat_natCast, z2e] at v1
  rw [hAC, Int.toNat_natCast, z2e, z2A, z2AS, z2MS] at v2
  have hBk := hb.hBk j.2 ρ (by rw [Fin.eta, ← hb.hpj]; exact hρp)
  simp only [Fin.eta, ← hb.hpj] at hBk
  obtain ⟨hk1, hk2⟩ := hBk
  have z3e : (zsl ob3 Z2).e = Zt.e := by rw [zsl_e_frame ob3 (by decide), z2e]
  have z3 : ∀ y : Fin NV, OK3 y → (zsl ob3 Z2).v y = Z.v y := fun y hy => by
    rw [hZ2]; exact ob123_fr Z y hy
  refine ⟨hz1, hz2, hz3, ?_, ?_, ?_⟩
  · refine ⟨fun t ht => by rw [z3e]; exact hb.hB t ht, hb.hBb, by rw [z3e]; exact hb.hbit,
      fun u hu => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haM, hb.hc, hb.hcell, hb.hbig, hb.hgb, hjub, hb.hw⟩
    · unfold bucketIdx at hu
      have := (List.mem_filter.mp hu).1
      rw [List.mem_range, hb.hcard] at this; exact this
    · unfold bucketIdx
      exact (List.length_filter_le _ _).trans (by rw [List.length_range, hb.hcard])
    · rw [zsl_v_frame ob3 vA (by decide)]; exact z2A
    · rw [z3 vBASE (by unfold OK3 OW; decide)]; exact hBASE
    · rw [z3 vGB (by unfold OK3 OW; decide), hv vGB (by unfold OW; decide)]; exact hb.hGB
    · rw [z3 vUB (by unfold OK3 OW; decide)]; exact zUB
    · rw [z3 vMX (by unfold OK3 OW; decide), hv vMX (by unfold OW; decide)]; exact hb.hMX
    · rw [z3 vC (by unfold OK3 OW; decide), hv vC (by unfold OW; decide)]; exact hb.hC
  · rw [v2, hk2]
    unfold limA cntA
    push_cast
    split_ifs with c1 c2 c3 c4 c5 c6 <;> first
      | rfl
      | (exfalso; linarith)
      | (exfalso; apply ‹¬a = _›; linarith)
  · rw [z3e, v1, ← hb.hcard]; exact hk1

theorem ob_step (E : Env) (j : Fin X.JJ) (p : ℕ) (c : ℤ) (r : ℕ) (D : Finset ℤ) (l : List ℤ)
    (Zt : ZS) (hb : OutBase X Rl runs j p c r D l Zt) (Z : ZS)
    (hI : OutInv X Rl j p c r D l Zt Z) (hlt : Z.v vTC < 0) :
    ∃ k, ZRuns E X.w ob Z k (fun Z' => OutInv X Rl j p c r D l Zt Z' ∧
      mu X p r D l Z' + k + 5 ≤ mu X p r D l Z) := by
  have hI' := hI
  obtain ⟨he, ha, hv, hBASE, hO1, t, htl, hT, hTC, hCNT⟩ := hI'
  have htlt : t < l.length := by rw [hTC] at hlt; omega
  obtain ⟨hz1, hz2, hz3, hIB, hLIM, hH⟩ := ob123_spec X Rl runs j p c r D l Zt hb Z hI t htlt hT
  have hat : l[t] = l.getD t 0 := (List.getD_eq_getElem _ _ htlt).symm
  have haD : l.getD t 0 ∈ D := by
    rw [← hb.hlD, List.mem_toFinset, ← hat]; exact List.getElem_mem _
  have hlimBL := limA_le X D p r hb.hDabs _ haD
  refine ⟨zcost ob1 + (zcost ob2 + (zcost ob3 + ((limA X D p r (l.getD t 0) * (zcost ib + 7) + 12) +
    (zcost obInc + zcost HS.skip)))), ?_⟩
  refine ZRuns.seq (zsl_runs ob1 Z hz1 (P := fun Z' => Z' = zsl ob1 Z) rfl) (fun Z1 hZ1 => ?_)
  subst hZ1
  refine ZRuns.seq (zsl_runs ob2 _ hz2 (P := fun Z' => Z' = zsl ob2 (zsl ob1 Z)) rfl)
    (fun Z2 hZ2 => ?_)
  subst hZ2
  refine ZRuns.seq (zsl_runs ob3 _ hz3 (P := fun Z' => Z' = zsl ob3 (zsl ob2 (zsl ob1 Z))) rfl)
    (fun Z3 hZ3 => ?_)
  subst hZ3
  refine ZRuns.seq (inner_runs X Rl E j c _ _ _ hIB _ hlimBL hLIM hH) (fun Z4 hZ4 => ?_)
  obtain ⟨e4, a4, v4, c4, -⟩ := hZ4
  have hzinc : zok X.w (.seq obInc .skip) Z4 := ⟨by simp +decide [obInc, seqs, zok], trivial⟩
  refine zsl_runs (.seq obInc .skip) Z4 hzinc ?_
  show OutInv X Rl j p c r D l Zt (zsl obInc Z4) ∧ mu X p r D l (zsl obInc Z4) + _ + 5 ≤
    mu X p r D l Z
  obtain ⟨i1, i2⟩ := obInc_v Z4
  have g : ∀ y, OK3 y → ¬ IW y → Z4.v y = Z.v y := fun y h1 h2 => by
    rw [v4 y h2, ob123_fr Z y h1]
  have z4T : Z4.v vT = t := by rw [g vT (by unfold OK3 OW; decide) (by unfold IW; decide), hT]
  have z4O1 : Z4.v vO1 = 1 := by
    rw [g vO1 (by unfold OK3 OW; decide) (by unfold IW; decide), hO1]
  have z4ND : Z4.v vND = l.length := by
    rw [g vND (by unfold OK3 OW; decide) (by unfold IW; decide), hv vND (by unfold OW; decide),
      hb.hND]
  have z4BASE : Z4.v vBASE = (X.gb : ℤ) + X.gRun j := by
    rw [g vBASE (by unfold OK3 OW; decide) (by unfold IW; decide), hBASE]
  have hdrop : l.drop t = l.getD t 0 :: l.drop (t + 1) := by
    rw [← hat]; exact List.drop_eq_getElem_cons htlt
  refine ⟨⟨?_, ?_, fun y hy => ?_, ?_, ?_, t + 1, by omega, ?_, ?_, ?_⟩, ?_⟩
  · rw [obInc_e, e4, ob123_e, he]
  · rw [obInc_a, a4, ob123_a, ha]
  · rw [obInc_frame Z4 y hy, v4 y (fun h => hy (IW_OW y h)),
      ob123_fr Z y (Or.inr (Or.inr (Or.inr (Or.inr hy)))), hv y hy]
  · rw [zsl_v_frame obInc vBASE (by decide), z4BASE]
  · rw [zsl_v_frame obInc vO1 (by decide), z4O1]
  · rw [i1, z4T, z4O1]; push_cast; ring
  · rw [i2, z4T, z4O1, z4ND]; push_cast; ring
  · rw [zsl_v_frame obInc vCNT (by decide), c4, ob123_fr Z vCNT (by unfold OK3 OW; decide), hCNT,
      List.take_add_one, List.getElem?_eq_getElem htlt, Option.toList_some, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, hat]
    unfold Fa; push_cast; ring
  · unfold mu
    rw [i1, z4T, z4O1, hT, Int.toNat_natCast, hdrop]
    have h1 : ((t : ℤ) + 1).toNat = t + 1 := by omega
    rw [h1, List.map_cons, List.sum_cons]
    unfold Fc C1
    have : zcost HS.skip = 0 := rfl
    rw [this]
    generalize limA X D p r (l.getD t 0) * (zcost ib + 7) = M
    omega

end outer

/-! ## Main -/

section main
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem varsOK_fr' (g : ℕ) {Z Z' : ZS} (h : VarsOK X Rl g Z)
    (hv : ∀ y : Fin NV, ¬ OW y → Z'.v y = Z.v y) : VarsOK X Rl g Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨by rw [hv vN (by unfold OW; decide)]; exact h1, by rw [hv vW (by unfold OW; decide)]; exact h2,
    by rw [hv vQB (by unfold OW; decide)]; exact h3, by rw [hv vNA (by unfold OW; decide)]; exact h4,
    by rw [hv vNB (by unfold OW; decide)]; exact h5, by rw [hv vNC (by unfold OW; decide)]; exact h6,
    by rw [hv vJJ (by unfold OW; decide)]; exact h7, by rw [hv vKK (by unfold OW; decide)]; exact h8,
    by rw [hv vLL (by unfold OW; decide)]; exact h9, by rw [hv vTT (by unfold OW; decide)]; exact h10,
    by rw [hv vSS (by unfold OW; decide)]; exact h11, by rw [hv vMX (by unfold OW; decide)]; exact h12,
    by rw [hv vGB (by unfold OW; decide)]; exact h13, by rw [hv vUB (by unfold OW; decide)]; exact h14,
    by rw [hv vGK (by unfold OW; decide)]; exact h15⟩

theorem tcom_fr' (j : Fin X.JJ) (i : ℕ) {Z Z' : ZS} (h : TCom X Rl runs dr j i Z)
    (he : Z'.e = Z.e) (ha : Z'.a = Z.a) (hv : ∀ y : Fin NV, ¬ OW y → Z'.v y = Z.v y) :
    TCom X Rl runs dr j i Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  refine ⟨by rw [he]; exact h1, by rw [ha]; exact h2, by rw [hv vJ (by unfold OW; decide)]; exact h3,
    by rw [hv vONE (by unfold OW; decide)]; exact h4, by rw [he]; exact h5, by rw [he]; exact h6,
    by rw [hv vI (by unfold OW; decide)]; exact h7, by rw [hv vONE2 (by unfold OW; decide)]; exact h8,
    by rw [he]; exact h9, by rw [hv vC (by unfold OW; decide)]; exact h10,
    by rw [hv vP (by unfold OW; decide)]; exact h11, by rw [hv vR (by unfold OW; decide)]; exact h12,
    by rw [hv vGW (by unfold OW; decide)]; exact h13, by rw [hv vMW (by unfold OW; decide)]; exact h14,
    by rw [hv vKL (by unfold OW; decide)]; exact h15⟩

theorem main3 (S : QSt) (hS : S.OK) (hXS : X.S = S) (E : Env) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (Z : ZS) (h : ThInv X Rl runs dr j i Z) :
    ZRuns E X.w t3HS Z (zcost pre3 + (C1 * (X.KK * X.LL) + (zcost ib + 7) * X.LL + 5))
      (CntInv X Rl runs dr j i) := by
  obtain ⟨hcell, hbig, hWin, hw8⟩ := bnds3 X (hXS ▸ hS)
  have hp := p_mem X Rl runs dr hst j
  obtain ⟨hV, hM, hDL, hT, hAS, hMS⟩ := h
  obtain ⟨l, hnd, hlD, hND, hDISC⟩ := hDL
  have hT' := hT
  obtain ⟨-, -, t3, -, t5, -, -, -, t9, t10, t11, t12, -, -, t15⟩ := hT'
  have hV' := hV
  obtain ⟨-, -, -, -, -, v6, -, -, -, -, -, v12, v13, v14, -⟩ := hV'
  have hw : 0 < X.w := by omega
  have hMx : X.Mx < 2 ^ (X.w - 1) := by omega
  have hcard : X.bs.toFinset.card = X.n := by
    rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  obtain ⟨hW7, -⟩ := ws_ok X Rl runs dr hst
  have hgb : 8 + X.n ≤ X.gb := by unfold QCtx.gb; omega
  have hcmem : X.cs.getD i 0 ∈ X.cs := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have hc : |X.cs.getD i 0| ≤ (X.Mx : ℤ) := by
    have := X.hq.cs_bounded _ hcmem
    unfold PolyBounded at this; unfold QCtx.Mx; push_cast; exact this
  have hp0 : 0 < (runs j).1 := hp.1.pos
  have hrp : residue (runs j).1 (X.cs.getD i 0) < (runs j).1 := by
    have h0 : (0 : ℤ) < (runs j).1 := by exact_mod_cast hp0
    have := Int.emod_lt_of_pos (X.cs.getD i 0) h0
    have := Int.emod_nonneg (X.cs.getD i 0) h0.ne'
    simp only [residue]; omega
  have hDabs : ∀ a ∈ discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) (X.KK * X.LL),
      |a| ≤ (X.Mx : ℤ) := fun a ha => abs_le_Mx X a (mem_discK_as X Rl runs dr j _ _ a ha)
  have hlen : l.length ≤ X.KK * X.LL := by
    rw [← List.toFinset_card_of_nodup hnd, hlD]; exact card_discK_le X Rl runs dr j _ _
  have hjub : X.gRun j < X.ub := by
    unfold QCtx.gRun QCtx.ub
    have : (j : ℕ) * (2 + X.cs.length * X.KK * X.LL) ≤ X.JJ * (2 + X.cs.length * X.KK * X.LL) :=
      Nat.mul_le_mul_right _ j.2.le
    omega
  have hb : OutBase X Rl runs j (runs j).1 (X.cs.getD i 0) (residue (runs j).1 (X.cs.getD i 0))
      (discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) (X.KK * X.LL)) l Z :=
    { hp0 := hp0, hp1 := hp.2.2, hpj := rfl, hrp := hrp, hnd := hnd, hlD := hlD, hlen := hlen,
      hDISC := hDISC, hND := hND, hR := t12, hP := t11, hC := t10, hAS := hAS, hMS := hMS,
      hGB := v13, hUB := v14, hMX := v12,
      hB := fun t ht => by
        rw [hM.1 (8 + t) (by omega) (by omega)]; exact (z0_B X Rl runs dr hst hMx hw t ht).1,
      hBb := fun t ht => (z0_B X Rl runs dr hst hMx hw t ht).2,
      hbit := t9, hBk := t5, hDabs := hDabs, hc := hc, hcell := hcell, hbig := hbig,
      hWin := hWin, hgb := hgb, hj := hjub, hw := hw, hcard := hcard }
  have hzpre : zok X.w pre3 Z := by simp +decide [pre3, seqs, zok]
  obtain ⟨q1, q2, q3, q4, q5⟩ := pre3_v Z
  have hI0 : OutInv X Rl j (runs j).1 (X.cs.getD i 0) (residue (runs j).1 (X.cs.getD i 0))
      (discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) (X.KK * X.LL)) l Z
      (zsl pre3 Z) := by
    refine ⟨pre3_e Z, pre3_a Z, fun y hy => pre3_frame Z y hy, ?_, q2, 0, by omega, by rw [q3]; simp,
      by rw [q4, hND]; simp, by rw [q1]; simp⟩
    rw [q5, t3, v6, t15, v13]; unfold QCtx.gRun; push_cast; ring
  have hbig' : (8 : ℤ) * (X.Mx + X.Rp + X.n + X.KK * X.LL + 2) < 2 ^ (X.w - 1) := by
    exact_mod_cast hbig
  have hlenZ : (l.length : ℤ) ≤ (X.KK : ℤ) * X.LL := by exact_mod_cast hlen
  have hW := zwhileA (E := E) (w := X.w) vTC ob (OutInv X Rl j (runs j).1 (X.cs.getD i 0)
      (residue (runs j).1 (X.cs.getD i 0))
      (discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) (X.KK * X.LL)) l Z)
    (mu X (runs j).1 (residue (runs j).1 (X.cs.getD i 0))
      (discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) (X.KK * X.LL)) l)
    (fun Z' hI' => by
      obtain ⟨-, -, -, -, -, t, ht, -, hTC, -⟩ := hI'
      rw [hTC]
      have : (0 : ℤ) ≤ X.Mx + X.Rp + X.n := by positivity
      apply toInt_iv' hw <;> push_cast <;> linarith)
    (fun Z' hI' hlt => ob_step X Rl runs E j _ _ _ _ l Z hb Z' hI' hlt) (zsl pre3 Z) hI0
  refine ZRuns.seq' (zsl_runs pre3 Z hzpre (P := fun Z' => Z' = zsl pre3 Z) rfl)
    (fun Z0 hZ0 => ?_) le_rfl
  subst hZ0
  refine hW.mono ?_ ?_
  · unfold mu
    rw [q3]
    simp only [Int.toNat_zero, List.drop_zero]
    rw [← List.sum_toFinset _ hnd, hlD]
    unfold Fc
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_mul]
    have h1 := card_discK_le X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) (X.KK * X.LL)
    have h2 := sum_limA_le X _ (runs j).1 (residue (runs j).1 (X.cs.getD i 0)) hDabs
    have h3 := Nat.mul_le_mul_right C1 h1
    have h4 := Nat.mul_le_mul_right (zcost ib + 7) h2
    rw [mul_comm C1, mul_comm (zcost ib + 7)]
    omega
  · rintro Z' ⟨⟨he, ha, hv, -, -, t, ht, -, hTC, hCNT⟩, hge⟩
    have htl : t = l.length := by rw [hTC] at hge; omega
    refine ⟨varsOK_fr' X Rl _ hV hv, by rw [he, ha]; exact hM, tcom_fr' X Rl runs dr j i hT he ha hv, ?_⟩
    rw [hCNT, htl, List.take_length, ← List.sum_toFinset _ hnd, hlD,
      ← RecoveryStorage3SUM.QR.tcount X Rl runs dr hst j (X.cs.getD i 0)]
    rfl

theorem cost_le (X : QCtx) :
    zcost pre3 + (C1 * (X.KK * X.LL) + (zcost ib + 7) * X.LL + 5) ≤
      (zcost pre3 + C1 + (zcost ib + 7) + 5) * shTgt X := by
  have h1 : 1 ≤ shTgt X := by unfold shTgt; omega
  have h2 : X.KK * X.LL ≤ shTgt X := by
    unfold shTgt
    have : X.KK * X.LL ≤ X.KK * X.LL * (fnSteps X + X.lgn + X.kp * X.lgn + Nat.log 2 X.H + 4) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h3 : X.LL ≤ shTgt X := by unfold shTgt; omega
  have e1 := Nat.mul_le_mul_left (zcost pre3) h1
  have e2 := Nat.mul_le_mul_left C1 h2
  have e3 := Nat.mul_le_mul_left (zcost ib + 7) h3
  have e4 := Nat.mul_le_mul_left 5 h1
  have ex : (zcost pre3 + C1 + (zcost ib + 7) + 5) * shTgt X = zcost pre3 * shTgt X +
      C1 * shTgt X + (zcost ib + 7) * shTgt X + 5 * shTgt X := by ring
  rw [ex]
  simp only [mul_one] at e1 e4
  omega

end main

end RS3_QT_t3

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ Z : ZS,
      ThInv X Rl runs dr j i Z →
      ZRuns E X.w ph Z (k₀ * shTgt X) (CntInv X Rl runs dr j i) :=
  ⟨RS3_QT_t3.t3HS, RS3_QT_t3.t3HS_free.1, RS3_QT_t3.t3HS_free.2,
    zcost RS3_QT_t3.pre3 + RS3_QT_t3.C1 + (zcost RS3_QT_t3.ib + 7) + 5,
    fun X hXS E Rl runs dr hst j i hi Z h =>
      (RS3_QT_t3.main3 X Rl runs dr S hS hXS E hst j i hi Z h).mono (RS3_QT_t3.cost_le X)
        (fun _ h => h)⟩
