-- Prove2me | Definitions.hex_5a.hex_4c.Def_NSP_P4
-- name    : NSP_P4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:29:00.195723+00:00
-- url     : https://prove2.me/theorems/5a4ca0b9-f421-55fd-ac08-b27c8a38795d
-- title:
--   NSP program unit 4: Monte Carlo center and certificate routines
-- statement:
--   Support library for the Nondual Stable Movement mission (program side, unit 4). It verifies the high-level routine computing a Monte Carlo approximate center from a fresh block of Gaussian tape entries, and the multiplicative-weights certificate routine (closed-form linear minimization over the l_a ball, model lower bound), showing exact agreement with the abstract algorithm and polynomial operation bounds.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_25.hex_82.Def_NSP_P3

section
open NondualStable.Optimization

namespace NSI.CENTER

variable {d : ℕ}

def L1b : Cmd := seqs [.gauss rGt, .setA aGB mC nZ (rv rGt)]
def L1c : Cmd := .loop mC nNsD L1b
def L2b : Cmd := .ifR (rv pTheta) (absE (av aGB mC nZ)) (.setN nTr (.const 1)) .skip
def L2c : Cmd := .loop mC nNsD L2b
def Zc : Cmd := .loop kC nd (.setA aAcc nZ kC (.const 0))
def Ac : Cmd := .loop kC nd (.setA aAcc nZ kC (.add (av aAcc nZ kC) (av aOut nZ kC)))
def Jb : Cmd := seqs [solveC, Ac, .setN nJB (.add (nv nJB) (nv nd))]
def Lc : Cmd := .loop jC nNs Jb
def Fc : Cmd := .loop kC nd (.setA aZ0 nZ kC (.mul (.div (.const 1) (.ofNat nNs)) (av aAcc nZ kC)))
def Bc : Cmd := seqs [Zc, .setN nJB (.const 0), Lc, Fc]
def IFc : Cmd := .ifN (.const 0) (nv nTr) .skip Bc
def Rest : Cmd := seqs [.setN nTr (.const 0), L2c, IFc]

theorem centerC_eq : centerC = .seq L1c Rest := rfl

def LN : List (Fin NN) :=
  [nd, nZ, sN, nNs, nNsD, nNa, nD, nNaMD, nNb, nNbMD, nTDMnb, nLp1, nL, nOne, nLm1, nTwo, nK2]
def LR : List (Fin NR) := [pR1, pRb, pMu, pEta, pRho, pM, pStep, pSig, pThr, rH, rGam, pTheta]
def LA : List (Fin NA) := [aCg, aCc, aY]

def keeps (c : Cmd) : Bool :=
  LN.all (fun i => !c.wN i) && LR.all (fun x => !c.wR x) && LA.all (fun A => !c.wA A)

theorem keeps_n {c : Cmd} (hc : keeps c = true) : ∀ i ∈ LN, c.wN i = false := by
  intro i hi
  simp only [keeps, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact hc.1.1 i hi

theorem keeps_r {c : Cmd} (hc : keeps c = true) : ∀ x ∈ LR, c.wR x = false := by
  intro i hi
  simp only [keeps, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact hc.1.2 i hi

theorem keeps_a {c : Cmd} (hc : keeps c = true) : ∀ A ∈ LA, c.wA A = false := by
  intro i hi
  simp only [keeps, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact hc.2 i hi

theorem expTr {σ τ : HState d} {p q : Fin NN} {e : ℝ} (h : ExpR σ p q e)
    (hp : τ.n p = σ.n p) (hq : τ.n q = σ.n q) : ExpR τ p q e :=
  ⟨by rw [hq]; exact h.pos, by rw [hp, hq]; exact h.eq⟩

structure Fr (σ0 τ : HState d) (P : SP) (n : ℕ) (Cs : ℕ → Vec d × ℝ) : Prop where
  base : Base τ
  sp : SPok τ P
  sN : τ.n sN = n
  cuts : CutsOK τ n Cs
  h : τ.r rH = σ0.r rH
  g : τ.r rGam = σ0.r rGam
  th : τ.r pTheta = σ0.r pTheta
  y : τ.arr aY = σ0.arr aY
  ns : τ.n nNs = σ0.n nNs
  nsd : τ.n nNsD = σ0.n nNsD

theorem Fr.tr {σ0 τ υ : HState d} {P : SP} {n : ℕ} {Cs : ℕ → Vec d × ℝ} {c : Cmd}
    (h : Fr σ0 τ P n Cs) (hA : Agree c τ υ) (hc : keeps c = true) : Fr σ0 υ P n Cs := by
  have hn : ∀ i ∈ LN, υ.n i = τ.n i := fun i hi => hA.n i (keeps_n hc i hi)
  have hr : ∀ x ∈ LR, υ.r x = τ.r x := fun x hx => hA.r x (keeps_r hc x hx)
  have ha : ∀ A ∈ LA, υ.arr A = τ.arr A := fun A hA' => hA.arr A (keeps_a hc A hA')
  have hs := h.sp
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn nd (by decide)]; exact h.base.d
  · rw [hn nZ (by decide)]; exact h.base.z
  · exact ⟨expTr hs.a (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.ai (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.am1 (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.b (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.bi (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.bm1 (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.b2m (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.s (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.si (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.sm1 (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.s2m (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.one (hn _ (by decide)) (hn _ (by decide)),
      expTr hs.half (hn _ (by decide)) (hn _ (by decide)),
      by rw [hr _ (by decide)]; exact hs.R1,
      by rw [hr _ (by decide)]; exact hs.Rb,
      by rw [hr _ (by decide)]; exact hs.mu,
      by rw [hr _ (by decide)]; exact hs.eta,
      by rw [hr _ (by decide)]; exact hs.rho,
      by rw [hr _ (by decide)]; exact hs.M,
      by rw [hr _ (by decide)]; exact hs.step,
      by rw [hr _ (by decide)]; exact hs.sig,
      by rw [hr _ (by decide)]; exact hs.thr,
      by rw [hn _ (by decide)]; exact hs.K⟩
  · rw [hn NSI.sN (by decide)]; exact h.sN
  · have e1 : υ.arr aCg = τ.arr aCg := ha aCg (by decide)
    have e2 : υ.arr aCc = τ.arr aCc := ha aCc (by decide)
    have hc := h.cuts
    unfold CutsOK vecOf at hc ⊢
    rw [e1, e2]; exact hc
  · rw [hr rH (by decide)]; exact h.h
  · rw [hr rGam (by decide)]; exact h.g
  · rw [hr pTheta (by decide)]; exact h.th
  · rw [ha aY (by decide)]; exact h.y
  · rw [hn nNs (by decide)]; exact h.ns
  · rw [hn nNsD (by decide)]; exact h.nsd

theorem Fr.clk {σ0 τ : HState d} {P : SP} {n : ℕ} {Cs : ℕ → Vec d × ℝ}
    (h : Fr σ0 τ P n Cs) (k : ℕ) : Fr σ0 {τ with clock := τ.clock + k} P n Cs :=
  h.tr (c := .skip) (Agree.clockUp _ τ k) (by decide)

section gs
variable (O : Oracle d) (ω : Tape) (σ : HState d) (x : Fin NR)
theorem den_gauss_r : (den O ω (.gauss x) σ).r = Function.update σ.r x (ω σ.cursor) := rfl
theorem den_gauss_n : (den O ω (.gauss x) σ).n = σ.n := rfl
theorem den_gauss_arr : (den O ω (.gauss x) σ).arr = σ.arr := rfl
theorem den_gauss_cursor : (den O ω (.gauss x) σ).cursor = σ.cursor + 1 := rfl
theorem den_gauss_clock : (den O ω (.gauss x) σ).clock = σ.clock + 1 := rfl
end gs

theorem loop1 (O : Oracle d) (ω : Tape) (σ : HState d) (hz : σ.n nZ = 0) :
    (den O ω L1c σ).cursor = σ.cursor + σ.n nNsD ∧
    (∀ m < σ.n nNsD, (den O ω L1c σ).arr aGB m = ω (σ.cursor + m)) ∧
    (den O ω L1c σ).clock = σ.clock + 2 + σ.n nNsD * 17 := by
  obtain ⟨τ, ⟨h1, h2, h3⟩, -, -, hden⟩ := loop_rule O ω mC nNsD L1b σ
    (fun j τ => τ.cursor = σ.cursor + j ∧ (∀ m < j, τ.arr aGB m = ω (σ.cursor + m)) ∧
      τ.clock = σ.clock + 1 + j * 17)
    (by decide) (by simp [loopInit]) (by
      intro j hj τ ⟨h1, h2, h3⟩ hi hA
      have hz' : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact hz
      have ec : (loopStep O ω mC L1b τ).cursor = τ.cursor + 1 := rfl
      have ea : (loopStep O ω mC L1b τ).arr aGB =
          Function.update (τ.arr aGB) (τ.n mC + τ.n nZ) (ω τ.cursor) := by
        simp only [loopStep, L1b, den_seqs_cons, den_seqs_nil, den_setA_arr, den_gauss_arr,
          den_gauss_n, Function.update_self, eval_rv, den_gauss_r]
      have ek : (loopStep O ω mC L1b τ).clock = τ.clock + 17 := by
        simp only [loopStep, L1b, den_seqs_cons, den_seqs_nil, den_setA_clock, den_gauss_clock,
          RE.len, rv]
      refine ⟨by rw [ec, h1]; ring, ?_, by rw [ek, h3]; ring⟩
      intro m hm
      rw [ea, hi, hz', add_zero]
      by_cases hmj : m = j
      · subst hmj; rw [Function.update_self, h1]
      · rw [Function.update_of_ne hmj]; exact h2 m (by omega))
  rw [show L1c = .loop mC nNsD L1b from rfl, hden]
  exact ⟨h1, h2, by simp only [h3]; ring⟩

theorem loop2 (O : Oracle d) (ω : Tape) (σ : HState d) (hz : σ.n nZ = 0) (ht : σ.n nTr = 0) :
    ((den O ω L2c σ).n nTr = 0 ↔ ∀ m < σ.n nNsD, |σ.arr aGB m| ≤ σ.r pTheta) ∧
    (den O ω L2c σ).clock ≤ σ.clock + 2 + σ.n nNsD * 50 := by
  obtain ⟨τ, ⟨h1, h3⟩, -, -, hden⟩ := loop_rule O ω mC nNsD L2b σ
    (fun j τ => (τ.n nTr = 0 ↔ ∀ m < j, |σ.arr aGB m| ≤ σ.r pTheta) ∧
      τ.clock ≤ σ.clock + 1 + j * 50)
    (by decide) (by
      refine ⟨?_, by simp [loopInit]⟩
      simp only [loopInit]
      rw [Function.update_of_ne (by decide), ht]
      simp) (by
      intro j hj τ ⟨h1, h3⟩ hi hA
      have hz' : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact hz
      have hth : τ.r pTheta = σ.r pTheta := hA.r pTheta (by decide)
      have hag : τ.arr aGB = σ.arr aGB := hA.arr aGB (by decide)
      have en : (loopStep O ω mC L2b τ).n nTr =
          (den O ω L2b {τ with clock := τ.clock + 1}).n nTr := by
        simp only [loopStep]; exact Function.update_of_ne (by decide) _ _
      have ek : (loopStep O ω mC L2b τ).clock =
          (den O ω L2b {τ with clock := τ.clock + 1}).clock + 2 := rfl
      rw [en, ek]
      simp only [L2b, den_ifR, eval_rv, eval_absE, eval_av, hth, hag, hi, hz', add_zero]
      by_cases hc : σ.r pTheta < |σ.arr aGB j|
      · rw [if_pos hc]
        simp only [den_setN_n, den_setN_clock, Function.update_self, NE.eval, NE.len, RE.len,
          absE, av, rv]
        refine ⟨⟨fun h => absurd h one_ne_zero, fun h => absurd (h j (by omega)) (not_le.mpr hc)⟩,
          by nlinarith⟩
      · rw [if_neg hc]
        simp only [den_skip, RE.len, absE, av, rv]
        refine ⟨?_, by nlinarith⟩
        rw [h1]
        constructor
        · intro h m hm
          by_cases hmj : m = j
          · subst hmj; exact not_lt.mp hc
          · exact h m (by omega)
        · intro h m hm; exact h m (by omega))
  rw [show L2c = .loop mC nNsD L2b from rfl, hden]
  exact ⟨h1, by simp only; omega⟩

theorem zc_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    vecOf (den O ω Zc σ) aAcc 0 = 0 ∧ (den O ω Zc σ).clock = σ.clock + 2 + d * 15 := by
  obtain ⟨h1, h2⟩ := loop_setA O ω kC nd nZ aAcc (.const 0) σ (fun _ => 0) (by decide) (by
    intro j _ τ _ _ _; rfl)
  rw [hz, hd] at h1
  refine ⟨?_, ?_⟩
  · rw [show Zc = .loop kC nd (.setA aAcc nZ kC (.const 0)) from rfl, vecOf_of_fill (σ := σ) (f := fun _ => 0) (o := 0) h1]; rfl
  · rw [show Zc = .loop kC nd (.setA aAcc nZ kC (.const 0)) from rfl, h2, hd]; simp only [RE.len]

theorem ac_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    vecOf (den O ω Ac σ) aAcc 0 = vecOf σ aAcc 0 + vecOf σ aOut 0 ∧
    (den O ω Ac σ).clock = σ.clock + 2 + d * 37 := by
  obtain ⟨h1, h2⟩ := loop_setA O ω kC nd nZ aAcc (.add (av aAcc nZ kC) (av aOut nZ kC)) σ
    (fun j => σ.arr aAcc j + σ.arr aOut j) (by decide) (by
      intro j _ τ hi hA har
      have hz' : τ.n nZ = 0 := (hA.n nZ (by decide)).trans hz
      have ho : τ.arr aOut = σ.arr aOut := hA.arr aOut (by decide)
      simp only [RE.eval, eval_av, hi, hz', har, ho, zero_add]
      rw [if_neg (by omega)])
  rw [hz, hd] at h1
  refine ⟨?_, ?_⟩
  · rw [show Ac = .loop kC nd (.setA aAcc nZ kC (.add (av aAcc nZ kC) (av aOut nZ kC))) from rfl,
      vecOf_of_fill (σ := σ) (f := fun j => σ.arr aAcc j + σ.arr aOut j) (o := 0) h1]
    funext k; simp [vecOf_apply]
  · rw [show Ac = .loop kC nd (.setA aAcc nZ kC (.add (av aAcc nZ kC) (av aOut nZ kC))) from rfl,
      h2, hd]
    simp only [RE.len, av]

theorem fc_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    vecOf (den O ω Fc σ) aZ0 0 = (1 / (σ.n nNs : ℝ)) • vecOf σ aAcc 0 ∧
    (den O ω Fc σ).clock = σ.clock + 2 + d * 34 := by
  obtain ⟨h1, h2⟩ := loop_setA O ω kC nd nZ aZ0
    (.mul (.div (.const 1) (.ofNat nNs)) (av aAcc nZ kC)) σ
    (fun j => 1 / (σ.n nNs : ℝ) * σ.arr aAcc j) (by decide) (by
      intro j _ τ hi hA _
      have hz' : τ.n nZ = 0 := (hA.n nZ (by decide)).trans hz
      have hs : τ.n nNs = σ.n nNs := hA.n nNs (by decide)
      have ho : τ.arr aAcc = σ.arr aAcc := hA.arr aAcc (by decide)
      simp only [RE.eval, eval_av, hi, hz', hs, ho, zero_add])
  rw [hz, hd] at h1
  refine ⟨?_, ?_⟩
  · rw [show Fc = .loop kC nd (.setA aZ0 nZ kC
      (.mul (.div (.const 1) (.ofNat nNs)) (av aAcc nZ kC))) from rfl,
      vecOf_of_fill (σ := σ) (f := fun j => 1 / (σ.n nNs : ℝ) * σ.arr aAcc j) (o := 0) h1]
    funext k; simp [vecOf_apply]
  · rw [show Fc = .loop kC nd (.setA aZ0 nZ kC
      (.mul (.div (.const 1) (.ofNat nNs)) (av aAcc nZ kC))) from rfl, h2, hd]
    simp only [RE.len, av]

def SolveSpec (C0 k0 : ℕ) : Prop := ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP)
    (n : ℕ) (Cs : ℕ → Vec d × ℝ) (Q : ℕ), Base σ → SPok σ P → d ≤ Q → n ≤ Q → P.K ≤ Q →
    σ.n sN = n → CutsOK σ n Cs →
    vecOf (den O ω solveC σ) aOut 0 =
      solveSample P n Cs (σ.r rH) (σ.r rGam) (vecOf σ aY 0) (vecOf σ aGB (σ.n nJB)) ∧
    (den O ω solveC σ).clock ≤ σ.clock + C0 * (Q + 1) ^ k0

theorem jb_arr (O : Oracle d) (ω : Tape) (τ : HState d) :
    (loopStep O ω jC Jb τ).arr =
      (den O ω Ac (den O ω solveC {τ with clock := τ.clock + 1})).arr := by
  simp only [loopStep, Jb, den_seqs_cons, den_seqs_nil, den_setN_arr]

theorem jb_vec (O : Oracle d) (ω : Tape) (τ : HState d) (A : Fin NA) (o : ℕ) :
    vecOf (loopStep O ω jC Jb τ) A o =
      vecOf (den O ω Ac (den O ω solveC {τ with clock := τ.clock + 1})) A o := by
  unfold vecOf; rw [jb_arr]

theorem jb_n (O : Oracle d) (ω : Tape) (τ : HState d) :
    (loopStep O ω jC Jb τ).n nJB =
      (den O ω Ac (den O ω solveC {τ with clock := τ.clock + 1})).n nJB +
      (den O ω Ac (den O ω solveC {τ with clock := τ.clock + 1})).n nd := by
  simp only [loopStep, Jb, den_seqs_cons, den_seqs_nil, den_setN_n]
  rw [Function.update_of_ne (by decide), Function.update_self]
  rfl

theorem jb_clock (O : Oracle d) (ω : Tape) (τ : HState d) :
    (loopStep O ω jC Jb τ).clock =
      (den O ω Ac (den O ω solveC {τ with clock := τ.clock + 1})).clock + 6 := by
  simp only [loopStep, Jb, den_seqs_cons, den_seqs_nil, den_setN_clock, NE.len, nv]

theorem lc_spec {C0 k0 : ℕ} (hS : SolveSpec C0 k0) (O : Oracle d) (ω : Tape) (σ0 σ : HState d)
    (P : SP) (n : ℕ) (Cs : ℕ → Vec d × ℝ) (Q : ℕ) (hfr : Fr σ0 σ P n Cs) (hdQ : d ≤ Q)
    (hnQ : n ≤ Q) (hKQ : P.K ≤ Q) (hJ : σ.n nJB = 0) (hacc : vecOf σ aAcc 0 = 0) :
    vecOf (den O ω Lc σ) aAcc 0 = ∑ j ∈ Finset.range (σ.n nNs),
      solveSample P n Cs (σ0.r rH) (σ0.r rGam) (vecOf σ0 aY 0) (vecOf σ aGB (j * d)) ∧
    (den O ω Lc σ).clock ≤ σ.clock + 2 + σ.n nNs * (C0 * (Q + 1) ^ k0 + 37 * d + 10) := by
  obtain ⟨τ, ⟨h1, h2, h3⟩, -, -, hden⟩ := loop_rule O ω jC nNs Jb σ
    (fun j τ => τ.n nJB = j * d ∧ vecOf τ aAcc 0 = ∑ j' ∈ Finset.range j,
        solveSample P n Cs (σ0.r rH) (σ0.r rGam) (vecOf σ0 aY 0) (vecOf σ aGB (j' * d)) ∧
      τ.clock ≤ σ.clock + 1 + j * (C0 * (Q + 1) ^ k0 + 37 * d + 10))
    (by decide) (by
      refine ⟨?_, ?_, by simp [loopInit]⟩
      · simp only [loopInit]; rw [Function.update_of_ne (by decide), hJ]; ring
      · simp only [Finset.range_zero, Finset.sum_empty]; exact hacc) (by
      intro j hj τ ⟨h1, h2, h3⟩ hi hA
      have hfτ : Fr σ0 τ P n Cs := hfr.tr hA (by decide)
      have hgb : τ.arr aGB = σ.arr aGB := hA.arr aGB (by decide)
      have hfτ' := hfτ.clk 1
      obtain ⟨hs1, hs2⟩ := hS O ω {τ with clock := τ.clock + 1} P n Cs Q hfτ'.base hfτ'.sp hdQ hnQ
        hKQ hfτ'.sN hfτ'.cuts
      have hf1 : Fr σ0 (den O ω solveC {τ with clock := τ.clock + 1}) P n Cs :=
        hfτ'.tr (agree_den _ _ _ _) (by decide)
      have hJ1 : (den O ω solveC {τ with clock := τ.clock + 1}).n nJB = τ.n nJB :=
        den_n O ω (by decide) _
      have hacc1 : (den O ω solveC {τ with clock := τ.clock + 1}).arr aAcc = τ.arr aAcc :=
        den_arr O ω (by decide) _
      rw [jb_vec, jb_n, jb_clock]
      generalize den O ω solveC {τ with clock := τ.clock + 1} = υ1 at hs1 hs2 hf1 hJ1 hacc1
      obtain ⟨ha1, ha2⟩ := ac_spec O ω υ1 hf1.base.d hf1.base.z
      have hf2 : Fr σ0 (den O ω Ac υ1) P n Cs := hf1.tr (agree_den _ _ _ _) (by decide)
      have hJ2 : (den O ω Ac υ1).n nJB = υ1.n nJB := den_n O ω (by decide) _
      generalize den O ω Ac υ1 = υ2 at ha1 ha2 hf2 hJ2
      refine ⟨?_, ?_, ?_⟩
      · rw [hJ2, hJ1, h1, hf2.base.d]; ring
      · rw [ha1, Finset.sum_range_succ, ← h2, hs1]
        congr 1
        · unfold vecOf; rw [hacc1]
        · rw [hfτ.h, hfτ.g, h1]
          congr 1
          · unfold vecOf; rw [hfτ.y]
          · unfold vecOf; rw [hgb]
      · have : υ1.clock ≤ τ.clock + 1 + C0 * (Q + 1) ^ k0 := hs2
        rw [ha2]
        nlinarith)
  rw [show Lc = .loop jC nNs Jb from rfl, hden]
  exact ⟨h2, by simp only; omega⟩

theorem ifc_n (O : Oracle d) (ω : Tape) (σ : HState d) : (den O ω IFc σ).n nTr = σ.n nTr :=
  den_n O ω (by decide) σ

theorem ifc_cursor (O : Oracle d) (ω : Tape) (σ : HState d) :
    (den O ω IFc σ).cursor = σ.cursor :=
  (agree_den O ω IFc σ).cursor (by decide)

theorem ifc_pos (O : Oracle d) (ω : Tape) (σ : HState d) (h : 0 < σ.n nTr) :
    (den O ω IFc σ).clock = σ.clock + 4 := by
  rw [show IFc = .ifN (.const 0) (nv nTr) .skip Bc from rfl, den_ifN]
  simp only [NE.eval, nv, NE.len]
  rw [if_pos h, den_skip]

theorem ifc_neg (O : Oracle d) (ω : Tape) (σ : HState d) (h : σ.n nTr = 0) :
    den O ω IFc σ = den O ω Bc {σ with clock := σ.clock + 4} := by
  rw [show IFc = .ifN (.const 0) (nv nTr) .skip Bc from rfl, den_ifN]
  simp only [NE.eval, nv, NE.len]
  rw [if_neg (by omega)]

theorem bc_spec {C0 k0 : ℕ} (hS : SolveSpec C0 k0) (O : Oracle d) (ω : Tape) (σ0 ρ : HState d)
    (P : SP) (n : ℕ) (Cs : ℕ → Vec d × ℝ) (Q : ℕ) (hfr : Fr σ0 ρ P n Cs) (hdQ : d ≤ Q)
    (hnQ : n ≤ Q) (hKQ : P.K ≤ Q) :
    vecOf (den O ω Bc ρ) aZ0 0 = (1 / (σ0.n nNs : ℝ)) • ∑ j ∈ Finset.range (σ0.n nNs),
      solveSample P n Cs (σ0.r rH) (σ0.r rGam) (vecOf σ0 aY 0) (vecOf ρ aGB (j * d)) ∧
    (den O ω Bc ρ).clock ≤
      ρ.clock + 10 + 49 * d + σ0.n nNs * (C0 * (Q + 1) ^ k0 + 37 * d + 10) := by
  rw [show Bc = seqs [Zc, .setN nJB (.const 0), Lc, Fc] from rfl, den_seqs_cons, den_seqs_cons,
    den_seqs_cons, den_seqs_cons, den_seqs_nil]
  obtain ⟨hz1, hzk⟩ := zc_spec O ω ρ hfr.base.d hfr.base.z
  have hf1 := hfr.tr (agree_den O ω Zc ρ) (by decide)
  have hg1 : (den O ω Zc ρ).arr aGB = ρ.arr aGB := den_arr O ω (by decide) ρ
  generalize den O ω Zc ρ = ρ1 at hz1 hzk hf1 hg1
  have hJ : (den O ω (.setN nJB (.const 0)) ρ1).n nJB = 0 := by
    simp only [den_setN_n, Function.update_self, NE.eval]
  have hacc : vecOf (den O ω (.setN nJB (.const 0)) ρ1) aAcc 0 = 0 := hz1
  have hg2 : (den O ω (.setN nJB (.const 0)) ρ1).arr aGB = ρ.arr aGB := hg1
  have hk2 : (den O ω (.setN nJB (.const 0)) ρ1).clock = ρ1.clock + 2 := rfl
  have hf2 := hf1.tr (agree_den O ω (.setN nJB (.const 0)) ρ1) (by decide)
  generalize den O ω (.setN nJB (.const 0)) ρ1 = ρ2 at hJ hacc hg2 hk2 hf2
  obtain ⟨hL1, hL2⟩ := lc_spec hS O ω σ0 ρ2 P n Cs Q hf2 hdQ hnQ hKQ hJ hacc
  have hf3 := hf2.tr (agree_den O ω Lc ρ2) (by decide)
  generalize den O ω Lc ρ2 = ρ3 at hL1 hL2 hf3
  obtain ⟨hF1, hF2⟩ := fc_spec O ω ρ3 hf3.base.d hf3.base.z
  rw [hf2.ns] at hL1 hL2
  refine ⟨?_, ?_⟩
  · rw [hF1, hf3.ns, hL1]
    unfold vecOf; rw [hg2]
  · rw [hF2]; omega

theorem lt_supAbs_iff (hd : 0 < d) (θ : ℝ) (x : Vec d) : θ < supAbs x ↔ ∃ i, θ < |x i| := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold supAbs
  exact ⟨fun h => exists_lt_of_lt_ciSup h,
    fun ⟨i, hi⟩ => lt_of_lt_of_le hi (le_ciSup (f := fun i => |x i|) (Finite.bddAbove_range _) i)⟩

theorem trunc_iff (hd : 0 < d) (c Ns : ℕ) (θ : ℝ) (ω : Tape) :
    (∃ j < Ns, θ < supAbs (fun i : Fin d => ω (c + j * d + i.val))) ↔
      ∃ m < Ns * d, θ < |ω (c + m)| := by
  simp only [lt_supAbs_iff hd]
  constructor
  · rintro ⟨j, hj, i, hi⟩
    refine ⟨j * d + i, ?_, by rwa [← add_assoc]⟩
    have h1 := i.isLt
    have h2 : (j + 1) * d ≤ Ns * d := Nat.mul_le_mul_right d hj
    nlinarith
  · rintro ⟨m, hm, hi⟩
    refine ⟨m / d, (Nat.div_lt_iff_lt_mul hd).mpr hm, ⟨m % d, Nat.mod_lt _ hd⟩, ?_⟩
    show θ < |ω (c + m / d * d + m % d)|
    rwa [add_assoc, Nat.div_add_mod']

theorem arith (Q C0 k0 : ℕ) :
    20 + 163 * Q + Q * (C0 * (Q + 1) ^ k0) ≤ (C0 + 200) * (Q + 1) ^ (k0 + 2) := by
  have hY : 1 ≤ (Q + 1) ^ k0 := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  generalize (Q + 1) ^ k0 = Y at hY
  have e : (C0 + 200) * (Y * (Q + 1) ^ 2) =
      Q * (C0 * Y) + C0 * Y * (Q * Q + Q + 1) + 200 * Y * (Q + 1) ^ 2 := by ring
  rw [e]
  have h1 : 200 * (Q + 1) ^ 2 ≤ 200 * Y * (Q + 1) ^ 2 := by
    have := Nat.mul_le_mul_right ((Q + 1) ^ 2) hY
    nlinarith
  have h2 : 20 + 163 * Q ≤ 200 * (Q + 1) ^ 2 := by nlinarith
  linarith [Nat.zero_le (C0 * Y * (Q * Q + Q + 1))]

end NSI.CENTER

namespace NSI

open NSI.CENTER in
theorem centerC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP)
    (n : ℕ) (Cs : ℕ → Vec d × ℝ) (Q Ns : ℕ) (θ : ℝ), 0 < d → Base σ → SPok σ P → d ≤ Q →
    n ≤ Q → P.K ≤ Q → Ns ≤ Q → Ns * d ≤ Q →
    σ.n sN = n → CutsOK σ n Cs → σ.n nNs = Ns → σ.n nNsD = Ns * d → σ.r pTheta = θ →
    (den O ω centerC σ).cursor = σ.cursor + Ns * d ∧
    ((den O ω centerC σ).n nTr = 0 ↔
      ∃ z, centerA P n Cs (σ.r rH) (σ.r rGam) (vecOf σ aY 0) Ns θ
        (fun j i => ω (σ.cursor + j * d + i.val)) = some z) ∧
    (∀ z, centerA P n Cs (σ.r rH) (σ.r rGam) (vecOf σ aY 0) Ns θ
        (fun j i => ω (σ.cursor + j * d + i.val)) = some z → vecOf (den O ω centerC σ) aZ0 0 = z) ∧
    (den O ω centerC σ).clock ≤ σ.clock + C * (Q + 1) ^ k := by
  obtain ⟨C0, k0, hS⟩ := solveC_spec_pf
  have hS' : SolveSpec C0 k0 := hS
  refine ⟨C0 + 200, k0 + 2, ?_⟩
  intro d O ω σ P n Cs Q Ns θ hd hB hSP hdQ hnQ hKQ hNsQ hNsdQ hsN hCs hNs hNsD hθ
  have hfr0 : Fr σ σ P n Cs := ⟨hB, hSP, hsN, hCs, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hc1, ha1, hk1⟩ := loop1 O ω σ hB.z
  have hf1 := hfr0.tr (agree_den O ω L1c σ) (by decide)
  rw [hNsD] at hc1 ha1 hk1
  rw [centerC_eq, den_seq, show Rest = seqs [.setN nTr (.const 0), L2c, IFc] from rfl,
    den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_nil]
  generalize den O ω L1c σ = σ1 at hc1 ha1 hk1 hf1
  have h2tr : (den O ω (.setN nTr (.const 0)) σ1).n nTr = 0 := by
    simp only [den_setN_n, Function.update_self, NE.eval]
  have h2a : (den O ω (.setN nTr (.const 0)) σ1).arr = σ1.arr := rfl
  have h2c : (den O ω (.setN nTr (.const 0)) σ1).cursor = σ1.cursor := rfl
  have h2k : (den O ω (.setN nTr (.const 0)) σ1).clock = σ1.clock + 2 := rfl
  have hf2 := hf1.tr (agree_den O ω (.setN nTr (.const 0)) σ1) (by decide)
  generalize den O ω (.setN nTr (.const 0)) σ1 = σ2 at h2tr h2a h2c h2k hf2
  obtain ⟨ht3, hk3⟩ := loop2 O ω σ2 hf2.base.z h2tr
  have hf3 := hf2.tr (agree_den O ω L2c σ2) (by decide)
  have h3a : (den O ω L2c σ2).arr aGB = σ2.arr aGB := den_arr O ω (by decide) σ2
  have h3c : (den O ω L2c σ2).cursor = σ2.cursor := (agree_den O ω L2c σ2).cursor (by decide)
  generalize den O ω L2c σ2 = σ3 at ht3 hk3 hf3 h3a h3c
  rw [hf2.nsd, hNsD, hf2.th, hθ, h2a] at ht3
  rw [hf2.nsd, hNsD] at hk3

  have hblk : ∀ j < Ns, vecOf σ3 aGB (j * d) = fun i => ω (σ.cursor + j * d + i.val) := by
    intro j hj
    funext i
    rw [vecOf_apply, h3a, h2a, ha1 _ (by
      have h1 := i.isLt
      have h2 : (j + 1) * d ≤ Ns * d := Nat.mul_le_mul_right d hj
      nlinarith), add_assoc]
  have hT : σ3.n nTr = 0 ↔ ¬ ∃ j < Ns, θ < supAbs (fun i : Fin d => ω (σ.cursor + j * d + i.val)) := by
    rw [ht3, trunc_iff hd]
    constructor
    · rintro h ⟨m, hm, hl⟩; exact absurd (h m hm) (by rw [ha1 m hm]; exact not_le.mpr hl)
    · intro h m hm; rw [ha1 m hm]; exact not_lt.mp (fun hl => h ⟨m, hm, hl⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ifc_cursor, h3c, h2c, hc1]
  · rw [ifc_n, hT]
    unfold centerA
    constructor
    · intro h; rw [if_neg h]; exact ⟨_, rfl⟩
    · rintro ⟨z, hz⟩ h; rw [if_pos h] at hz; simp at hz
  · intro z hz
    unfold centerA at hz
    split_ifs at hz with hc
    have h0 : σ3.n nTr = 0 := hT.mpr hc
    rw [ifc_neg O ω σ3 h0]
    have hfρ := hf3.clk 4
    rw [(bc_spec hS' O ω σ _ P n Cs Q hfρ hdQ hnQ hKQ).1, ← Option.some.inj hz, hNs]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [show vecOf {σ3 with clock := σ3.clock + 4} aGB (j * d) = vecOf σ3 aGB (j * d) from rfl,
      hblk j (Finset.mem_range.mp hj)]
  · have hA := arith Q C0 k0
    have hX : Ns * (C0 * (Q + 1) ^ k0) ≤ Q * (C0 * (Q + 1) ^ k0) := Nat.mul_le_mul_right _ hNsQ
    by_cases h0 : σ3.n nTr = 0
    · rw [ifc_neg O ω σ3 h0]
      have hb := (bc_spec hS' O ω σ _ P n Cs Q (hf3.clk 4) hdQ hnQ hKQ).2
      rw [hNs] at hb
      have hρ : ({σ3 with clock := σ3.clock + 4} : HState d).clock = σ3.clock + 4 := rfl
      rw [hρ] at hb
      have e : Ns * (C0 * (Q + 1) ^ k0 + 37 * d + 10) =
          Ns * (C0 * (Q + 1) ^ k0) + 37 * (Ns * d) + 10 * Ns := by ring
      rw [e] at hb
      linarith
    · rw [ifc_pos O ω σ3 (by omega)]
      linarith [Nat.zero_le (Q * (C0 * (Q + 1) ^ k0))]

end NSI
end

section
open NondualStable.Optimization

namespace NSI.PRCERT

variable {d : ℕ}

theorem loop_gen (O : Oracle d) (ω : Tape) (i n : Fin NN) (body : Cmd) (σ : HState d)
    (P : ℕ → HState d → Prop) (B : ℕ) (hwi : body.wN i = false)
    (hP : ∀ j (τ τ' : HState d), P j τ → τ'.r = τ.r → τ'.arr = τ.arr →
      (∀ x, x ≠ i → τ'.n x = τ.n x) → P j τ')
    (h0 : P 0 σ)
    (hs : ∀ j < σ.n n, ∀ τ : HState d, P j τ → τ.n i = j → Agree (.loop i n body) σ τ →
      P (j + 1) (den O ω body τ) ∧ (den O ω body τ).clock ≤ τ.clock + B) :
    P (σ.n n) (den O ω (.loop i n body) σ) ∧
      (den O ω (.loop i n body) σ).clock ≤ σ.clock + 2 + σ.n n * (B + 3) := by
  obtain ⟨τ, ⟨hI, hc⟩, -, -, hden⟩ := loop_rule O ω i n body σ
    (fun j τ => P j τ ∧ τ.clock ≤ σ.clock + 1 + j * (B + 3)) hwi
    ⟨hP 0 σ _ h0 rfl rfl (fun x hx => by
      simp only [loopInit]; exact Function.update_of_ne hx _ _), by simp [loopInit]⟩
    (by
      intro j hj τ ⟨h1, h2⟩ hi hA
      have h1' : P j {τ with clock := τ.clock + 1} := hP j τ _ h1 rfl rfl (fun _ _ => rfl)
      obtain ⟨h3, h4⟩ := hs j hj _ h1' hi (hA.trans (Agree.clockUp _ τ 1))
      refine ⟨hP (j + 1) _ _ h3 rfl rfl (fun x hx => by
        simp only [loopStep]; exact Function.update_of_ne hx _ _), ?_⟩
      rw [loopStep_clock]
      have h4' : (den O ω body {τ with clock := τ.clock + 1}).clock ≤ τ.clock + 1 + B := h4
      have : (j + 1) * (B + 3) = j * (B + 3) + (B + 3) := by ring
      omega)
  rw [hden]
  refine ⟨hP _ τ _ hI rfl rfl (fun _ _ => rfl), ?_⟩
  show τ.clock + 1 ≤ _
  omega

theorem loop_fill (O : Oracle d) (ω : Tape) (i n : Fin NN) (body : Cmd) (A : Fin NA)
    (σ : HState d) (f : ℕ → ℝ) (B : ℕ) (hwi : body.wN i = false)
    (hs : ∀ j < σ.n n, ∀ τ : HState d, τ.n i = j → Agree (.loop i n body) σ τ →
      (∀ m, j ≤ m → τ.arr A m = σ.arr A m) → (∀ m < j, τ.arr A m = f m) →
      (den O ω body τ).arr A = Function.update (τ.arr A) j (f j) ∧
        (den O ω body τ).clock ≤ τ.clock + B) :
    (∀ m < σ.n n, (den O ω (.loop i n body) σ).arr A m = f m) ∧
    (∀ m, σ.n n ≤ m → (den O ω (.loop i n body) σ).arr A m = σ.arr A m) ∧
      (den O ω (.loop i n body) σ).clock ≤ σ.clock + 2 + σ.n n * (B + 3) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := loop_gen O ω i n body σ
    (fun j τ => (∀ m < j, τ.arr A m = f m) ∧ (∀ m, j ≤ m → τ.arr A m = σ.arr A m)) B hwi
    (by intro j τ τ' h _ ha _; rw [ha]; exact h)
    ⟨fun m hm => absurd hm (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (by
      intro j hj τ ⟨h1, h2⟩ hi hA
      obtain ⟨e1, e2⟩ := hs j hj τ hi hA h2 h1
      refine ⟨⟨fun m hm => ?_, fun m hm => ?_⟩, e2⟩
      · rw [e1]
        by_cases hmj : m = j
        · subst hmj; exact Function.update_self _ _ _
        · rw [Function.update_of_ne hmj]; exact h1 m (by omega)
      · rw [e1, Function.update_of_ne (by omega)]; exact h2 m (by omega))
  exact ⟨h1, h2, h3⟩

def LN : List (Fin NN) := [nd, nZ, sN, nA1, nD, nNa, nNaMD, nK1]
def LR : List (Fin NR) := [sUpper, sLower, pEtaMW]
def LA : List (Fin NA) := [aCg, aCc]

def keeps (c : Cmd) : Bool :=
  LN.all (fun i => !c.wN i) && LR.all (fun x => !c.wR x) && LA.all (fun A => !c.wA A)

theorem keeps_n {c : Cmd} (hc : keeps c = true) : ∀ i ∈ LN, c.wN i = false := by
  intro i hi
  simp only [keeps, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact hc.1.1 i hi

theorem keeps_r {c : Cmd} (hc : keeps c = true) : ∀ x ∈ LR, c.wR x = false := by
  intro i hi
  simp only [keeps, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact hc.1.2 i hi

theorem keeps_a {c : Cmd} (hc : keeps c = true) : ∀ A ∈ LA, c.wA A = false := by
  intro i hi
  simp only [keeps, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact hc.2 i hi

theorem expTr {σ τ : HState d} {p q : Fin NN} {e : ℝ} (h : ExpR σ p q e)
    (hp : τ.n p = σ.n p) (hq : τ.n q = σ.n q) : ExpR τ p q e :=
  ⟨by rw [hq]; exact h.pos, by rw [hp, hq]; exact h.eq⟩

structure Fr (τ : HState d) (n : ℕ) (Cs : ℕ → Vec d × ℝ) (a1 : Bool) (ex U L η : ℝ) (K : ℕ) :
    Prop where
  base : Base τ
  sN : τ.n sN = n
  cuts : CutsOK τ n Cs
  lmo : LMOok τ a1 ex
  U : τ.r sUpper = U
  L : τ.r sLower = L
  eta : τ.r pEtaMW = η
  K : τ.n nK1 = K

theorem Fr.tr {τ υ : HState d} {n : ℕ} {Cs : ℕ → Vec d × ℝ} {a1 : Bool} {ex U L η : ℝ} {K : ℕ}
    {c : Cmd} (h : Fr τ n Cs a1 ex U L η K) (hA : Agree c τ υ) (hc : keeps c = true) :
    Fr υ n Cs a1 ex U L η K := by
  have hn : ∀ i ∈ LN, υ.n i = τ.n i := fun i hi => hA.n i (keeps_n hc i hi)
  have hr : ∀ x ∈ LR, υ.r x = τ.r x := fun x hx => hA.r x (keeps_r hc x hx)
  have ha : ∀ A ∈ LA, υ.arr A = τ.arr A := fun A hA' => hA.arr A (keeps_a hc A hA')
  have hl := h.lmo
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hn nd (by decide)]; exact h.base.d
  · rw [hn nZ (by decide)]; exact h.base.z
  · rw [hn NSI.sN (by decide)]; exact h.sN
  · have e1 : υ.arr aCg = τ.arr aCg := ha aCg (by decide)
    have e2 : υ.arr aCc = τ.arr aCc := ha aCc (by decide)
    have hc := h.cuts
    unfold CutsOK vecOf at hc ⊢
    rw [e1, e2]; exact hc
  · rw [hn nA1 (by decide)]; exact hl.flag
  · exact expTr (hl.e1 h1) (hn _ (by decide)) (hn _ (by decide))
  · exact expTr (hl.e2 h1) (hn _ (by decide)) (hn _ (by decide))
  · exact expTr (hl.e3 h1) (hn _ (by decide)) (hn _ (by decide))
  · rw [hr sUpper (by decide)]; exact h.U
  · rw [hr sLower (by decide)]; exact h.L
  · rw [hr pEtaMW (by decide)]; exact h.eta
  · rw [hn nK1 (by decide)]; exact h.K

theorem cuts_g {σ : HState d} {n : ℕ} {Cs : ℕ → Vec d × ℝ} (h : CutsOK σ n Cs) {i : ℕ}
    (hi : i < n) {k : ℕ} (hk : k < d) : σ.arr aCg (i * d + k) = (Cs i).1 ⟨k, hk⟩ := by
  have := congrFun (h i hi).1 ⟨k, hk⟩
  simpa [vecOf] using this

def lmoT : Cmd :=
  seqs [.setN nAm (.const 0),
        .setR rBv (.const (-1)),
        .loop kL nd (.ifR (rv rBv) (absE (av aC nZ kL))
          (seqs [.setN nAm (nv kL), .setR rBv (absE (av aC nZ kL))]) .skip),
        .loop kL nd (.ifN (nv kL) (nv nAm) (.setA aX8 nZ kL (.const 0))
          (.ifN (nv nAm) (nv kL) (.setA aX8 nZ kL (.const 0))
            (.setA aX8 nZ kL (.ite (av aC nZ kL) (.const 0) (.const 1) (.const (-1))))))]

def lmoF : Cmd :=
  seqs [nrmC aC nZ nNa nNaMD nNaMD nNa rNc,
        .setR rNcEx (.pow (rv rNc) nD nNaMD),
        .loop kL nd (.setA aX8 nZ kL (.div (.mul (.sub (.const 0) (sgnE (av aC nZ kL)))
          (.pow (absE (av aC nZ kL)) nD nNaMD)) (rv rNcEx)))]

theorem lmoC_eq : lmoC = .ifN (.const 0) (nv nA1) lmoT lmoF := rfl

noncomputable def argF (c : Vec d) : ℕ × ℝ → ℕ → ℕ × ℝ :=
  fun (p : ℕ × ℝ) i => if p.2 < |vget c i| then (i, |vget c i|) else p

theorem argmaxAbs_eq (c : Vec d) : argmaxAbs c = ((List.range d).foldl (argF c) (0, -1)).1 := rfl

def B1 : Cmd := .ifR (rv rBv) (absE (av aC nZ kL))
  (seqs [.setN nAm (nv kL), .setR rBv (absE (av aC nZ kL))]) .skip

def B2 : Cmd := .ifN (nv kL) (nv nAm) (.setA aX8 nZ kL (.const 0))
  (.ifN (nv nAm) (nv kL) (.setA aX8 nZ kL (.const 0))
    (.setA aX8 nZ kL (.ite (av aC nZ kL) (.const 0) (.const 1) (.const (-1)))))

theorem lmoT_eq : lmoT = seqs [.setN nAm (.const 0), .setR rBv (.const (-1)), .loop kL nd B1,
    .loop kL nd B2] := rfl

theorem loopB1 (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0)
    (hm : σ.n nAm = 0) (hb : σ.r rBv = -1) :
    (den O ω (.loop kL nd B1) σ).n nAm = argmaxAbs (vecOf σ aC 0) ∧
    (den O ω (.loop kL nd B1) σ).clock ≤ σ.clock + 2 + d * 103 := by
  have key := loop_gen O ω kL nd B1 σ
    (fun j τ => (τ.n nAm, τ.r rBv) = (List.range j).foldl (argF (vecOf σ aC 0)) (0, -1)) 100
    (by decide)
    (by
      intro j τ τ' h hr _ hn
      rw [hn nAm (by decide), hr]; exact h)
    (by simp [hm, hb])
    (by
      intro j hj τ h1 hi hA
      have hz' : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact hz
      have hac : τ.arr aC = σ.arr aC := hA.arr aC (by decide)
      have hjd : j < d := by rw [← hd]; exact hj
      have hv : vget (vecOf σ aC 0) j = σ.arr aC j := by
        simp [vget, hjd, vecOf]
      rw [List.range_succ, List.foldl_append, ← h1]
      simp only [List.foldl_cons, List.foldl_nil, argF, hv]
      rw [B1, den_ifR]
      simp only [eval_rv, eval_absE, eval_av, hz', hi, hac, zero_add]
      by_cases hc : τ.r rBv < |σ.arr aC j|
      · rw [if_pos hc, if_pos hc]
        simp only [den_seqs_cons, den_seqs_nil, den_setR_r, den_setR_n, den_setN_n,
          den_setN_r, Function.update_self, den_setR_clock, den_setN_clock, NE.eval, nv,
          eval_absE, eval_av, den_setN_arr]
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (show (kL : Fin NN) ≠ nAm by decide)]
          rw [Function.update_of_ne (show (nZ : Fin NN) ≠ nAm by decide), hz', zero_add, hi, hac]
        · simp only [RE.len, NE.len, absE, av, rv]; omega
      · rw [if_neg hc, if_neg hc]
        simp only [den_skip]
        exact ⟨by trivial, by simp only [RE.len, absE, av, rv]; omega⟩)
  obtain ⟨h1, h2⟩ := key
  refine ⟨?_, by rw [hd] at h2; exact h2⟩
  have h1' := congrArg Prod.fst h1
  simp only at h1'
  rw [hd] at h1'
  rw [argmaxAbs_eq]; exact h1'

theorem loopB2 (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    (∀ m < d, (den O ω (.loop kL nd B2) σ).arr aX8 m =
      if m = σ.n nAm then (if σ.arr aC m < 0 then 1 else -1) else 0) ∧
    (den O ω (.loop kL nd B2) σ).clock ≤ σ.clock + 2 + d * 43 := by
  have key := loop_fill O ω kL nd B2 aX8 σ
    (fun m => if m = σ.n nAm then (if σ.arr aC m < 0 then 1 else -1) else 0) 40 (by decide)
    (by
      intro j hj τ hi hA _ _
      have hz' : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact hz
      have hac : τ.arr aC = σ.arr aC := hA.arr aC (by decide)
      have ham : τ.n nAm = σ.n nAm := hA.n nAm (by decide)
      rw [B2, den_ifN]
      simp only [NE.eval, nv, hi, ham]
      by_cases c1 : j < σ.n nAm
      · rw [if_pos c1]
        simp only [den_setA_arr, den_setA_clock, Function.update_self, hz', hi, zero_add,
          RE.eval, RE.len, NE.len]
        refine ⟨?_, by omega⟩
        rw [if_neg (by omega)]
      · rw [if_neg c1, den_ifN]
        simp only [NE.eval, nv, hi, ham]
        by_cases c2 : σ.n nAm < j
        · rw [if_pos c2]
          simp only [den_setA_arr, den_setA_clock, Function.update_self, hz', hi, zero_add,
            RE.eval, RE.len, NE.len]
          refine ⟨?_, by omega⟩
          rw [if_neg (by omega)]
        · rw [if_neg c2]
          have hj : j = σ.n nAm := by omega
          simp only [den_setA_arr, den_setA_clock, Function.update_self, hz', hi, zero_add,
            RE.len, NE.len, av]
          refine ⟨?_, by omega⟩
          rw [if_pos hj]
          simp only [RE.eval, hz', hi, hac, zero_add])
  obtain ⟨h1, -, h2⟩ := key
  rw [hd] at h1 h2
  exact ⟨h1, h2⟩

theorem lmoT_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0)
    (ex : ℝ) :
    vecOf (den O ω lmoT σ) aX8 0 = lmo true ex (vecOf σ aC 0) ∧
    (den O ω lmoT σ).clock ≤ σ.clock + 200 * (d + 1) := by
  rw [lmoT_eq]
  simp only [den_seqs_cons, den_seqs_nil]
  set σ1 := den O ω (.setN nAm (.const 0)) σ with hσ1
  set σ2 := den O ω (.setR rBv (.const (-1))) σ1 with hσ2
  have h2n : σ2.n = Function.update σ.n nAm 0 := rfl
  have h2d : σ2.n nd = d := by rw [h2n, Function.update_of_ne (by decide)]; exact hd
  have h2z : σ2.n nZ = 0 := by rw [h2n, Function.update_of_ne (by decide)]; exact hz
  obtain ⟨e1, c1⟩ := loopB1 O ω σ2 h2d h2z (by rw [h2n, Function.update_self])
    (by simp [σ2, RE.eval])
  set σ3 := den O ω (.loop kL nd B1) σ2 with hσ3
  have hA3 := agree_den O ω (.loop kL nd B1) σ2
  have h3d : σ3.n nd = d := by rw [hA3.n nd (by decide)]; exact h2d
  have h3z : σ3.n nZ = 0 := by rw [hA3.n nZ (by decide)]; exact h2z
  have h3c : σ3.arr aC = σ.arr aC := hA3.arr aC (by decide)
  have h2c : vecOf σ2 aC 0 = vecOf σ aC 0 := rfl
  obtain ⟨e2, c2⟩ := loopB2 O ω σ3 h3d h3z
  refine ⟨?_, ?_⟩
  · funext k
    rw [vecOf_apply, zero_add, e2 k.val k.isLt, e1, h3c, h2c]
    simp only [lmo, if_true, vecOf_apply, zero_add]
  · have : σ2.clock = σ.clock + 2 + 3 := by simp [σ2, σ1, RE.len, NE.len]
    omega

theorem nrm_nonneg' (e : ℝ) (x : Vec d) : 0 ≤ nrm e x :=
  Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)) _

theorem lmoF_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0)
    (ex : ℝ) (he1 : ExpR σ nD nNaMD ex) (he2 : ExpR σ nNa nNaMD (ex + 1))
    (he3 : ExpR σ nNaMD nNa (1 / (ex + 1))) :
    vecOf (den O ω lmoF σ) aX8 0 = lmo false ex (vecOf σ aC 0) ∧
    (den O ω lmoF σ).clock ≤ σ.clock + 200 * (d + 1) := by
  simp only [lmoF, den_seqs_cons, den_seqs_nil]
  obtain ⟨n1, c1⟩ := nrmC_spec O ω aC nZ nNa nNaMD nNaMD nNa rNc σ (ex + 1) hd (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) he2 he3
  set σ1 := den O ω (nrmC aC nZ nNa nNaMD nNaMD nNa rNc) σ with hσ1
  have hA1 := agree_den O ω (nrmC aC nZ nNa nNaMD nNaMD nNa rNc) σ
  rw [hz] at n1
  set N := nrm (ex + 1) (vecOf σ aC 0) with hN
  set σ2 := den O ω (.setR rNcEx (.pow (rv rNc) nD nNaMD)) σ1 with hσ2
  have h1e : ExpR σ1 nD nNaMD ex := expTr he1 (hA1.n _ (by decide)) (hA1.n _ (by decide))
  have h2r : σ2.r rNcEx = N ^ ex := by
    simp only [σ2, den_setR_r, Function.update_self, RE.eval, eval_rv, n1]
    exact powG_of_ExpR h1e (nrm_nonneg' _ _)
  have h2e : ExpR σ2 nD nNaMD ex := expTr h1e rfl rfl
  have h2z : σ2.n nZ = 0 := by
    show σ1.n nZ = 0; rw [hA1.n nZ (by decide)]; exact hz
  have h2d : σ2.n nd = d := by
    show σ1.n nd = d; rw [hA1.n nd (by decide)]; exact hd
  have h2c : σ2.arr aC = σ.arr aC := hA1.arr aC (by decide)
  obtain ⟨a3, c3⟩ := loop_setA O ω kL nd nZ aX8 (.div (.mul (.sub (.const 0) (sgnE (av aC nZ kL)))
          (.pow (absE (av aC nZ kL)) nD nNaMD)) (rv rNcEx)) σ2
    (fun j => (0 - sgnR (σ.arr aC j)) * |σ.arr aC j| ^ ex / N ^ ex) (by decide)
    (by
      intro j hj τ hi hA _
      have hz' : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact h2z
      have hac : τ.arr aC = σ.arr aC := by rw [hA.arr aC (by decide)]; exact h2c
      have hr : τ.r rNcEx = N ^ ex := by rw [hA.r rNcEx (by decide)]; exact h2r
      have he : ExpR τ nD nNaMD ex := expTr h2e (hA.n _ (by decide)) (hA.n _ (by decide))
      simp only [RE.eval, eval_sgnE, eval_absE, eval_av, eval_rv, hz', hi, hac, zero_add, hr]
      rw [powG_of_ExpR he (abs_nonneg _)])
  rw [h2z, h2d] at a3
  rw [h2d] at c3
  refine ⟨?_, ?_⟩
  · rw [vecOf_of_fill (σ := σ2)
      (f := fun j => (0 - sgnR (σ.arr aC j)) * |σ.arr aC j| ^ ex / N ^ ex) a3]
    funext k
    simp only [lmo, Bool.false_eq_true, if_false, vecOf_apply, zero_add, ← hN]
    ring
  · rw [c3]
    have : σ2.clock = σ1.clock + 11 := by simp [σ2, RE.len, rv]
    simp only [RE.len, sgnE, absE, av, rv] at *
    omega

theorem lmoC_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hb : Base σ) {a1 : Bool} {ex : ℝ}
    (hl : LMOok σ a1 ex) :
    vecOf (den O ω lmoC σ) aX8 0 = lmo a1 ex (vecOf σ aC 0) ∧
    (den O ω lmoC σ).clock ≤ σ.clock + 210 * (d + 1) := by
  rw [lmoC_eq, den_ifN]
  simp only [NE.eval, nv, hl.flag]
  cases a1
  · rw [if_neg (by simp)]
    have := lmoF_spec O ω { σ with clock := σ.clock + (NE.const 0).len + (NE.var nA1).len + 2 } hb.d hb.z ex (expTr (hl.e1 rfl) rfl rfl) (expTr (hl.e2 rfl) rfl rfl) (expTr (hl.e3 rfl) rfl rfl)
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    simp only [NE.len] at h2 ⊢; omega
  · rw [if_pos (by simp)]
    have := lmoT_spec O ω { σ with clock := σ.clock + (NE.const 0).len + (NE.var nA1).len + 2 } hb.d hb.z ex
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    simp only [NE.len] at h2 ⊢; omega

end NSI.PRCERT
end

section
open NondualStable.Optimization

namespace NSI.PRCERT

variable {d : ℕ}

def Wsum : Cmd := .loop iM sN (.setR rW (.add (rv rW) (av aW iM nZ)))
def CinB : Cmd := seqs [.setR rAc3 (.add (rv rAc3)
    (.mul (.div (av aW iM nZ) (rv rW)) (av aCg nIB kM))), .setN nIB (.add (nv nIB) (nv nd))]
def Cbody : Cmd := seqs [.setR rAc3 (.const 0), .setN nIB (.const 0), .loop iM sN CinB,
    .setA aC nZ kM (rv rAc3)]
def Cloop : Cmd := .loop kM nd Cbody
def Dloop : Cmd := .loop iM sN (.setR rDv3 (.add (rv rDv3)
    (.mul (.div (av aW iM nZ) (rv rW)) (av aCc iM nZ))))
def wE : RE := .mul (av aW iM nZ) (.add (.const 1) (.mul (rv pEtaMW)
    (.div (.sub (.add (av aCc iM nZ) (rv rCv)) (rv sUpper)) (.const 4))))
def Ubody : Cmd := seqs [dotC aCg nIB aX8 nZ rCv, .setA aW iM nZ wE,
    .setN nIB (.add (nv nIB) (nv nd))]
def Uloop : Cmd := .loop iM sN Ubody
def Xloop : Cmd := .loop kM nd (.setA aXs nZ kM (.add (av aXs nZ kM) (av aX8 nZ kM)))

theorem mwC_eq : mwC = seqs [.setR rW (.const 0), Wsum, Cloop, lmoC, .setR rDv3 (.const 0),
    Dloop, dotC aC nZ aX8 nZ rCx, .setR rDv3 (.add (rv rDv3) (rv rCx)), .setN nIB (.const 0),
    Uloop, Xloop, .setR rDb (maxE (rv rDb) (rv rDv3))] := rfl

theorem Wsum_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hz : σ.n nZ = 0) :
    (den O ω Wsum σ).r rW = σ.r rW + ∑ j ∈ Finset.range (σ.n sN), σ.arr aW j ∧
    (den O ω Wsum σ).clock = σ.clock + 2 + σ.n sN * 19 := by
  obtain ⟨h1, h2⟩ := loop_sum O ω iM sN rW (av aW iM nZ) σ (fun j => σ.arr aW j) (by
    intro j hj τ hi hA
    have hz' : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact hz
    have ha : τ.arr aW = σ.arr aW := hA.arr aW (by decide)
    simp only [eval_av, hi, hz', ha, add_zero])
  exact ⟨h1, by rw [Wsum, h2]; simp only [RE.len, av]⟩

theorem Cloop_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d)
    (hz : σ.n nZ = 0) :
    (∀ k < d, (den O ω Cloop σ).arr aC k =
      ∑ i ∈ Finset.range (σ.n sN), σ.arr aW i / σ.r rW * σ.arr aCg (i * d + k)) ∧
    (den O ω Cloop σ).clock ≤ σ.clock + 2 + d * (σ.n sN * 43 + 23 + 3) := by
  have key := loop_fill O ω kM nd Cbody aC σ
    (fun k => ∑ i ∈ Finset.range (σ.n sN), σ.arr aW i / σ.r rW * σ.arr aCg (i * d + k))
    (σ.n sN * 43 + 23) (by decide) (by
      intro j hj τ hi hA _ _
      have hdτ : τ.n nd = d := by rw [hA.n nd (by decide)]; exact hd
      have hzτ : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact hz
      have hsτ : τ.n sN = σ.n sN := hA.n sN (by decide)
      have hwτ : τ.arr aW = σ.arr aW := hA.arr aW (by decide)
      have hgτ : τ.arr aCg = σ.arr aCg := hA.arr aCg (by decide)
      have hrτ : τ.r rW = σ.r rW := hA.r rW (by decide)
      rw [Cbody]
      simp only [den_seqs_cons, den_seqs_nil]
      set ρ1 := den O ω (.setR rAc3 (.const 0)) τ with hρ1
      set ρ2 := den O ω (.setN nIB (.const 0)) ρ1 with hρ2
      have h2n : ρ2.n = Function.update τ.n nIB 0 := rfl
      have key2 := loop_gen O ω iM sN CinB ρ2
        (fun j' τ' => τ'.r rAc3 =
            ∑ i ∈ Finset.range j', σ.arr aW i / σ.r rW * σ.arr aCg (i * d + j) ∧
          τ'.n nIB = j' * d) 40 (by decide)
        (by
          intro j' τ' τ'' h hr _ hn
          rw [hr, hn nIB (by decide)]; exact h)
        (by
          refine ⟨by simp [ρ2, ρ1, RE.eval], ?_⟩
          rw [h2n, Function.update_self]; simp)
        (by
          intro j' hj' τ' ⟨e1, e2⟩ hi' hA'
          have hz' : τ'.n nZ = 0 := by
            rw [hA'.n nZ (by decide), h2n, Function.update_of_ne (by decide)]; exact hzτ
          have hd' : τ'.n nd = d := by
            rw [hA'.n nd (by decide), h2n, Function.update_of_ne (by decide)]; exact hdτ
          have hk' : τ'.n kM = j := by
            rw [hA'.n kM (by decide), h2n, Function.update_of_ne (by decide)]; exact hi
          have hw' : τ'.arr aW = σ.arr aW := by rw [hA'.arr aW (by decide)]; exact hwτ
          have hg' : τ'.arr aCg = σ.arr aCg := by rw [hA'.arr aCg (by decide)]; exact hgτ
          have hr' : τ'.r rW = σ.r rW := by rw [hA'.r rW (by decide)]; exact hrτ
          rw [CinB]
          simp only [den_seqs_cons, den_seqs_nil, den_setN_r, den_setR_r, den_setN_n,
            den_setR_n, Function.update_self, NE.eval, nv, den_setN_clock, den_setR_clock]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp only [RE.eval, eval_rv, eval_av, rv, av, e1, hi', hz', hw', hr', e2, hk', hg',
              add_zero, Finset.sum_range_succ]
          · rw [hd', e2]; ring
          · simp only [RE.len, NE.len, rv, av, nv]; omega)
      obtain ⟨⟨k1, k2⟩, k3⟩ := key2
      set ρ3 := den O ω (.loop iM sN CinB) ρ2 with hρ3
      have hA3 := agree_den O ω (.loop iM sN CinB) ρ2
      have h3z : ρ3.n nZ = 0 := by
        rw [hA3.n nZ (by decide), h2n, Function.update_of_ne (by decide)]; exact hzτ
      have h3k : ρ3.n kM = j := by
        rw [hA3.n kM (by decide), h2n, Function.update_of_ne (by decide)]; exact hi
      have h3a : ρ3.arr aC = τ.arr aC := hA3.arr aC (by decide)
      have h2s : ρ2.n sN = σ.n sN := by
        rw [h2n, Function.update_of_ne (by decide)]; exact hsτ
      refine ⟨?_, ?_⟩
      · simp only [den_setA_arr, Function.update_self, h3z, h3k, h3a, zero_add, eval_rv, k1,
          h2s]
      · simp only [den_setA_clock]
        rw [h2s] at k3
        have : ρ2.clock = τ.clock + 5 := by simp [ρ2, ρ1, RE.len, NE.len]
        simp only [RE.len, rv]
        omega)
  obtain ⟨h1, -, h2⟩ := key
  rw [hd] at h1 h2
  exact ⟨h1, h2⟩

theorem Dloop_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hz : σ.n nZ = 0) :
    (den O ω Dloop σ).r rDv3 = σ.r rDv3 +
      ∑ j ∈ Finset.range (σ.n sN), σ.arr aW j / σ.r rW * σ.arr aCc j ∧
    (den O ω Dloop σ).clock = σ.clock + 2 + σ.n sN * 39 := by
  obtain ⟨h1, h2⟩ := loop_sum O ω iM sN rDv3 (.mul (.div (av aW iM nZ) (rv rW)) (av aCc iM nZ)) σ
    (fun j => σ.arr aW j / σ.r rW * σ.arr aCc j) (by
    intro j hj τ hi hA
    have hz' : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact hz
    have ha : τ.arr aW = σ.arr aW := hA.arr aW (by decide)
    have hc : τ.arr aCc = σ.arr aCc := hA.arr aCc (by decide)
    have hr : τ.r rW = σ.r rW := hA.r rW (by decide)
    simp only [RE.eval, eval_av, eval_rv, hi, hz', ha, hc, hr, add_zero])
  exact ⟨h1, by rw [Dloop, h2]; simp only [RE.len, av, rv]⟩

theorem Uloop_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d)
    (hz : σ.n nZ = 0) (hIB : σ.n nIB = 0) :
    (∀ m < σ.n sN, (den O ω Uloop σ).arr aW m = σ.arr aW m * (1 + σ.r pEtaMW *
      ((σ.arr aCc m + dotV (vecOf σ aCg (m * d)) (vecOf σ aX8 0) - σ.r sUpper) / 4))) ∧
    (den O ω Uloop σ).clock ≤ σ.clock + 2 + σ.n sN * (40 * (d + 1) + 80 + 3) := by
  have key := loop_gen O ω iM sN Ubody σ
    (fun j τ => τ.n nIB = j * d ∧ (∀ m < j, τ.arr aW m = σ.arr aW m * (1 + σ.r pEtaMW *
      ((σ.arr aCc m + dotV (vecOf σ aCg (m * d)) (vecOf σ aX8 0) - σ.r sUpper) / 4))) ∧
      (∀ m, j ≤ m → τ.arr aW m = σ.arr aW m)) (40 * (d + 1) + 80) (by decide)
    (by
      intro j τ τ' h _ ha hn
      rw [hn nIB (by decide), ha]; exact h)
    ⟨by rw [hIB]; ring, fun m hm => absurd hm (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (by
      intro j hj τ ⟨e1, e2, e3⟩ hi hA
      have hz' : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact hz
      have hd' : τ.n nd = d := by rw [hA.n nd (by decide)]; exact hd
      have hc' : τ.arr aCc = σ.arr aCc := hA.arr aCc (by decide)
      have hg' : τ.arr aCg = σ.arr aCg := hA.arr aCg (by decide)
      have hx' : τ.arr aX8 = σ.arr aX8 := hA.arr aX8 (by decide)
      have he' : τ.r pEtaMW = σ.r pEtaMW := hA.r pEtaMW (by decide)
      have hu' : τ.r sUpper = σ.r sUpper := hA.r sUpper (by decide)
      rw [Ubody]
      simp only [den_seqs_cons, den_seqs_nil]
      obtain ⟨d1, c1⟩ := dotC_spec O ω aCg nIB aX8 nZ rCv τ hd' (by decide) (by decide)
      set ρ1 := den O ω (dotC aCg nIB aX8 nZ rCv) τ with hρ1
      have hA1 := agree_den O ω (dotC aCg nIB aX8 nZ rCv) τ
      have k1 : ρ1.n iM = j := by rw [hA1.n iM (by decide)]; exact hi
      have z1 : ρ1.n nZ = 0 := by rw [hA1.n nZ (by decide)]; exact hz'
      have d1' : ρ1.n nd = d := by rw [hA1.n nd (by decide)]; exact hd'
      have b1 : ρ1.n nIB = j * d := by rw [hA1.n nIB (by decide)]; exact e1
      have w1 : ρ1.arr aW = τ.arr aW := hA1.arr aW (by decide)
      have c1' : ρ1.arr aCc = σ.arr aCc := by rw [hA1.arr aCc (by decide)]; exact hc'
      have p1 : ρ1.r pEtaMW = σ.r pEtaMW := by rw [hA1.r pEtaMW (by decide)]; exact he'
      have u1 : ρ1.r sUpper = σ.r sUpper := by rw [hA1.r sUpper (by decide)]; exact hu'
      have dv : ρ1.r rCv = dotV (vecOf σ aCg (j * d)) (vecOf σ aX8 0) := by
        rw [d1, e1, hz']
        unfold vecOf; rw [hg', hx']
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [den_setN_n, den_setA_n, Function.update_self, NE.eval, nv, b1, d1']; ring
      · intro m hm
        simp only [den_setN_arr, den_setA_arr, Function.update_self, k1, z1, add_zero]
        by_cases hmj : m = j
        · subst hmj
          rw [Function.update_self]
          simp only [wE, RE.eval, eval_av, eval_rv, k1, z1, add_zero, w1, e3 m le_rfl, c1', dv,
            p1, u1]
        · rw [Function.update_of_ne hmj, w1]; exact e2 m (by omega)
      · intro m hm
        simp only [den_setN_arr, den_setA_arr, Function.update_self, k1, z1, add_zero]
        rw [Function.update_of_ne (by omega), w1]; exact e3 m (by omega)
      · simp only [den_setN_clock, den_setA_clock, wE, RE.len, NE.len, rv, av, nv]
        omega)
  obtain ⟨⟨-, h1, -⟩, h2⟩ := key
  exact ⟨h1, h2⟩

theorem Xloop_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d)
    (hz : σ.n nZ = 0) :
    vecOf (den O ω Xloop σ) aXs 0 = vecOf σ aXs 0 + vecOf σ aX8 0 ∧
    (den O ω Xloop σ).clock = σ.clock + 2 + d * 37 := by
  obtain ⟨h1, h2⟩ := loop_setA O ω kM nd nZ aXs (.add (av aXs nZ kM) (av aX8 nZ kM)) σ
    (fun k => σ.arr aXs k + σ.arr aX8 k) (by decide) (by
      intro j hj τ hi hA ha
      have hv : τ.arr aX8 = σ.arr aX8 := hA.arr aX8 (by decide)
      have hz' : τ.n nZ = σ.n nZ := hA.n nZ (by decide)
      simp only [RE.eval, eval_av, hv, hz', hi, hz, zero_add, ha]
      simp)
  rw [hz, hd] at h1
  rw [hd] at h2
  unfold Xloop
  refine ⟨?_, by rw [h2]; simp only [RE.len, av]⟩
  rw [vecOf_of_fill (σ := σ) (f := fun k => σ.arr aXs k + σ.arr aX8 k) (o := 0) h1]
  funext k
  simp [vecOf]

end NSI.PRCERT
end

section
open NondualStable.Optimization

namespace NSI.PRCERT

variable {d : ℕ}

noncomputable def Wt (n : ℕ) (s : MWState d) : ℝ := ∑ i ∈ Finset.range n, s.w i

noncomputable def cv (n : ℕ) (Cs : ℕ → Vec d × ℝ) (s : MWState d) : Vec d :=
  fun k => ∑ i ∈ Finset.range n, s.w i / Wt n s * (Cs i).1 k

theorem mwRound_w (n : ℕ) (Cs : ℕ → Vec d × ℝ) (a1 : Bool) (ex U η : ℝ) (s : MWState d) :
    (mwRound n Cs a1 ex U η s).w =
      fun i => s.w i * (1 + η * ((cutVal Cs i (lmo a1 ex (cv n Cs s)) - U) / 4)) := rfl

theorem mwRound_xs (n : ℕ) (Cs : ℕ → Vec d × ℝ) (a1 : Bool) (ex U η : ℝ) (s : MWState d) :
    (mwRound n Cs a1 ex U η s).xs = s.xs + lmo a1 ex (cv n Cs s) := rfl

theorem mwRound_db (n : ℕ) (Cs : ℕ → Vec d × ℝ) (a1 : Bool) (ex U η : ℝ) (s : MWState d) :
    (mwRound n Cs a1 ex U η s).dbest = max s.dbest
      (∑ i ∈ Finset.range n, s.w i / Wt n s * (Cs i).2 +
        dotV (cv n Cs s) (lmo a1 ex (cv n Cs s))) := rfl

theorem mw_arith (n d : ℕ) :
    n * 19 ≤ 19 * ((n + 1) * (d + 1)) ∧ d * (n * 43 + 23 + 3) ≤ 69 * ((n + 1) * (d + 1)) ∧
    n * 39 ≤ 39 * ((n + 1) * (d + 1)) ∧
    n * (40 * (d + 1) + 80 + 3) ≤ 123 * ((n + 1) * (d + 1)) ∧
    d * 37 + 250 * (d + 1) ≤ 287 * ((n + 1) * (d + 1)) := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem mwC_spec (O : Oracle d) (ω : Tape) (σ : HState d) {n : ℕ} {Cs : ℕ → Vec d × ℝ}
    {a1 : Bool} {ex U L η : ℝ} {K : ℕ} (hF : Fr σ n Cs a1 ex U L η K) (s : MWState d)
    (hw : ∀ i < n, σ.arr aW i = s.w i) (hx : vecOf σ aXs 0 = s.xs) (hdb : σ.r rDb = s.dbest) :
    (∀ i < n, (den O ω mwC σ).arr aW i = (mwRound n Cs a1 ex U η s).w i) ∧
    vecOf (den O ω mwC σ) aXs 0 = (mwRound n Cs a1 ex U η s).xs ∧
    (den O ω mwC σ).r rDb = (mwRound n Cs a1 ex U η s).dbest ∧
    (den O ω mwC σ).clock ≤ σ.clock + 1000 * ((n + 1) * (d + 1)) := by
  rw [mwC_eq]
  simp only [den_seqs_cons, den_seqs_nil]

  set σ1 := den O ω (.setR rW (.const 0)) σ with hσ1
  have hA1 : Agree (.setR rW (.const 0)) σ σ1 := agree_den O ω _ σ
  have F1 := hF.tr hA1 (by decide)
  have r1 : σ1.r rW = 0 := by simp [σ1, RE.eval]
  have k1 : σ1.clock = σ.clock + 3 := by simp [σ1, RE.len]

  obtain ⟨W2, k2⟩ := Wsum_spec O ω σ1 F1.base.z
  set σ2 := den O ω Wsum σ1 with hσ2
  have hA2 : Agree Wsum σ1 σ2 := agree_den O ω _ σ1
  have F2 := F1.tr hA2 (by decide)
  have a2 : σ2.arr aW = σ.arr aW := hA2.arr aW (by decide)
  have hW : σ2.r rW = Wt n s := by
    rw [W2, r1, zero_add, F1.sN, Wt]
    exact Finset.sum_congr rfl (fun i hi => hw i (Finset.mem_range.1 hi))

  obtain ⟨C3, k3⟩ := Cloop_spec O ω σ2 F2.base.d F2.base.z
  set σ3 := den O ω Cloop σ2 with hσ3
  have hA3 : Agree Cloop σ2 σ3 := agree_den O ω _ σ2
  have F3 := F2.tr hA3 (by decide)
  have a3 : σ3.arr aW = σ.arr aW := (hA3.arr aW (by decide)).trans a2
  have W3 : σ3.r rW = Wt n s := (hA3.r rW (by decide)).trans hW
  have c3 : vecOf σ3 aC 0 = cv n Cs s := by
    funext k
    rw [vecOf_apply, zero_add, C3 k.val k.isLt, F2.sN, hW, a2]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    rw [hw i hi', cuts_g F2.cuts hi' k.isLt]

  obtain ⟨L4, k4⟩ := lmoC_spec O ω σ3 F3.base F3.lmo
  set σ4 := den O ω lmoC σ3 with hσ4
  have hA4 : Agree lmoC σ3 σ4 := agree_den O ω _ σ3
  have F4 := F3.tr hA4 (by decide)
  rw [c3] at L4
  set x := lmo a1 ex (cv n Cs s) with hxdef
  have a4 : σ4.arr aW = σ.arr aW := (hA4.arr aW (by decide)).trans a3
  have W4 : σ4.r rW = Wt n s := (hA4.r rW (by decide)).trans W3
  have C4 : σ4.arr aC = σ3.arr aC := hA4.arr aC (by decide)

  set σ5 := den O ω (.setR rDv3 (.const 0)) σ4 with hσ5
  have hA5 : Agree (.setR rDv3 (.const 0)) σ4 σ5 := agree_den O ω _ σ4
  have F5 := F4.tr hA5 (by decide)
  have r5 : σ5.r rDv3 = 0 := by simp [σ5, RE.eval]
  have W5 : σ5.r rW = Wt n s := (hA5.r rW (by decide)).trans W4
  have k5 : σ5.clock = σ4.clock + 3 := by simp [σ5, RE.len]

  obtain ⟨D6, k6⟩ := Dloop_spec O ω σ5 F5.base.z
  set σ6 := den O ω Dloop σ5 with hσ6
  have hA6 : Agree Dloop σ5 σ6 := agree_den O ω _ σ5
  have F6 := F5.tr hA6 (by decide)
  have dv6 : σ6.r rDv3 = ∑ i ∈ Finset.range n, s.w i / Wt n s * (Cs i).2 := by
    rw [D6, r5, zero_add, F5.sN, W5]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have e1 : σ5.arr aW i = s.w i := by
      rw [show σ5.arr aW = σ.arr aW from a4]; exact hw i hi'
    rw [e1, (F5.cuts i hi').2]
  have C6 : vecOf σ6 aC 0 = cv n Cs s := by
    rw [← c3]; unfold vecOf
    rw [hA6.arr aC (by decide), show σ5.arr aC = σ4.arr aC from rfl, C4]
  have X6 : σ6.arr aX8 = σ4.arr aX8 := hA6.arr aX8 (by decide)

  obtain ⟨D7, k7⟩ := dotC_spec O ω aC nZ aX8 nZ rCx σ6 F6.base.d (by decide) (by decide)
  set σ7 := den O ω (dotC aC nZ aX8 nZ rCx) σ6 with hσ7
  have hA7 : Agree (dotC aC nZ aX8 nZ rCx) σ6 σ7 := agree_den O ω _ σ6
  have F7 := F6.tr hA7 (by decide)
  have x7 : σ7.r rCx = dotV (cv n Cs s) x := by
    rw [D7, F6.base.z, C6, ← L4]; unfold vecOf; rw [X6]
  have dv7 : σ7.r rDv3 = σ6.r rDv3 := hA7.r rDv3 (by decide)

  set σ8 := den O ω (.setR rDv3 (.add (rv rDv3) (rv rCx))) σ7 with hσ8
  have hA8 : Agree (.setR rDv3 (.add (rv rDv3) (rv rCx))) σ7 σ8 := agree_den O ω _ σ7
  have F8 := F7.tr hA8 (by decide)
  have dv8 : σ8.r rDv3 = ∑ i ∈ Finset.range n, s.w i / Wt n s * (Cs i).2 + dotV (cv n Cs s) x := by
    simp only [σ8, den_setR_r, Function.update_self, RE.eval, eval_rv, rv]
    rw [dv7, dv6, x7]
  have k8 : σ8.clock = σ7.clock + 7 := by simp [σ8, RE.len, rv]

  set σ9 := den O ω (.setN nIB (.const 0)) σ8 with hσ9
  have hA9 : Agree (.setN nIB (.const 0)) σ8 σ9 := agree_den O ω _ σ8
  have F9 := F8.tr hA9 (by decide)
  have b9 : σ9.n nIB = 0 := by simp [σ9, NE.eval]
  have k9 : σ9.clock = σ8.clock + 2 := by simp [σ9, NE.len]
  have a9 : σ9.arr aW = σ.arr aW := by
    rw [show σ9.arr aW = σ6.arr aW from (hA7.arr aW (by decide)),
      hA6.arr aW (by decide)]; exact a4
  have X9 : σ9.arr aX8 = σ4.arr aX8 := by
    rw [show σ9.arr aX8 = σ6.arr aX8 from (hA7.arr aX8 (by decide))]; exact X6
  have xs9 : σ9.arr aXs = σ.arr aXs := by
    rw [show σ9.arr aXs = σ6.arr aXs from (hA7.arr aXs (by decide)),
      hA6.arr aXs (by decide), show σ5.arr aXs = σ4.arr aXs from rfl,
      hA4.arr aXs (by decide), hA3.arr aXs (by decide), hA2.arr aXs (by decide)]; rfl
  have db9 : σ9.r rDb = σ.r rDb := by
    rw [show σ9.r rDb = σ7.r rDb from (hA8.r rDb (by decide)), hA7.r rDb (by decide),
      hA6.r rDb (by decide), hA5.r rDb (by decide), hA4.r rDb (by decide),
      hA3.r rDb (by decide), hA2.r rDb (by decide), hA1.r rDb (by decide)]
  have dv9 : σ9.r rDv3 = σ8.r rDv3 := rfl

  obtain ⟨U10, k10⟩ := Uloop_spec O ω σ9 F9.base.d F9.base.z b9
  set σ10 := den O ω Uloop σ9 with hσ10
  have hA10 : Agree Uloop σ9 σ10 := agree_den O ω _ σ9
  have F10 := F9.tr hA10 (by decide)
  have w10 : ∀ i < n, σ10.arr aW i = (mwRound n Cs a1 ex U η s).w i := by
    intro i hi
    rw [U10 i (by rw [F9.sN]; exact hi), mwRound_w, a9, hw i hi, F9.eta, F9.U,
      (F9.cuts i hi).1, (F9.cuts i hi).2]
    have : vecOf σ9 aX8 0 = x := by rw [← L4]; unfold vecOf; rw [X9]
    rw [this]; rfl
  have X10 : σ10.arr aX8 = σ4.arr aX8 := (hA10.arr aX8 (by decide)).trans X9
  have xs10 : σ10.arr aXs = σ.arr aXs := (hA10.arr aXs (by decide)).trans xs9
  have db10 : σ10.r rDb = σ.r rDb := (hA10.r rDb (by decide)).trans db9
  have dv10 : σ10.r rDv3 = σ8.r rDv3 := (hA10.r rDv3 (by decide)).trans dv9

  obtain ⟨Xs11, k11⟩ := Xloop_spec O ω σ10 F10.base.d F10.base.z
  set σ11 := den O ω Xloop σ10 with hσ11
  have hA11 : Agree Xloop σ10 σ11 := agree_den O ω _ σ10
  have w11 : ∀ i < n, σ11.arr aW i = (mwRound n Cs a1 ex U η s).w i := by
    intro i hi; rw [hA11.arr aW (by decide)]; exact w10 i hi
  have db11 : σ11.r rDb = s.dbest := by rw [hA11.r rDb (by decide), db10, hdb]
  have dv11 : σ11.r rDv3 = σ8.r rDv3 := (hA11.r rDv3 (by decide)).trans dv10
  have xs11 : vecOf σ11 aXs 0 = (mwRound n Cs a1 ex U η s).xs := by
    rw [Xs11, mwRound_xs, ← hx, ← L4.trans hxdef]
    unfold vecOf; rw [xs10, X10]

  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; exact w11 i hi
  · exact xs11
  · simp only [den_setR_r, Function.update_self, eval_maxE, eval_rv]
    rw [db11, dv11, dv8, mwRound_db]
  · simp only [den_setR_clock, maxE, RE.len, rv]
    rw [F1.sN] at k2
    rw [F5.sN] at k6
    rw [F9.sN] at k10
    rw [F2.sN] at k3
    obtain ⟨b1, b2, b3, b4, b5⟩ := mw_arith n d
    generalize (n + 1) * (d + 1) = M at *
    generalize n * 19 = t2 at *
    generalize d * (n * 43 + 23 + 3) = t3 at *
    generalize n * 39 = t6 at *
    generalize n * (40 * (d + 1) + 80 + 3) = t10 at *
    generalize d * 37 = t11 at *
    omega

end NSI.PRCERT
end

section
open NondualStable.Optimization

namespace NSI.PRCERT

variable {d : ℕ}

def Mb : Cmd := seqs [dotC aCg nIB aY nZ rCv,
  .setR rMo (maxE (rv rMo) (.add (av aCc iM nZ) (rv rCv))), .setN nIB (.add (nv nIB) (nv nd))]

theorem modelC_eq : modelC = seqs [dotC aCg nZ aY nZ rCv, .setR rMo (.add (av aCc nZ nZ) (rv rCv)),
    .setN nIB (.const 0), .loop iM sN Mb] := rfl

theorem vec_cut {σ τ : HState d} {n : ℕ} {Cs : ℕ → Vec d × ℝ} (hC : CutsOK σ n Cs)
    (hg : τ.arr aCg = σ.arr aCg) {j : ℕ} (hj : j < n) : vecOf τ aCg (j * d) = (Cs j).1 := by
  rw [← (hC j hj).1]; unfold vecOf; rw [hg]

theorem modelC_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d)
    (hz : σ.n nZ = 0) {n : ℕ} {Cs : ℕ → Vec d × ℝ} (hn : σ.n sN = n) (h1 : 1 ≤ n)
    (hC : CutsOK σ n Cs) :
    (den O ω modelC σ).r rMo = model n Cs (vecOf σ aY 0) ∧
    (den O ω modelC σ).clock ≤ σ.clock + 100 * ((n + 1) * (d + 1)) := by
  rw [modelC_eq]
  simp only [den_seqs_cons, den_seqs_nil]
  obtain ⟨D1, k1⟩ := dotC_spec O ω aCg nZ aY nZ rCv σ hd (by decide) (by decide)
  set ρ1 := den O ω (dotC aCg nZ aY nZ rCv) σ with hρ1
  have hA1 : Agree (dotC aCg nZ aY nZ rCv) σ ρ1 := agree_den O ω _ σ
  set y := vecOf σ aY 0 with hy
  set ρ2 := den O ω (.setR rMo (.add (av aCc nZ nZ) (rv rCv))) ρ1 with hρ2
  have m2 : ρ2.r rMo = cutVal Cs 0 y := by
    simp only [ρ2, den_setR_r, Function.update_self, RE.eval, eval_av, rv]
    have h0 : vecOf σ aCg 0 = (Cs 0).1 := by simpa using vec_cut hC rfl h1
    rw [D1, hz, hA1.n nZ (by decide), hz, hA1.arr aCc (by decide), (hC 0 h1).2, h0]
    rfl
  have k2 : ρ2.clock = ρ1.clock + 16 := by simp [ρ2, RE.len, av, rv]
  set ρ3 := den O ω (.setN nIB (.const 0)) ρ2 with hρ3
  have k3 : ρ3.clock = ρ2.clock + 2 := by simp [ρ3, NE.len]
  have n3 : ρ3.n = Function.update ρ1.n nIB 0 := rfl
  have a3 : ρ3.arr = ρ1.arr := rfl
  have s3 : ρ3.n sN = n := by
    rw [n3, Function.update_of_ne (by decide), hA1.n sN (by decide)]; exact hn
  obtain ⟨⟨e1, -⟩, e2⟩ := loop_gen O ω iM sN Mb ρ3
    (fun j τ => τ.r rMo = (List.range j).foldl (fun m i => max m (cutVal Cs i y)) (cutVal Cs 0 y) ∧
      τ.n nIB = j * d) (40 * (d + 1) + 40) (by decide)
    (by intro j τ τ' h hr _ hn'; rw [hr, hn' nIB (by decide)]; exact h)
    ⟨by simp only [List.range_zero, List.foldl_nil]; exact m2,
      by rw [n3, Function.update_self]; simp⟩
    (by
      intro j hj τ ⟨e1, e2⟩ hi hA
      rw [s3] at hj
      have hzτ : τ.n nZ = 0 := by
        rw [hA.n nZ (by decide), n3, Function.update_of_ne (by decide), hA1.n nZ (by decide)]
        exact hz
      have hdτ : τ.n nd = d := by
        rw [hA.n nd (by decide), n3, Function.update_of_ne (by decide), hA1.n nd (by decide)]
        exact hd
      have hgτ : τ.arr aCg = σ.arr aCg := by
        rw [hA.arr aCg (by decide), a3, hA1.arr aCg (by decide)]
      have hcτ : τ.arr aCc = σ.arr aCc := by
        rw [hA.arr aCc (by decide), a3, hA1.arr aCc (by decide)]
      have hyτ : τ.arr aY = σ.arr aY := by
        rw [hA.arr aY (by decide), a3, hA1.arr aY (by decide)]
      rw [Mb]
      simp only [den_seqs_cons, den_seqs_nil]
      obtain ⟨E1, q1⟩ := dotC_spec O ω aCg nIB aY nZ rCv τ hdτ (by decide) (by decide)
      set τ1 := den O ω (dotC aCg nIB aY nZ rCv) τ with hτ1
      have hB1 : Agree (dotC aCg nIB aY nZ rCv) τ τ1 := agree_den O ω _ τ
      have cv1 : τ1.r rCv = dotV (Cs j).1 y := by
        rw [E1, e2, hzτ, vec_cut hC hgτ hj]
        congr 1; show vecOf τ aY 0 = vecOf σ aY 0; unfold vecOf; rw [hyτ]
      have mo1 : τ1.r rMo = τ.r rMo := hB1.r rMo (by decide)
      have i1 : τ1.n iM = j := by rw [hB1.n iM (by decide)]; exact hi
      have z1 : τ1.n nZ = 0 := by rw [hB1.n nZ (by decide)]; exact hzτ
      have c1 : τ1.arr aCc = σ.arr aCc := by rw [hB1.arr aCc (by decide)]; exact hcτ
      have b1 : τ1.n nIB = j * d := by rw [hB1.n nIB (by decide)]; exact e2
      have d1 : τ1.n nd = d := by rw [hB1.n nd (by decide)]; exact hdτ
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [den_setN_r, den_setR_r, Function.update_self, eval_maxE, RE.eval, eval_av,
          eval_rv]
        rw [List.range_succ, List.foldl_append, ← e1]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [mo1, cv1, i1, z1, c1, add_zero, (hC j hj).2]
        rfl
      · simp only [den_setN_n, Function.update_self, NE.eval, nv, den_setR_n, b1, d1]; ring
      · simp only [den_setN_clock, den_setR_clock, maxE, RE.len, NE.len, rv, av, nv]
        omega)
  rw [s3] at e1 e2
  refine ⟨e1, ?_⟩
  have : n * (40 * (d + 1) + 40 + 3) + 40 * (d + 1) + 20 ≤ 100 * ((n + 1) * (d + 1)) := by
    nlinarith
  omega

def I1 : Cmd := .loop iM sN (.setA aW iM nZ (.const 1))
def I2 : Cmd := .loop kM nd (.setA aXs nZ kM (.const 0))
def I5 : Cmd := .loop kM nd (.setA aY nZ kM (.mul (.div (.const 1) (.ofNat nK1)) (av aXs nZ kM)))

theorem certC_eq : certC = seqs [I1, I2, .setR rDb (rv sLower), .loop tM nK1 mwC, I5, modelC,
    .setR rCrUp (rv rMo), .setR rCrLow (rv rDb)] := rfl

noncomputable def it (n : ℕ) (Cs : ℕ → Vec d × ℝ) (a1 : Bool) (ex U L η : ℝ) (j : ℕ) :
    MWState d :=
  (mwRound n Cs a1 ex U η)^[j] ⟨fun _ => 1, 0, L⟩

theorem cert_eq (n : ℕ) (Cs : ℕ → Vec d × ℝ) (a1 : Bool) (ex U L η : ℝ) (K : ℕ) :
    cert n Cs a1 ex U L η K = ((it n Cs a1 ex U L η K).dbest,
      model n Cs ((1 / (K : ℝ)) • (it n Cs a1 ex U L η K).xs),
      (1 / (K : ℝ)) • (it n Cs a1 ex U L η K).xs) := rfl

theorem certC_main (O : Oracle d) (ω : Tape) (σ : HState d) {n : ℕ} {Cs : ℕ → Vec d × ℝ}
    {a1 : Bool} {ex U L η : ℝ} {K : ℕ} (hF : Fr σ n Cs a1 ex U L η K) (h1 : 1 ≤ n) :
    (den O ω certC σ).r rCrLow = (cert n Cs a1 ex U L η K).1 ∧
    (den O ω certC σ).r rCrUp = (cert n Cs a1 ex U L η K).2.1 ∧
    vecOf (den O ω certC σ) aY 0 = (cert n Cs a1 ex U L η K).2.2 ∧
    (den O ω certC σ).clock ≤ σ.clock + n * 15 + d * 15 +
      K * (1000 * ((n + 1) * (d + 1)) + 3) + d * 34 + 100 * ((n + 1) * (d + 1)) + 20 := by
  rw [certC_eq, cert_eq]
  simp only [den_seqs_cons, den_seqs_nil, I1, I2, I5]

  obtain ⟨w1, -, k1⟩ := loop_fill O ω iM sN (.setA aW iM nZ (.const 1)) aW σ (fun _ => 1) 12
    (by decide) (by
      intro j _ τ hi hA _ _
      have hz : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact hF.base.z
      simp only [den_setA_arr, den_setA_clock, Function.update_self, hi, hz, add_zero, RE.eval,
        RE.len]
      exact ⟨trivial, le_rfl⟩)
  set τ1 := den O ω (.loop iM sN (.setA aW iM nZ (.const 1))) σ with hτ1
  have hA1 : Agree I1 σ τ1 := agree_den O ω _ σ
  have F1 := hF.tr hA1 (by decide)
  rw [hF.sN] at w1 k1

  obtain ⟨x2, -, k2⟩ := loop_fill O ω kM nd (.setA aXs nZ kM (.const 0)) aXs τ1 (fun _ => 0) 12
    (by decide) (by
      intro j _ τ hi hA _ _
      have hz : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact F1.base.z
      simp only [den_setA_arr, den_setA_clock, Function.update_self, hi, hz, zero_add, RE.eval,
        RE.len]
      exact ⟨trivial, le_rfl⟩)
  set τ2 := den O ω (.loop kM nd (.setA aXs nZ kM (.const 0))) τ1 with hτ2
  have hA2 : Agree I2 τ1 τ2 := agree_den O ω _ τ1
  have F2 := F1.tr hA2 (by decide)
  rw [F1.base.d] at x2 k2
  have w2 : ∀ m < n, τ2.arr aW m = 1 := by
    intro m hm; rw [hA2.arr aW (by decide)]; exact w1 m hm

  set τ3 := den O ω (.setR rDb (rv sLower)) τ2 with hτ3
  have hA3 : Agree (.setR rDb (rv sLower)) τ2 τ3 := agree_den O ω _ τ2
  have F3 := F2.tr hA3 (by decide)
  have k3 : τ3.clock = τ2.clock + 4 := by simp [τ3, RE.len, rv]
  have P3 : (∀ i < n, τ3.arr aW i = (it n Cs a1 ex U L η 0).w i) ∧
      vecOf τ3 aXs 0 = (it n Cs a1 ex U L η 0).xs ∧ τ3.r rDb = (it n Cs a1 ex U L η 0).dbest := by
    refine ⟨fun i hi => w2 i hi, ?_, ?_⟩
    · funext k; simp only [vecOf_apply, zero_add, it, Function.iterate_zero, id, Pi.zero_apply]
      exact x2 k.val k.isLt
    · simp only [τ3, den_setR_r, Function.update_self, eval_rv, it, Function.iterate_zero, id]
      exact F2.L

  obtain ⟨⟨w4, xs4, db4⟩, k4⟩ := loop_gen O ω tM nK1 mwC τ3
    (fun j τ => (∀ i < n, τ.arr aW i = (it n Cs a1 ex U L η j).w i) ∧
      vecOf τ aXs 0 = (it n Cs a1 ex U L η j).xs ∧ τ.r rDb = (it n Cs a1 ex U L η j).dbest)
    (1000 * ((n + 1) * (d + 1))) (by decide)
    (by
      intro j τ τ' h hr ha _
      refine ⟨fun i hi => by rw [ha]; exact h.1 i hi, by unfold vecOf; rw [ha]; exact h.2.1,
        by rw [hr]; exact h.2.2⟩)
    P3
    (by
      intro j _ τ ⟨e1, e2, e3⟩ _ hA
      have Fτ := F3.tr hA (by decide)
      obtain ⟨m1, m2, m3, m4⟩ := mwC_spec O ω τ Fτ _ e1 e2 e3
      refine ⟨⟨?_, ?_, ?_⟩, m4⟩
      · intro i hi; rw [m1 i hi, it, it, Function.iterate_succ_apply']
      · rw [m2, it, it, Function.iterate_succ_apply']
      · rw [m3, it, it, Function.iterate_succ_apply'])
  set τ4 := den O ω (.loop tM nK1 mwC) τ3 with hτ4
  have hA4 : Agree (.loop tM nK1 mwC) τ3 τ4 := agree_den O ω _ τ3
  have F4 := F3.tr hA4 (by decide)
  rw [F3.K] at w4 xs4 db4 k4

  obtain ⟨y5, -, k5⟩ := loop_fill O ω kM nd
    (.setA aY nZ kM (.mul (.div (.const 1) (.ofNat nK1)) (av aXs nZ kM))) aY τ4
    (fun k => 1 / (K : ℝ) * τ4.arr aXs k) 31 (by decide) (by
      intro j _ τ hi hA _ _
      have hz : τ.n nZ = 0 := by rw [hA.n nZ (by decide)]; exact F4.base.z
      have hK : τ.n nK1 = K := by rw [hA.n nK1 (by decide)]; exact F4.K
      have hx : τ.arr aXs = τ4.arr aXs := hA.arr aXs (by decide)
      simp only [den_setA_arr, den_setA_clock, Function.update_self, hi, hz, zero_add, RE.eval,
        eval_av, hK, hx, RE.len, av]
      exact ⟨trivial, by omega⟩)
  set τ5 := den O ω (.loop kM nd
    (.setA aY nZ kM (.mul (.div (.const 1) (.ofNat nK1)) (av aXs nZ kM)))) τ4 with hτ5
  have hA5 : Agree I5 τ4 τ5 := agree_den O ω _ τ4
  have F5 := F4.tr hA5 (by decide)
  rw [F4.base.d] at y5 k5
  have yv : vecOf τ5 aY 0 = (1 / (K : ℝ)) • (it n Cs a1 ex U L η K).xs := by
    funext k
    rw [vecOf_apply, zero_add, y5 k.val k.isLt, Pi.smul_apply, smul_eq_mul, ← xs4, vecOf_apply,
      zero_add]
  have db5 : τ5.r rDb = (it n Cs a1 ex U L η K).dbest := by
    rw [hA5.r rDb (by decide)]; exact db4

  obtain ⟨mo6, k6⟩ := modelC_spec O ω τ5 F5.base.d F5.base.z F5.sN h1 F5.cuts
  set τ6 := den O ω modelC τ5 with hτ6
  have hA6 : Agree modelC τ5 τ6 := agree_den O ω _ τ5
  have db6 : τ6.r rDb = (it n Cs a1 ex U L η K).dbest := by
    rw [hA6.r rDb (by decide)]; exact db5
  have y6 : vecOf τ6 aY 0 = (1 / (K : ℝ)) • (it n Cs a1 ex U L η K).xs := by
    rw [← yv]; unfold vecOf; rw [hA6.arr aY (by decide)]
  rw [yv] at mo6
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [den_setR_r, Function.update_self, eval_rv]
    rw [Function.update_of_ne (by decide)]; exact db6
  · simp only [den_setR_r, Function.update_self, eval_rv]
    rw [Function.update_of_ne (by decide)]; exact mo6
  · exact y6
  · simp only [den_setR_clock, RE.len, rv]
    have k6' : τ6.clock ≤ τ5.clock + 100 * ((n + 1) * (d + 1)) := k6
    generalize 100 * ((n + 1) * (d + 1)) = M1 at *
    generalize K * (1000 * ((n + 1) * (d + 1)) + 3) = M2 at *
    omega

theorem cert_arith (n d K Q : ℕ) (hn : n ≤ Q) (hd : d ≤ Q) (hK : K ≤ Q) :
    n * 15 + d * 15 + K * (1000 * ((n + 1) * (d + 1)) + 3) + d * 34 +
      100 * ((n + 1) * (d + 1)) + 20 ≤ 2000 * (Q + 1) ^ 3 := by
  have hM : (n + 1) * (d + 1) ≤ (Q + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hP : 1 ≤ (Q + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : (Q + 1) ^ 3 = (Q + 1) * (Q + 1) ^ 2 := by ring
  have hX : K * (1000 * ((n + 1) * (d + 1)) + 3) ≤ (Q + 1) * (1003 * (Q + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [h3]
  generalize (Q + 1) ^ 2 = P at *
  generalize (n + 1) * (d + 1) = M at *
  generalize K * (1000 * M + 3) = X at *
  nlinarith

end NSI.PRCERT

namespace NSI

theorem certC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (n : ℕ)
    (Cs : ℕ → Vec d × ℝ) (Q : ℕ) (a1 : Bool) (ex η : ℝ) (K1 : ℕ), Base σ → d ≤ Q → n ≤ Q →
    1 ≤ n → K1 ≤ Q → σ.n sN = n → CutsOK σ n Cs → LMOok σ a1 ex → σ.r pEtaMW = η →
    σ.n nK1 = K1 →
    (den O ω certC σ).r rCrLow = (cert n Cs a1 ex (σ.r sUpper) (σ.r sLower) η K1).1 ∧
    (den O ω certC σ).r rCrUp = (cert n Cs a1 ex (σ.r sUpper) (σ.r sLower) η K1).2.1 ∧
    vecOf (den O ω certC σ) aY 0 = (cert n Cs a1 ex (σ.r sUpper) (σ.r sLower) η K1).2.2 ∧
    (den O ω certC σ).clock ≤ σ.clock + C * (Q + 1) ^ k := by
  refine ⟨2000, 3, ?_⟩
  intro d O ω σ n Cs Q a1 ex η K1 hb hdQ hnQ h1 hKQ hsN hC hl heta hK
  have hF : PRCERT.Fr σ n Cs a1 ex (σ.r sUpper) (σ.r sLower) η K1 :=
    ⟨hb, hsN, hC, hl, rfl, rfl, heta, hK⟩
  obtain ⟨e1, e2, e3, e4⟩ := PRCERT.certC_main O ω σ hF h1
  refine ⟨e1, e2, e3, ?_⟩
  have := PRCERT.cert_arith n d K1 Q hnQ hdQ hKQ
  omega

end NSI
end


