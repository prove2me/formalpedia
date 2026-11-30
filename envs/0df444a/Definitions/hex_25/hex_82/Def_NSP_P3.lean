-- Prove2me | Definitions.hex_25.hex_82.Def_NSP_P3
-- name    : NSP_P3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:20:23.477057+00:00
-- url     : https://prove2.me/theorems/258201d1-610b-54d6-b0e9-8ea5d36fe710
-- title:
--   NSP program unit 3: penalty and subgradient solver routines
-- statement:
--   Support library for the Nondual Stable Movement mission (program side, unit 3). It verifies the high-level routines evaluating the penalized lifted objective, constraint violation and a subgradient, and the projected-subgradient solver with Slater repair, showing that each routine computes exactly the corresponding function of the abstract algorithm within an explicit operation budget.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_4e.hex_02.Def_NSP_P1

section
open NondualStable.Optimization

namespace NSI.PHI

variable {d : ℕ}

def LN : List (Fin NN) :=
  [nd, nZ, sN, nJB, nNa, nD, nNaMD, nNb, nNbMD, nTDMnb, nLp1, nL, nOne, nLm1, nTwo, nK2]
def LR : List (Fin NR) := [pR1, pRb, pMu, pEta, pRho, pM, pStep, pSig, pThr, rH]
def LA : List (Fin NA) := [aU, aV, aGB, aCg, aCc]

def keeps (c : Cmd) : Bool :=
  LN.all (fun i => !c.wN i) && LR.all (fun x => !c.wR x) && LA.all (fun A => !c.wA A)

structure RO (σ τ : HState d) : Prop where
  n : ∀ i ∈ LN, τ.n i = σ.n i
  r : ∀ x ∈ LR, τ.r x = σ.r x
  a : ∀ A ∈ LA, τ.arr A = σ.arr A

theorem RO.refl (σ : HState d) : RO σ σ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem RO.agree {c : Cmd} {σ τ υ : HState d} (h : RO σ τ) (hA : Agree c τ υ)
    (hk : keeps c = true) : RO σ υ := by
  simp only [keeps, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  exact ⟨fun i hi => (hA.n i (h1 i hi)).trans (h.n i hi),
    fun x hx => (hA.r x (h2 x hx)).trans (h.r x hx),
    fun A hA' => (hA.arr A (h3 A hA')).trans (h.a A hA')⟩

theorem RO.den (O : Oracle d) (ω : Tape) {c : Cmd} {σ τ : HState d} (h : RO σ τ)
    (hk : keeps c = true) : RO σ (den O ω c τ) := h.agree (agree_den O ω c τ) hk

theorem RO.vec {σ τ : HState d} (h : RO σ τ) (A : Fin NA) (hA : A ∈ LA) (o : ℕ) :
    vecOf τ A o = vecOf σ A o := by
  unfold vecOf; rw [h.a A hA]

theorem etr {σ τ : HState d} {p q : Fin NN} {e : ℝ} (h : ExpR σ p q e)
    (hp : τ.n p = σ.n p) (hq : τ.n q = σ.n q) : ExpR τ p q e :=
  ⟨by rw [hq]; exact h.pos, by rw [hp, hq]; exact h.eq⟩

theorem RO.spok {σ τ : HState d} {P : SP} (h : RO σ τ) (hP : SPok σ P) : SPok τ P where
  a := etr hP.a (h.n _ (by decide)) (h.n _ (by decide))
  ai := etr hP.ai (h.n _ (by decide)) (h.n _ (by decide))
  am1 := etr hP.am1 (h.n _ (by decide)) (h.n _ (by decide))
  b := etr hP.b (h.n _ (by decide)) (h.n _ (by decide))
  bi := etr hP.bi (h.n _ (by decide)) (h.n _ (by decide))
  bm1 := etr hP.bm1 (h.n _ (by decide)) (h.n _ (by decide))
  b2m := etr hP.b2m (h.n _ (by decide)) (h.n _ (by decide))
  s := etr hP.s (h.n _ (by decide)) (h.n _ (by decide))
  si := etr hP.si (h.n _ (by decide)) (h.n _ (by decide))
  sm1 := etr hP.sm1 (h.n _ (by decide)) (h.n _ (by decide))
  s2m := etr hP.s2m (h.n _ (by decide)) (h.n _ (by decide))
  one := etr hP.one (h.n _ (by decide)) (h.n _ (by decide))
  half := etr hP.half (h.n _ (by decide)) (h.n _ (by decide))
  R1 := (h.r _ (by decide)).trans hP.R1
  Rb := (h.r _ (by decide)).trans hP.Rb
  mu := (h.r _ (by decide)).trans hP.mu
  eta := (h.r _ (by decide)).trans hP.eta
  rho := (h.r _ (by decide)).trans hP.rho
  M := (h.r _ (by decide)).trans hP.M
  step := (h.r _ (by decide)).trans hP.step
  sig := (h.r _ (by decide)).trans hP.sig
  thr := (h.r _ (by decide)).trans hP.thr
  K := (h.n _ (by decide)).trans hP.K

theorem RO.cuts {σ τ : HState d} {n : ℕ} {Cs : ℕ → Vec d × ℝ} (h : RO σ τ) (hC : CutsOK σ n Cs) :
    CutsOK τ n Cs := fun i hi =>
  ⟨by rw [h.vec aCg (by decide)]; exact (hC i hi).1, by rw [h.a aCc (by decide)]; exact (hC i hi).2⟩

theorem ExpR.one_one {σ : HState d} (h : ExpR σ nOne nOne 1) : ExpR σ nOne nOne (1 / 1) := by
  rw [one_div_one]; exact h

theorem addUV_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    vecOf (den O ω addUV σ) aX 0 = vecOf σ aU 0 + vecOf σ aV 0 ∧
    (den O ω addUV σ).clock = σ.clock + 2 + d * 37 := by
  obtain ⟨h1, h2⟩ := loop_setA O ω kP nd nZ aX (.add (av aU nZ kP) (av aV nZ kP)) σ
    (fun k => σ.arr aU k + σ.arr aV k) (by decide) (by
      intro j hj τ hi hA _
      have hu : τ.arr aU = σ.arr aU := hA.arr aU (by decide)
      have hv : τ.arr aV = σ.arr aV := hA.arr aV (by decide)
      have hz' : τ.n nZ = σ.n nZ := hA.n nZ (by decide)
      simp only [RE.eval, eval_av, hu, hv, hz', hi, hz, zero_add])
  rw [hz, hd] at h1
  rw [hd] at h2
  refine ⟨?_, h2⟩
  have h1' : (den O ω addUV σ).arr aX =
      fun m => if 0 ≤ m ∧ m < 0 + d then (fun k => σ.arr aU k + σ.arr aV k) (m - 0)
        else σ.arr aX m := h1
  rw [vecOf_of_fill (σ := σ) (f := fun k => σ.arr aU k + σ.arr aV k) (o := 0) h1']
  funext k
  simp [vecOf]

theorem qbound {d n Q : ℕ} (hd : d ≤ Q) (hn : n ≤ Q) :
    1 ≤ (Q + 1) ^ 2 ∧ d + 1 ≤ (Q + 1) ^ 2 ∧ n * (d + 1) ≤ (Q + 1) ^ 2 ∧
      d * (n + 1) ≤ (Q + 1) ^ 2 := by
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

def phB : Cmd := seqs [dotC aCg nIB aX nZ rCv, .setR rS (.add (rv rS) (posE (cutMinusH iP))),
  .setN nIB (.add (nv nIB) (nv nd))]
def phL : Cmd := .loop iP sN phB
def phPen : RE := .add (.add (posE (.sub (rv rN1u) (rv pR1))) (posE (.sub (rv rNbv) (rv pRb))))
  (posE (.sub (rv rNaX) (.const 1)))
def phFin : RE := .add (.sub (.add (.div (.mul (rv rNbv) (rv rNbv)) (.const 2))
    (.mul (.div (rv pMu) (.const 2)) (.mul (rv rNsu) (rv rNsu)))) (.mul (rv pEta) (rv rDgu)))
  (.mul (rv pM) (rv rPen))

theorem PhiC_eq : PhiC = seqs [addUV, nrmC aV nZ nNb nD nD nNb rNbv,
    nrmC aU nZ nLp1 nL nL nLp1 rNsu, dotC aGB nJB aU nZ rDgu, nrmC aU nZ nOne nOne nOne nOne rN1u,
    nrmC aX nZ nNa nD nD nNa rNaX, .setR rPen phPen, .setR rS (.const 0), .setN nIB (.const 0),
    phL, .setR rPen (.add (rv rPen) (rv rS)), .setR rPhi phFin] := rfl

theorem phL_spec (O : Oracle d) (ω : Tape) (τ0 : HState d) (n : ℕ) (Cs : ℕ → Vec d × ℝ)
    (x : Vec d) (hd : τ0.n nd = d) (hz : τ0.n nZ = 0) (hn : τ0.n sN = n) (hC : CutsOK τ0 n Cs)
    (hx : vecOf τ0 aX 0 = x) (hS : τ0.r rS = 0) (hI : τ0.n nIB = 0) :
    (den O ω phL τ0).r rS = ∑ i ∈ Finset.range n, posP (cutVal Cs i x - τ0.r rH) ∧
    (den O ω phL τ0).clock ≤ τ0.clock + 2 + n * (100 * (d + 1)) := by
  obtain ⟨τ, ⟨h1, h2, h3⟩, -, -, hden⟩ := loop_rule O ω iP sN phB τ0
    (fun j τ => τ.r rS = ∑ i ∈ Finset.range j, posP (cutVal Cs i x - τ0.r rH) ∧
      τ.n nIB = j * d ∧ τ.clock ≤ τ0.clock + 1 + j * (100 * (d + 1)))
    (by decide)
    (by
      refine ⟨by simpa [loopInit] using hS, ?_, by simp [loopInit]⟩
      show Function.update τ0.n iP 0 nIB = 0 * d
      rw [Function.update_of_ne (by decide), hI, zero_mul])
    (by
      intro j hj τ ⟨h1, h2, h3⟩ hi hA
      have hj' : j < n := hn ▸ hj
      set τ1 : HState d := {τ with clock := τ.clock + 1} with hτ1
      set τa := den O ω (dotC aCg nIB aX nZ rCv) τ1 with hτa
      set τb := den O ω (.setR rS (.add (rv rS) (posE (cutMinusH iP)))) τa with hτb
      set τc := den O ω (.setN nIB (.add (nv nIB) (nv nd))) τb with hτc
      have e : loopStep O ω iP phB τ =
          {τc with n := Function.update τc.n iP (τc.n iP + 1), clock := τc.clock + 2} := rfl
      rw [e]
      have hd1 : τ1.n nd = d := (hA.n nd (by decide)).trans hd
      have hz1 : τ1.n nZ = 0 := (hA.n nZ (by decide)).trans hz
      have hI1 : τ1.n nIB = j * d := h2
      have hg1 : vecOf τ1 aCg (j * d) = (Cs j).1 := by
        have : τ1.arr aCg = τ0.arr aCg := hA.arr aCg (by decide)
        unfold vecOf; rw [this]; exact (hC j hj').1
      have hx1 : vecOf τ1 aX 0 = x := by
        have : τ1.arr aX = τ0.arr aX := hA.arr aX (by decide)
        unfold vecOf; rw [this]; exact hx
      obtain ⟨hdot, hdotc⟩ := dotC_spec O ω aCg nIB aX nZ rCv τ1 hd1 (by decide) (by decide)
      have hcv : τa.r rCv = dotV (Cs j).1 x := by
        rw [hτa, hdot, hI1, hz1, hg1, hx1]
      have haS : τa.r rS = τ.r rS := den_r O ω (by decide) τ1
      have haP : τa.n iP = j := (den_n O ω (by decide) τ1).trans hi
      have haZ : τa.n nZ = 0 := (den_n O ω (by decide) τ1).trans hz1
      have haI : τa.n nIB = j * d := (den_n O ω (by decide) τ1).trans hI1
      have haD : τa.n nd = d := (den_n O ω (by decide) τ1).trans hd1
      have haC : τa.arr aCc = τ0.arr aCc :=
        (den_arr O ω (by decide) τ1).trans (hA.arr aCc (by decide))
      have haH : τa.r rH = τ0.r rH := (den_r O ω (by decide) τ1).trans (hA.r rH (by decide))
      refine ⟨?_, ?_, ?_⟩
      · show τb.r rS = _
        rw [hτb, den_setR_r, Function.update_self]
        simp only [RE.eval, eval_rv, eval_posE, cutMinusH, eval_av]
        rw [haS, h1, haP, haZ, haC, hcv, haH, add_zero, (hC j hj').2, Finset.sum_range_succ]
        rfl
      · show Function.update τc.n iP (τc.n iP + 1) nIB = (j + 1) * d
        rw [Function.update_of_ne (by decide), hτc, den_setN_n, Function.update_self]
        simp only [NE.eval, nv]
        show τa.n nIB + τa.n nd = _
        rw [haI, haD]; ring
      · show τc.clock + 2 ≤ _
        have hcl : τc.clock = τa.clock + 47 := by
          rw [hτc, den_setN_clock, hτb, den_setR_clock]; rfl
        have hb : τa.clock ≤ τ.clock + 1 + 40 * (d + 1) := hdotc
        rw [hcl, Nat.succ_mul]
        omega)
  rw [hn] at h1 h3
  rw [show den O ω phL τ0 = {τ with clock := τ.clock + 1} from hden]
  exact ⟨h1, by show τ.clock + 1 ≤ _; omega⟩

theorem clk_phi {c0 c1 c2 c3 c4 c5 c6 c9 c10 d n W : ℕ} (h1 : c1 = c0 + 2 + d * 37)
    (h2 : c2 ≤ c1 + 60 * (d + 1)) (h3 : c3 ≤ c2 + 60 * (d + 1)) (h4 : c4 ≤ c3 + 40 * (d + 1))
    (h5 : c5 ≤ c4 + 60 * (d + 1)) (h6 : c6 ≤ c5 + 60 * (d + 1)) (h9 : c9 = c6 + 49)
    (h10 : c10 ≤ c9 + 2 + n * (100 * (d + 1))) (hW1 : d + 1 ≤ W) (hW : n * (100 * (d + 1)) ≤ 100 * W) :
    c10 + 7 + 40 + 2 ≤ c0 + 1000 * W := by
  omega

theorem PhiC_main (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP) (n : ℕ)
    (Cs : ℕ → Vec d × ℝ) (Q : ℕ) (hB : Base σ) (hP : SPok σ P) (hdQ : d ≤ Q) (hnQ : n ≤ Q)
    (hn : σ.n sN = n) (hC : CutsOK σ n Cs) :
    (den O ω PhiC σ).r rPhi =
      Phi P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) (vecOf σ aU 0) (vecOf σ aV 0) ∧
    (den O ω PhiC σ).clock ≤ σ.clock + 1000 * (Q + 1) ^ 2 := by
  rw [PhiC_eq]
  simp only [den_seqs_cons, den_seqs_nil]
  set u := vecOf σ aU 0 with hu
  set v := vecOf σ aV 0 with hv
  set g := vecOf σ aGB (σ.n nJB) with hg
  set σ1 := den O ω addUV σ with h1
  set σ2 := den O ω (nrmC aV nZ nNb nD nD nNb rNbv) σ1 with h2
  set σ3 := den O ω (nrmC aU nZ nLp1 nL nL nLp1 rNsu) σ2 with h3
  set σ4 := den O ω (dotC aGB nJB aU nZ rDgu) σ3 with h4
  set σ5 := den O ω (nrmC aU nZ nOne nOne nOne nOne rN1u) σ4 with h5
  set σ6 := den O ω (nrmC aX nZ nNa nD nD nNa rNaX) σ5 with h6
  set σ7 := den O ω (.setR rPen phPen) σ6 with h7
  set σ8 := den O ω (.setR rS (.const 0)) σ7 with h8
  set σ9 := den O ω (.setN nIB (.const 0)) σ8 with h9
  set σ10 := den O ω phL σ9 with h10
  set σ11 := den O ω (.setR rPen (.add (rv rPen) (rv rS))) σ10 with h11
  have R1 : RO σ σ1 := (RO.refl σ).den O ω (by decide)
  have R2 : RO σ σ2 := R1.den O ω (by decide)
  have R3 : RO σ σ3 := R2.den O ω (by decide)
  have R4 : RO σ σ4 := R3.den O ω (by decide)
  have R5 : RO σ σ5 := R4.den O ω (by decide)
  have R9 : RO σ σ9 := ((((R5.den O ω (c := nrmC aX nZ nNa nD nD nNa rNaX) (by decide)).den O ω
    (c := .setR rPen phPen) (by decide)).den O ω (c := .setR rS (.const 0)) (by decide)).den O ω
    (c := .setN nIB (.const 0)) (by decide))
  have hd : σ.n nd = d := hB.d
  have hz : σ.n nZ = 0 := hB.z

  obtain ⟨hx1, hc1⟩ := addUV_spec O ω σ hd hz

  obtain ⟨q2, c2⟩ := nrmC_spec O ω aV nZ nNb nD nD nNb rNbv σ1 P.b
    ((R1.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R1.spok hP).b (R1.spok hP).bi
  have f2 : σ2.r rNbv = nrm P.b v := by
    rw [h2, q2, (R1.n nZ (by decide)).trans hz, R1.vec aV (by decide)]

  obtain ⟨q3, c3⟩ := nrmC_spec O ω aU nZ nLp1 nL nL nLp1 rNsu σ2 P.s
    ((R2.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R2.spok hP).s (R2.spok hP).si
  have f3 : σ3.r rNsu = nrm P.s u := by
    rw [h3, q3, (R2.n nZ (by decide)).trans hz, R2.vec aU (by decide)]

  obtain ⟨q4, c4⟩ := dotC_spec O ω aGB nJB aU nZ rDgu σ3 ((R3.n nd (by decide)).trans hd)
    (by decide) (by decide)
  have f4 : σ4.r rDgu = dotV g u := by
    rw [h4, q4, (R3.n nZ (by decide)).trans hz, R3.vec aU (by decide), R3.n nJB (by decide),
      R3.vec aGB (by decide)]

  obtain ⟨q5, c5⟩ := nrmC_spec O ω aU nZ nOne nOne nOne nOne rN1u σ4 1
    ((R4.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R4.spok hP).one (ExpR.one_one (R4.spok hP).one)
  have f5 : σ5.r rN1u = nrm 1 u := by
    rw [h5, q5, (R4.n nZ (by decide)).trans hz, R4.vec aU (by decide)]

  obtain ⟨q6, c6⟩ := nrmC_spec O ω aX nZ nNa nD nD nNa rNaX σ5 P.a
    ((R5.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R5.spok hP).a (R5.spok hP).ai
  have hx5 : vecOf σ5 aX 0 = u + v := by
    have : σ5.arr aX = σ1.arr aX := by
      rw [h5, den_arr O ω (by decide), h4, den_arr O ω (by decide), h3, den_arr O ω (by decide),
        h2, den_arr O ω (by decide)]
    unfold vecOf; rw [this]; exact hx1
  have f6 : σ6.r rNaX = nrm P.a (u + v) := by
    rw [h6, q6, (R5.n nZ (by decide)).trans hz, hx5]

  have g2 : σ6.r rNbv = nrm P.b v := by
    rw [← f2, h6, den_r O ω (by decide), h5, den_r O ω (by decide), h4, den_r O ω (by decide),
      h3, den_r O ω (by decide)]
  have g3 : σ6.r rNsu = nrm P.s u := by
    rw [← f3, h6, den_r O ω (by decide), h5, den_r O ω (by decide), h4, den_r O ω (by decide)]
  have g4 : σ6.r rDgu = dotV g u := by
    rw [← f4, h6, den_r O ω (by decide), h5, den_r O ω (by decide)]
  have g5 : σ6.r rN1u = nrm 1 u := by
    rw [← f5, h6, den_r O ω (by decide)]
  have R6 : RO σ σ6 := R5.den O ω (by decide)
  have f7 : σ7.r rPen = posP (nrm 1 u - P.R1) + posP (nrm P.b v - P.Rb) +
      posP (nrm P.a (u + v) - 1) := by
    rw [h7, den_setR_r, Function.update_self]
    simp only [phPen, RE.eval, eval_rv, eval_posE]
    rw [g5, g2, f6, (R6.spok hP).R1, (R6.spok hP).Rb]

  have hx9 : vecOf σ9 aX 0 = u + v := by
    have : σ9.arr aX = σ5.arr aX := by
      rw [h9, den_arr O ω (by decide), h8, den_arr O ω (by decide), h7, den_arr O ω (by decide),
        h6, den_arr O ω (by decide)]
    unfold vecOf; rw [this]; exact hx5
  have hS9 : σ9.r rS = 0 := by
    rw [h9, den_r O ω (by decide), h8, den_setR_r, Function.update_self]; rfl
  have hI9 : σ9.n nIB = 0 := by
    rw [h9, den_setN_n, Function.update_self]; rfl
  obtain ⟨q10, c10⟩ := phL_spec O ω σ9 n Cs (u + v) ((R9.n nd (by decide)).trans hd)
    ((R9.n nZ (by decide)).trans hz) ((R9.n sN (by decide)).trans hn) (R9.cuts hC) hx9 hS9 hI9
  have R10 : RO σ σ10 := R9.den O ω (by decide)
  have f10 : σ10.r rPen = σ7.r rPen := by
    rw [h10, den_r O ω (by decide), h9, den_r O ω (by decide), h8, den_r O ω (by decide)]
  have k10 : ∀ x : Fin NR, x ∈ [rNbv, rNsu, rDgu] → σ10.r x = σ6.r x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hw : phL.wR x = false ∧ (Cmd.setN nIB (.const 0)).wR x = false ∧
        (Cmd.setR rS (.const 0)).wR x = false ∧ (Cmd.setR rPen phPen).wR x = false := by
      rcases hx with rfl | rfl | rfl <;> decide
    rw [h10, den_r O ω hw.1, h9, den_r O ω hw.2.1, h8, den_r O ω hw.2.2.1, h7, den_r O ω hw.2.2.2]
  have f11 : ∀ x : Fin NR, x ∈ [rNbv, rNsu, rDgu] → σ11.r x = σ6.r x := by
    intro x hx
    have hw : (Cmd.setR rPen (.add (rv rPen) (rv rS))).wR x = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    rw [h11, den_r O ω hw, k10 x hx]
  have R11 : RO σ σ11 := R10.den O ω (by decide)
  have hpen11 : σ11.r rPen = σ7.r rPen + σ10.r rS := by
    rw [h11, den_setR_r, Function.update_self]
    simp only [RE.eval, eval_rv]
    rw [f10]
  refine ⟨?_, ?_⟩
  · rw [den_setR_r, Function.update_self]
    simp only [phFin, RE.eval, eval_rv]
    rw [f11 rNbv (by simp), f11 rNsu (by simp), f11 rDgu (by simp), g2, g3, g4, hpen11, f7, q10,
      (R11.spok hP).mu, (R11.spok hP).eta, (R11.spok hP).M,
      (R9.r rH (by decide))]
    simp only [Phi, Fobj, pen]
    ring
  · obtain ⟨W1, W2, W3, -⟩ := qbound hdQ hnQ
    rw [den_setR_clock]
    have e11 : σ11.clock = σ10.clock + 7 := by rw [h11, den_setR_clock]; rfl
    have e9 : σ9.clock = σ6.clock + 49 := by
      rw [h9, den_setN_clock, h8, den_setR_clock, h7, den_setR_clock]; rfl
    have hfin : RE.len phFin = 40 := rfl
    have c2' : σ2.clock ≤ σ1.clock + 60 * (d + 1) := c2
    have c3' : σ3.clock ≤ σ2.clock + 60 * (d + 1) := c3
    have c4' : σ4.clock ≤ σ3.clock + 40 * (d + 1) := c4
    have c5' : σ5.clock ≤ σ4.clock + 60 * (d + 1) := c5
    have c6' : σ6.clock ≤ σ5.clock + 60 * (d + 1) := c6
    have hW : n * (100 * (d + 1)) ≤ 100 * (Q + 1) ^ 2 := by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ W3
    rw [hfin, e11]
    have hc1' : σ1.clock = σ.clock + 2 + d * 37 := hc1
    exact clk_phi hc1' c2' c3' c4' c5' c6' e9 c10 W2 hW

def viB : Cmd := seqs [dotC aCg nIB aX nZ rCv, .setR rVi (maxE (rv rVi) (cutMinusH iP)),
  .setN nIB (.add (nv nIB) (nv nd))]
def viL : Cmd := .loop iP sN viB
def viInit : RE := maxE (maxE (maxE (.const 0) (.sub (rv rN1u) (rv pR1))) (.sub (rv rNbv) (rv pRb)))
  (.sub (rv rNaX) (.const 1))

theorem violC_eq : violC = seqs [addUV, nrmC aU nZ nOne nOne nOne nOne rN1u,
    nrmC aV nZ nNb nD nD nNb rNbv, nrmC aX nZ nNa nD nD nNa rNaX, .setR rVi viInit,
    .setN nIB (.const 0), viL] := rfl

theorem viL_spec (O : Oracle d) (ω : Tape) (τ0 : HState d) (n : ℕ) (Cs : ℕ → Vec d × ℝ)
    (x : Vec d) (hd : τ0.n nd = d) (hz : τ0.n nZ = 0) (hn : τ0.n sN = n) (hC : CutsOK τ0 n Cs)
    (hx : vecOf τ0 aX 0 = x) (hI : τ0.n nIB = 0) :
    (den O ω viL τ0).r rVi =
      (List.range n).foldl (fun m i => max m (cutVal Cs i x - τ0.r rH)) (τ0.r rVi) ∧
    (den O ω viL τ0).clock ≤ τ0.clock + 2 + n * (100 * (d + 1)) := by
  obtain ⟨τ, ⟨h1, h2, h3⟩, -, -, hden⟩ := loop_rule O ω iP sN viB τ0
    (fun j τ => τ.r rVi =
        (List.range j).foldl (fun m i => max m (cutVal Cs i x - τ0.r rH)) (τ0.r rVi) ∧
      τ.n nIB = j * d ∧ τ.clock ≤ τ0.clock + 1 + j * (100 * (d + 1)))
    (by decide)
    (by
      refine ⟨by simp [loopInit], ?_, by simp [loopInit]⟩
      show Function.update τ0.n iP 0 nIB = 0 * d
      rw [Function.update_of_ne (by decide), hI, zero_mul])
    (by
      intro j hj τ ⟨h1, h2, h3⟩ hi hA
      have hj' : j < n := hn ▸ hj
      set τ1 : HState d := {τ with clock := τ.clock + 1} with hτ1
      set τa := den O ω (dotC aCg nIB aX nZ rCv) τ1 with hτa
      set τb := den O ω (.setR rVi (maxE (rv rVi) (cutMinusH iP))) τa with hτb
      set τc := den O ω (.setN nIB (.add (nv nIB) (nv nd))) τb with hτc
      have e : loopStep O ω iP viB τ =
          {τc with n := Function.update τc.n iP (τc.n iP + 1), clock := τc.clock + 2} := rfl
      rw [e]
      have hd1 : τ1.n nd = d := (hA.n nd (by decide)).trans hd
      have hz1 : τ1.n nZ = 0 := (hA.n nZ (by decide)).trans hz
      have hI1 : τ1.n nIB = j * d := h2
      have hg1 : vecOf τ1 aCg (j * d) = (Cs j).1 := by
        have : τ1.arr aCg = τ0.arr aCg := hA.arr aCg (by decide)
        unfold vecOf; rw [this]; exact (hC j hj').1
      have hx1 : vecOf τ1 aX 0 = x := by
        have : τ1.arr aX = τ0.arr aX := hA.arr aX (by decide)
        unfold vecOf; rw [this]; exact hx
      obtain ⟨hdot, hdotc⟩ := dotC_spec O ω aCg nIB aX nZ rCv τ1 hd1 (by decide) (by decide)
      have hcv : τa.r rCv = dotV (Cs j).1 x := by
        rw [hτa, hdot, hI1, hz1, hg1, hx1]
      have haS : τa.r rVi = τ.r rVi := den_r O ω (by decide) τ1
      have haP : τa.n iP = j := (den_n O ω (by decide) τ1).trans hi
      have haZ : τa.n nZ = 0 := (den_n O ω (by decide) τ1).trans hz1
      have haI : τa.n nIB = j * d := (den_n O ω (by decide) τ1).trans hI1
      have haD : τa.n nd = d := (den_n O ω (by decide) τ1).trans hd1
      have haC : τa.arr aCc = τ0.arr aCc :=
        (den_arr O ω (by decide) τ1).trans (hA.arr aCc (by decide))
      have haH : τa.r rH = τ0.r rH := (den_r O ω (by decide) τ1).trans (hA.r rH (by decide))
      refine ⟨?_, ?_, ?_⟩
      · show τb.r rVi = _
        rw [hτb, den_setR_r, Function.update_self]
        simp only [eval_maxE, RE.eval, eval_rv, cutMinusH, eval_av]
        rw [haS, h1, haP, haZ, haC, hcv, haH, add_zero, (hC j hj').2, List.range_succ,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      · show Function.update τc.n iP (τc.n iP + 1) nIB = (j + 1) * d
        rw [Function.update_of_ne (by decide), hτc, den_setN_n, Function.update_self]
        simp only [NE.eval, nv]
        show τa.n nIB + τa.n nd = _
        rw [haI, haD]; ring
      · show τc.clock + 2 ≤ _
        have hcl : τc.clock = τa.clock + 46 := by
          rw [hτc, den_setN_clock, hτb, den_setR_clock]; rfl
        have hb : τa.clock ≤ τ.clock + 1 + 40 * (d + 1) := hdotc
        rw [hcl, Nat.succ_mul]
        omega)
  rw [hn] at h1 h3
  rw [show den O ω viL τ0 = {τ with clock := τ.clock + 1} from hden]
  exact ⟨h1, by show τ.clock + 1 ≤ _; omega⟩

theorem clk_viol {c0 c1 c2 c3 c4 c6 c7 d n W : ℕ} (h1 : c1 = c0 + 2 + d * 37)
    (h2 : c2 ≤ c1 + 60 * (d + 1)) (h3 : c3 ≤ c2 + 60 * (d + 1)) (h4 : c4 ≤ c3 + 60 * (d + 1))
    (h6 : c6 = c4 + 94)
    (h7 : c7 ≤ c6 + 2 + n * (100 * (d + 1))) (hW1 : d + 1 ≤ W) (hW : n * (100 * (d + 1)) ≤ 100 * W) :
    c7 ≤ c0 + 1000 * W := by
  omega

theorem violC_main (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP) (n : ℕ)
    (Cs : ℕ → Vec d × ℝ) (Q : ℕ) (hB : Base σ) (hP : SPok σ P) (hdQ : d ≤ Q) (hnQ : n ≤ Q)
    (hn : σ.n sN = n) (hC : CutsOK σ n Cs) :
    (den O ω violC σ).r rVi = viol P n Cs (σ.r rH) (vecOf σ aU 0) (vecOf σ aV 0) ∧
    (den O ω violC σ).clock ≤ σ.clock + 1000 * (Q + 1) ^ 2 := by
  rw [violC_eq]
  simp only [den_seqs_cons, den_seqs_nil]
  set u := vecOf σ aU 0 with hu
  set v := vecOf σ aV 0 with hv
  set σ1 := den O ω addUV σ with h1
  set σ2 := den O ω (nrmC aU nZ nOne nOne nOne nOne rN1u) σ1 with h2
  set σ3 := den O ω (nrmC aV nZ nNb nD nD nNb rNbv) σ2 with h3
  set σ4 := den O ω (nrmC aX nZ nNa nD nD nNa rNaX) σ3 with h4
  set σ5 := den O ω (.setR rVi viInit) σ4 with h5
  set σ6 := den O ω (.setN nIB (.const 0)) σ5 with h6
  have R1 : RO σ σ1 := (RO.refl σ).den O ω (by decide)
  have R2 : RO σ σ2 := R1.den O ω (by decide)
  have R3 : RO σ σ3 := R2.den O ω (by decide)
  have R4 : RO σ σ4 := R3.den O ω (by decide)
  have R6 : RO σ σ6 := (R4.den O ω (c := .setR rVi viInit) (by decide)).den O ω
    (c := .setN nIB (.const 0)) (by decide)
  have hd : σ.n nd = d := hB.d
  have hz : σ.n nZ = 0 := hB.z
  obtain ⟨hx1, hc1⟩ := addUV_spec O ω σ hd hz
  obtain ⟨q2, c2⟩ := nrmC_spec O ω aU nZ nOne nOne nOne nOne rN1u σ1 1
    ((R1.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R1.spok hP).one (ExpR.one_one (R1.spok hP).one)
  have f2 : σ2.r rN1u = nrm 1 u := by
    rw [h2, q2, (R1.n nZ (by decide)).trans hz, R1.vec aU (by decide)]
  obtain ⟨q3, c3⟩ := nrmC_spec O ω aV nZ nNb nD nD nNb rNbv σ2 P.b
    ((R2.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R2.spok hP).b (R2.spok hP).bi
  have f3 : σ3.r rNbv = nrm P.b v := by
    rw [h3, q3, (R2.n nZ (by decide)).trans hz, R2.vec aV (by decide)]
  obtain ⟨q4, c4⟩ := nrmC_spec O ω aX nZ nNa nD nD nNa rNaX σ3 P.a
    ((R3.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R3.spok hP).a (R3.spok hP).ai
  have hx3 : vecOf σ3 aX 0 = u + v := by
    have : σ3.arr aX = σ1.arr aX := by
      rw [h3, den_arr O ω (by decide), h2, den_arr O ω (by decide)]
    unfold vecOf; rw [this]; exact hx1
  have f4 : σ4.r rNaX = nrm P.a (u + v) := by
    rw [h4, q4, (R3.n nZ (by decide)).trans hz, hx3]
  have g2 : σ4.r rN1u = nrm 1 u := by
    rw [← f2, h4, den_r O ω (by decide), h3, den_r O ω (by decide)]
  have g3 : σ4.r rNbv = nrm P.b v := by
    rw [← f3, h4, den_r O ω (by decide)]
  have f6 : σ6.r rVi = max (max (max 0 (nrm 1 u - P.R1)) (nrm P.b v - P.Rb))
      (nrm P.a (u + v) - 1) := by
    rw [h6, den_r O ω (by decide), h5, den_setR_r, Function.update_self]
    simp only [viInit, eval_maxE, RE.eval, eval_rv]
    rw [g2, g3, f4, (R4.spok hP).R1, (R4.spok hP).Rb]
  have hx6 : vecOf σ6 aX 0 = u + v := by
    have : σ6.arr aX = σ3.arr aX := by
      rw [h6, den_arr O ω (by decide), h5, den_arr O ω (by decide), h4, den_arr O ω (by decide)]
    unfold vecOf; rw [this]; exact hx3
  have hI6 : σ6.n nIB = 0 := by
    rw [h6, den_setN_n, Function.update_self]; rfl
  obtain ⟨q7, c7⟩ := viL_spec O ω σ6 n Cs (u + v) ((R6.n nd (by decide)).trans hd)
    ((R6.n nZ (by decide)).trans hz) ((R6.n sN (by decide)).trans hn) (R6.cuts hC) hx6 hI6
  refine ⟨?_, ?_⟩
  · rw [q7, f6, R6.r rH (by decide)]
    rfl
  · obtain ⟨W1, W2, W3, -⟩ := qbound hdQ hnQ
    have e6 : σ6.clock = σ4.clock + 94 := by
      rw [h6, den_setN_clock, h5, den_setR_clock]; rfl
    have c2' : σ2.clock ≤ σ1.clock + 60 * (d + 1) := c2
    have c3' : σ3.clock ≤ σ2.clock + 60 * (d + 1) := c3
    have c4' : σ4.clock ≤ σ3.clock + 60 * (d + 1) := c4
    have hW : n * (100 * (d + 1)) ≤ 100 * (Q + 1) ^ 2 := by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ W3
    have hc1' : σ1.clock = σ.clock + 2 + d * 37 := hc1
    exact clk_viol hc1' c2' c3' c4' e6 c7 W2 hW

def gaE : RE := .div (.mul (sgnE (av aX nZ kS)) (.pow (absE (av aX nZ kS)) nNaMD nD)) (rv rNaXa1)
def sgGa : Cmd := .loop kS nd (.setA aGa nZ kS gaE)
def sgIB : Cmd := seqs [dotC aCg nIB aX nZ rCv, .setA aInd iS nZ (indE (cutMinusH iS)),
  .setN nIB (.add (nv nIB) (nv nd))]
def sgInd : Cmd := .loop iS sN sgIB
def sgGcIn : Cmd := seqs [.setR rAc2 (.add (rv rAc2) (.mul (av aInd iS nZ) (av aCg nIB kS))),
  .setN nIB (.add (nv nIB) (nv nd))]
def sgGcL : Cmd := .loop iS sN sgGcIn
def sgGcB : Cmd := seqs [.setR rAc2 (.const 0), .setN nIB (.const 0), sgGcL,
  .setA aGc nZ kS (rv rAc2)]
def sgGc : Cmd := .loop kS nd sgGcB

theorem sgGa_spec (O : Oracle d) (ω : Tape) (τ0 : HState d) (N e : ℝ) (hd : τ0.n nd = d)
    (hz : τ0.n nZ = 0) (hN : τ0.r rNaXa1 = N) (hE : ExpR τ0 nNaMD nD e) :
    vecOf (den O ω sgGa τ0) aGa 0 =
      (fun k => sgnR (vecOf τ0 aX 0 k) * |vecOf τ0 aX 0 k| ^ e / N) ∧
    (den O ω sgGa τ0).clock = τ0.clock + 2 + d * (gaE.len + 14) := by
  obtain ⟨h1, h2⟩ := loop_setA O ω kS nd nZ aGa gaE τ0
    (fun m => sgnR (τ0.arr aX m) * |τ0.arr aX m| ^ e / N) (by decide) (by
      intro j hj τ hi hA _
      have hx : τ.arr aX = τ0.arr aX := hA.arr aX (by decide)
      have hz' : τ.n nZ = 0 := (hA.n nZ (by decide)).trans hz
      have hN' : τ.r rNaXa1 = N := (hA.r rNaXa1 (by decide)).trans hN
      have hE' : ExpR τ nNaMD nD e := etr hE (hA.n _ (by decide)) (hA.n _ (by decide))
      simp only [gaE, RE.eval, eval_sgnE, eval_absE, eval_av, eval_rv, hi, hz', hx, hN', zero_add]
      rw [powG_of_ExpR hE' (abs_nonneg _)])
  rw [hz, hd] at h1
  rw [hd] at h2
  refine ⟨?_, h2⟩
  have h1' : (den O ω sgGa τ0).arr aGa =
      fun m => if 0 ≤ m ∧ m < 0 + d then
        (fun m => sgnR (τ0.arr aX m) * |τ0.arr aX m| ^ e / N) (m - 0) else τ0.arr aGa m := h1
  rw [vecOf_of_fill (σ := τ0) (f := fun m => sgnR (τ0.arr aX m) * |τ0.arr aX m| ^ e / N)
    (o := 0) h1']
  funext k
  simp [vecOf]

theorem sgInd_spec (O : Oracle d) (ω : Tape) (τ0 : HState d) (n : ℕ) (Cs : ℕ → Vec d × ℝ)
    (x : Vec d) (hd : τ0.n nd = d) (hz : τ0.n nZ = 0) (hn : τ0.n sN = n) (hC : CutsOK τ0 n Cs)
    (hx : vecOf τ0 aX 0 = x) (hI : τ0.n nIB = 0) :
    (∀ i < n, (den O ω sgInd τ0).arr aInd i = ind (0 < cutVal Cs i x - τ0.r rH)) ∧
    (den O ω sgInd τ0).clock ≤ τ0.clock + 2 + n * (100 * (d + 1)) := by
  obtain ⟨τ, ⟨h1, h2, h3⟩, -, -, hden⟩ := loop_rule O ω iS sN sgIB τ0
    (fun j τ => (∀ i < j, τ.arr aInd i = ind (0 < cutVal Cs i x - τ0.r rH)) ∧
      τ.n nIB = j * d ∧ τ.clock ≤ τ0.clock + 1 + j * (100 * (d + 1)))
    (by decide)
    (by
      refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_, by simp [loopInit]⟩
      show Function.update τ0.n iS 0 nIB = 0 * d
      rw [Function.update_of_ne (by decide), hI, zero_mul])
    (by
      intro j hj τ ⟨h1, h2, h3⟩ hi hA
      have hj' : j < n := hn ▸ hj
      set τ1 : HState d := {τ with clock := τ.clock + 1} with hτ1
      set τa := den O ω (dotC aCg nIB aX nZ rCv) τ1 with hτa
      set τb := den O ω (.setA aInd iS nZ (indE (cutMinusH iS))) τa with hτb
      set τc := den O ω (.setN nIB (.add (nv nIB) (nv nd))) τb with hτc
      have e : loopStep O ω iS sgIB τ =
          {τc with n := Function.update τc.n iS (τc.n iS + 1), clock := τc.clock + 2} := rfl
      rw [e]
      have hd1 : τ1.n nd = d := (hA.n nd (by decide)).trans hd
      have hz1 : τ1.n nZ = 0 := (hA.n nZ (by decide)).trans hz
      have hI1 : τ1.n nIB = j * d := h2
      have hg1 : vecOf τ1 aCg (j * d) = (Cs j).1 := by
        have : τ1.arr aCg = τ0.arr aCg := hA.arr aCg (by decide)
        unfold vecOf; rw [this]; exact (hC j hj').1
      have hx1 : vecOf τ1 aX 0 = x := by
        have : τ1.arr aX = τ0.arr aX := hA.arr aX (by decide)
        unfold vecOf; rw [this]; exact hx
      obtain ⟨hdot, hdotc⟩ := dotC_spec O ω aCg nIB aX nZ rCv τ1 hd1 (by decide) (by decide)
      have hcv : τa.r rCv = dotV (Cs j).1 x := by
        rw [hτa, hdot, hI1, hz1, hg1, hx1]
      have haA : τa.arr aInd = τ.arr aInd := den_arr O ω (by decide) τ1
      have haP : τa.n iS = j := (den_n O ω (by decide) τ1).trans hi
      have haZ : τa.n nZ = 0 := (den_n O ω (by decide) τ1).trans hz1
      have haI : τa.n nIB = j * d := (den_n O ω (by decide) τ1).trans hI1
      have haD : τa.n nd = d := (den_n O ω (by decide) τ1).trans hd1
      have haC : τa.arr aCc = τ0.arr aCc :=
        (den_arr O ω (by decide) τ1).trans (hA.arr aCc (by decide))
      have haH : τa.r rH = τ0.r rH := (den_r O ω (by decide) τ1).trans (hA.r rH (by decide))
      refine ⟨?_, ?_, ?_⟩
      · intro i hij
        show τb.arr aInd i = _
        rw [hτb, den_setA_arr, Function.update_self, haP, haZ, add_zero]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt), haA, h1 i hlt]
        · subst heq
          rw [Function.update_self]
          simp only [eval_indE, RE.eval, eval_rv, cutMinusH, eval_av]
          simp only [haP, haZ, haC, hcv, haH, add_zero, (hC i hj').2]
          rfl
      · show Function.update τc.n iS (τc.n iS + 1) nIB = (j + 1) * d
        rw [Function.update_of_ne (by decide), hτc, den_setN_n, Function.update_self]
        simp only [NE.eval, nv]
        show τa.n nIB + τa.n nd = _
        rw [haI, haD]; ring
      · show τc.clock + 2 ≤ _
        have hcl : τc.clock = τa.clock + 37 := by
          rw [hτc, den_setN_clock, hτb, den_setA_clock]; rfl
        have hb : τa.clock ≤ τ.clock + 1 + 40 * (d + 1) := hdotc
        rw [hcl, Nat.succ_mul]
        omega)
  rw [hn] at h1 h3
  rw [show den O ω sgInd τ0 = {τ with clock := τ.clock + 1} from hden]
  exact ⟨h1, by show τ.clock + 1 ≤ _; omega⟩

theorem sgGcL_spec (O : Oracle d) (ω : Tape) (τ0 : HState d) (n : ℕ) (Cs : ℕ → Vec d × ℝ)
    (I : ℕ → ℝ) (k : ℕ) (hk : k < d) (hd : τ0.n nd = d) (hz : τ0.n nZ = 0) (hn : τ0.n sN = n)
    (hC : CutsOK τ0 n Cs) (hI : ∀ i < n, τ0.arr aInd i = I i) (hkS : τ0.n kS = k)
    (hA0 : τ0.r rAc2 = 0) (hB0 : τ0.n nIB = 0) :
    (den O ω sgGcL τ0).r rAc2 = ∑ i ∈ Finset.range n, I i * (Cs i).1 ⟨k, hk⟩ ∧
    (den O ω sgGcL τ0).clock ≤ τ0.clock + 2 + n * 40 := by
  obtain ⟨τ, ⟨h1, h2, h3⟩, -, -, hden⟩ := loop_rule O ω iS sN sgGcIn τ0
    (fun j τ => τ.r rAc2 = ∑ i ∈ Finset.range j, I i * (Cs i).1 ⟨k, hk⟩ ∧
      τ.n nIB = j * d ∧ τ.clock ≤ τ0.clock + 1 + j * 40)
    (by decide)
    (by
      refine ⟨by simpa [loopInit] using hA0, ?_, by simp [loopInit]⟩
      show Function.update τ0.n iS 0 nIB = 0 * d
      rw [Function.update_of_ne (by decide), hB0, zero_mul])
    (by
      intro j hj τ ⟨h1, h2, h3⟩ hi hA
      have hj' : j < n := hn ▸ hj
      set τ1 : HState d := {τ with clock := τ.clock + 1} with hτ1
      set τa := den O ω (.setR rAc2 (.add (rv rAc2) (.mul (av aInd iS nZ) (av aCg nIB kS)))) τ1
        with hτa
      set τb := den O ω (.setN nIB (.add (nv nIB) (nv nd))) τa with hτb
      have e : loopStep O ω iS sgGcIn τ =
          {τb with n := Function.update τb.n iS (τb.n iS + 1), clock := τb.clock + 2} := rfl
      rw [e]
      have hd1 : τ.n nd = d := (hA.n nd (by decide)).trans hd
      have hz1 : τ.n nZ = 0 := (hA.n nZ (by decide)).trans hz
      have hk1 : τ.n kS = k := (hA.n kS (by decide)).trans hkS
      have hCg : τ.arr aCg = τ0.arr aCg := hA.arr aCg (by decide)
      have hIn : τ.arr aInd = τ0.arr aInd := hA.arr aInd (by decide)
      refine ⟨?_, ?_, ?_⟩
      · show (Function.update τ1.r rAc2 _) rAc2 = _
        rw [Function.update_self]
        show τ.r rAc2 + τ.arr aInd (τ.n iS + τ.n nZ) * τ.arr aCg (τ.n nIB + τ.n kS) = _
        rw [h1, hi, hz1, add_zero, hIn, hI j hj', h2, hk1, hCg, Finset.sum_range_succ]
        have := congrFun (hC j hj').1 ⟨k, hk⟩
        simp only [vecOf_apply] at this
        rw [this]
      · show Function.update τb.n iS (τb.n iS + 1) nIB = (j + 1) * d
        rw [Function.update_of_ne (by decide), hτb, den_setN_n, Function.update_self]
        simp only [NE.eval, nv]
        show τ.n nIB + τ.n nd = _
        rw [h2, hd1]; ring
      · show τb.clock + 2 ≤ _
        have hcl : τb.clock = τ.clock + 1 + 32 := by
          rw [hτb, den_setN_clock, hτa, den_setR_clock]; rfl
        rw [hcl, Nat.succ_mul]
        omega)
  rw [hn] at h1 h3
  rw [show den O ω sgGcL τ0 = {τ with clock := τ.clock + 1} from hden]
  exact ⟨h1, by show τ.clock + 1 ≤ _; omega⟩

theorem sgGc_spec (O : Oracle d) (ω : Tape) (τ0 : HState d) (n : ℕ) (Cs : ℕ → Vec d × ℝ)
    (I : ℕ → ℝ) (hd : τ0.n nd = d) (hz : τ0.n nZ = 0) (hn : τ0.n sN = n)
    (hC : CutsOK τ0 n Cs) (hI : ∀ i < n, τ0.arr aInd i = I i) :
    vecOf (den O ω sgGc τ0) aGc 0 = (fun k => ∑ i ∈ Finset.range n, I i * (Cs i).1 k) ∧
    (den O ω sgGc τ0).clock ≤ τ0.clock + 2 + d * (40 * (n + 1)) := by
  obtain ⟨τ, ⟨h1, h3⟩, -, -, hden⟩ := loop_rule O ω kS nd sgGcB τ0
    (fun j τ => (∀ k : Fin d, k.val < j →
        τ.arr aGc k.val = ∑ i ∈ Finset.range n, I i * (Cs i).1 k) ∧
      τ.clock ≤ τ0.clock + 1 + j * (40 * (n + 1)))
    (by decide)
    ⟨fun k hk => absurd hk (Nat.not_lt_zero _), by simp [loopInit]⟩
    (by
      intro j hj τ ⟨h1, h3⟩ hi hA
      have hj' : j < d := hd ▸ hj
      have R : RO τ0 τ := (RO.refl τ0).agree hA (by decide)
      set τ1 : HState d := {τ with clock := τ.clock + 1} with hτ1
      set τa := den O ω (.setR rAc2 (.const 0)) τ1 with hτa
      set τb := den O ω (.setN nIB (.const 0)) τa with hτb
      set τc := den O ω sgGcL τb with hτc
      set τd := den O ω (.setA aGc nZ kS (rv rAc2)) τc with hτd
      have e : loopStep O ω kS sgGcB τ =
          {τd with n := Function.update τd.n kS (τd.n kS + 1), clock := τd.clock + 2} := rfl
      rw [e]
      have Rb : RO τ0 τb := ((⟨R.n, R.r, R.a⟩ : RO τ0 τ1).den O ω (by decide)).den O ω
        (by decide)
      have hbk : τb.n kS = j := by
        show Function.update τ.n nIB 0 kS = j
        rw [Function.update_of_ne (by decide), hi]
      have hbI : ∀ i < n, τb.arr aInd i = I i := fun i hi' => by
        show τ.arr aInd i = _
        rw [hA.arr aInd (by decide)]; exact hI i hi'
      obtain ⟨q, cq⟩ := sgGcL_spec O ω τb n Cs I j hj' ((Rb.n nd (by decide)).trans hd)
        ((Rb.n nZ (by decide)).trans hz) ((Rb.n sN (by decide)).trans hn) (Rb.cuts hC) hbI hbk
        (by show Function.update τ.r rAc2 _ rAc2 = 0; rw [Function.update_self]; rfl)
        (by show Function.update τ.n nIB _ nIB = 0; rw [Function.update_self]; rfl)
      have hck : τc.n kS = j := (den_n O ω (by decide) τb).trans hbk
      have hcz : τc.n nZ = 0 :=
        (den_n O ω (by decide) τb).trans ((Rb.n nZ (by decide)).trans hz)
      have hcG : τc.arr aGc = τ.arr aGc := (den_arr O ω (by decide) τb)
      refine ⟨?_, ?_⟩
      · intro k hkj
        show τd.arr aGc k.val = _
        rw [hτd, den_setA_arr, Function.update_self, hck, hcz, zero_add]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt), hcG, h1 k hlt]
        · have hk' : k = ⟨j, hj'⟩ := Fin.ext heq
          subst hk'
          rw [Function.update_self]
          exact q
      · show τd.clock + 2 ≤ _
        have hcl : τd.clock = τc.clock + 13 := by rw [hτd, den_setA_clock]; rfl
        have hcb : τb.clock = τ.clock + 1 + 5 := by
          rw [hτb, den_setN_clock, hτa, den_setR_clock]; rfl
        have hn' : n * 40 + 40 = 40 * (n + 1) := by ring
        have cq' : τc.clock ≤ τb.clock + 2 + n * 40 := cq
        rw [hcl, Nat.succ_mul]
        omega)
  rw [hd] at h1 h3
  rw [show den O ω sgGc τ0 = {τ with clock := τ.clock + 1} from hden]
  refine ⟨?_, by show τ.clock + 1 ≤ _; omega⟩
  funext k
  show τ.arr aGc (0 + k.val) = _
  rw [zero_add]
  exact h1 k k.isLt

def guE : RE := .add (.sub (.mul (rv pMu) (.mul (rv rNsuP)
    (.mul (sgnE (av aU nZ kS)) (.pow (absE (av aU nZ kS)) nOne nL))))
    (.mul (rv pEta) (av aGB nJB kS)))
  (.mul (rv pM) (.add (.add (.mul (rv rI1) (sgnE (av aU nZ kS))) (.mul (rv rIa) (av aGa nZ kS)))
    (av aGc nZ kS)))
def gvE : RE := .add (.mul (rv rNbv2) (.mul (sgnE (av aV nZ kS)) (.pow (absE (av aV nZ kS)) nNbMD nD)))
  (.mul (rv pM) (.add (.add (.mul (rv rIb)
      (.div (.mul (sgnE (av aV nZ kS)) (.pow (absE (av aV nZ kS)) nNbMD nD)) (rv rNbvb1)))
      (.mul (rv rIa) (av aGa nZ kS)))
    (av aGc nZ kS)))
def sgFB : Cmd := seqs [.setA aGu nZ kS guE, .setA aGv nZ kS gvE]
def sgF : Cmd := .loop kS nd sgFB

theorem guE_eval (τ : HState d) (P : SP) (j : ℕ) (uj gj gaj gcj A1 i1 ia : ℝ)
    (hz : τ.n nZ = 0) (hk : τ.n kS = j) (hP : SPok τ P) (hu : τ.arr aU j = uj)
    (hg : τ.arr aGB (τ.n nJB + j) = gj) (hga : τ.arr aGa j = gaj) (hgc : τ.arr aGc j = gcj)
    (h1 : τ.r rNsuP = A1) (h4 : τ.r rI1 = i1) (h5 : τ.r rIa = ia) :
    guE.eval τ = P.mu * (A1 * (sgnR uj * |uj| ^ (P.s - 1))) - P.eta * gj +
      P.M * (i1 * sgnR uj + ia * gaj + gcj) := by
  simp only [guE, RE.eval, eval_rv, eval_av, eval_sgnE, eval_absE, hz, hk, zero_add, hu, hg, hga,
    hgc, h1, h4, h5, hP.mu, hP.eta, hP.M]
  rw [powG_of_ExpR hP.sm1 (abs_nonneg _)]

theorem gvE_eval (τ : HState d) (P : SP) (j : ℕ) (vj gaj gcj A2 A3 ia ib : ℝ)
    (hz : τ.n nZ = 0) (hk : τ.n kS = j) (hP : SPok τ P) (hv : τ.arr aV j = vj)
    (hga : τ.arr aGa j = gaj) (hgc : τ.arr aGc j = gcj)
    (h2 : τ.r rNbv2 = A2) (h3 : τ.r rNbvb1 = A3) (h5 : τ.r rIa = ia) (h6 : τ.r rIb = ib) :
    gvE.eval τ = A2 * (sgnR vj * |vj| ^ (P.b - 1)) +
      P.M * (ib * (sgnR vj * |vj| ^ (P.b - 1) / A3) + ia * gaj + gcj) := by
  simp only [gvE, RE.eval, eval_rv, eval_av, eval_sgnE, eval_absE, hz, hk, zero_add, hv, hga,
    hgc, h2, h3, h5, h6, hP.M]
  rw [powG_of_ExpR hP.bm1 (abs_nonneg _)]

theorem sgF_spec (O : Oracle d) (ω : Tape) (τ0 : HState d) (P : SP) (u v g ga gc GU GV : Vec d)
    (A1 A2 A3 i1 ia ib : ℝ) (hd : τ0.n nd = d) (hz : τ0.n nZ = 0) (hP : SPok τ0 P)
    (hu : vecOf τ0 aU 0 = u) (hv : vecOf τ0 aV 0 = v) (hg : vecOf τ0 aGB (τ0.n nJB) = g)
    (hga : vecOf τ0 aGa 0 = ga) (hgc : vecOf τ0 aGc 0 = gc)
    (h1 : τ0.r rNsuP = A1) (h2 : τ0.r rNbv2 = A2) (h3 : τ0.r rNbvb1 = A3) (h4 : τ0.r rI1 = i1)
    (h5 : τ0.r rIa = ia) (h6 : τ0.r rIb = ib)
    (hGU : ∀ k, GU k = P.mu * (A1 * (sgnR (u k) * |u k| ^ (P.s - 1))) - P.eta * g k +
      P.M * (i1 * sgnR (u k) + ia * ga k + gc k))
    (hGV : ∀ k, GV k = A2 * (sgnR (v k) * |v k| ^ (P.b - 1)) +
      P.M * (ib * (sgnR (v k) * |v k| ^ (P.b - 1) / A3) + ia * ga k + gc k)) :
    vecOf (den O ω sgF τ0) aGu 0 = GU ∧ vecOf (den O ω sgF τ0) aGv 0 = GV ∧
    (den O ω sgF τ0).clock ≤ τ0.clock + 2 + d * 1000 := by
  have hlen : guE.len + gvE.len + 30 ≤ 1000 := by decide
  obtain ⟨τ, ⟨i1', i2', i3'⟩, -, -, hden⟩ := loop_rule O ω kS nd sgFB τ0
    (fun j τ => (∀ k : Fin d, k.val < j → τ.arr aGu k.val = GU k) ∧
      (∀ k : Fin d, k.val < j → τ.arr aGv k.val = GV k) ∧
      τ.clock ≤ τ0.clock + 1 + j * 1000)
    (by decide)
    ⟨fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
      by simp [loopInit]⟩
    (by
      intro j hj τ ⟨k1, k2, k3⟩ hi hA
      have hj' : j < d := hd ▸ hj
      have R : RO τ0 τ := (RO.refl τ0).agree hA (by decide)
      set τ1 : HState d := {τ with clock := τ.clock + 1} with hτ1
      have R1 : RO τ0 τ1 := ⟨R.n, R.r, R.a⟩
      set τb := den O ω (.setA aGu nZ kS guE) τ1 with hτb
      set τc := den O ω (.setA aGv nZ kS gvE) τb with hτc
      have e : loopStep O ω kS sgFB τ =
          {τc with n := Function.update τc.n kS (τc.n kS + 1), clock := τc.clock + 2} := rfl
      rw [e]
      have hr : ∀ x, τ1.r x = τ0.r x := fun x => hA.r x rfl
      have hz1 : τ1.n nZ = 0 := (R1.n nZ (by decide)).trans hz
      have hk1 : τ1.n kS = j := hi
      have hP1 : SPok τ1 P := R1.spok hP
      have hga1 : τ1.arr aGa = τ0.arr aGa := hA.arr aGa (by decide)
      have hgc1 : τ1.arr aGc = τ0.arr aGc := hA.arr aGc (by decide)
      have hu1 : τ1.arr aU j = u ⟨j, hj'⟩ := by
        rw [R1.a aU (by decide), ← hu]; simp [vecOf]
      have hv1 : τ1.arr aV j = v ⟨j, hj'⟩ := by
        rw [R1.a aV (by decide), ← hv]; simp [vecOf]
      have hg1 : τ1.arr aGB (τ1.n nJB + j) = g ⟨j, hj'⟩ := by
        rw [R1.a aGB (by decide), R1.n nJB (by decide), ← hg]; simp [vecOf]
      have hga1' : τ1.arr aGa j = ga ⟨j, hj'⟩ := by rw [hga1, ← hga]; simp [vecOf]
      have hgc1' : τ1.arr aGc j = gc ⟨j, hj'⟩ := by rw [hgc1, ← hgc]; simp [vecOf]
      have eu : guE.eval τ1 = GU ⟨j, hj'⟩ := by
        rw [hGU, guE_eval τ1 P j _ _ _ _ A1 i1 ia hz1 hk1 hP1 hu1 hg1 hga1' hgc1'
          ((hr _).trans h1) ((hr _).trans h4) ((hr _).trans h5)]
      have ev : gvE.eval τb = GV ⟨j, hj'⟩ := by
        have hbga : τb.arr aGa = τ1.arr aGa := den_arr O ω (by decide) τ1
        have hbgc : τb.arr aGc = τ1.arr aGc := den_arr O ω (by decide) τ1
        have hbv : τb.arr aV = τ1.arr aV := den_arr O ω (by decide) τ1
        have hzb : τb.n nZ = 0 := hz1
        have hkb : τb.n kS = j := hk1
        have hPb : SPok τb P := (R1.den O ω (c := .setA aGu nZ kS guE) (by decide)).spok hP
        rw [hGV, gvE_eval τb P j (v ⟨j, hj'⟩) (ga ⟨j, hj'⟩) (gc ⟨j, hj'⟩) A2 A3 ia ib hzb hkb hPb (by rw [hbv]; exact hv1)
          (by rw [hbga]; exact hga1') (by rw [hbgc]; exact hgc1')
          ((hr _).trans h2) ((hr _).trans h3) ((hr _).trans h5) ((hr _).trans h6)]
      refine ⟨?_, ?_, ?_⟩
      · intro k hkj
        show τc.arr aGu k.val = _
        rw [hτc, den_setA_arr, Function.update_of_ne (by decide), hτb, den_setA_arr,
          Function.update_self, hz1, hk1, zero_add]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]; exact k1 k hlt
        · have hk' : k = ⟨j, hj'⟩ := Fin.ext heq
          subst hk'
          rw [Function.update_self]; exact eu
      · intro k hkj
        show τc.arr aGv k.val = _
        rw [hτc, den_setA_arr, Function.update_self]
        show Function.update (τb.arr aGv) (τ1.n nZ + τ1.n kS) (gvE.eval τb) k.val = _
        rw [hz1, hk1, zero_add]
        have hb : τb.arr aGv = τ.arr aGv := den_arr O ω (by decide) τ1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt), hb]; exact k2 k hlt
        · have hk' : k = ⟨j, hj'⟩ := Fin.ext heq
          subst hk'
          rw [Function.update_self]; exact ev
      · show τc.clock + 2 ≤ _
        have hcl : τc.clock = τ.clock + 1 + (guE.len + 11) + (gvE.len + 11) := by
          rw [hτc, den_setA_clock, hτb, den_setA_clock]; ring
        rw [hcl, Nat.succ_mul]
        omega)
  rw [hd] at i1' i2' i3'
  rw [show den O ω sgF τ0 = {τ with clock := τ.clock + 1} from hden]
  refine ⟨?_, ?_, by show τ.clock + 1 ≤ _; omega⟩
  · funext k
    show τ.arr aGu (0 + k.val) = _
    rw [zero_add]; exact i1' k k.isLt
  · funext k
    show τ.arr aGv (0 + k.val) = _
    rw [zero_add]; exact i2' k k.isLt

theorem sgC_eq : sgC = seqs [addUV,
    nrmC aX nZ nNa nD nD nNa rNaX,
    .setR rNaXa1 (.pow (rv rNaX) nNaMD nD),
    sgGa,
    .setN nIB (.const 0),
    sgInd,
    sgGc,
    nrmC aU nZ nOne nOne nOne nOne rN1u,
    .setR rI1 (indE (.sub (rv rN1u) (rv pR1))),
    .setR rIa (indE (.sub (rv rNaX) (.const 1))),
    nrmC aU nZ nLp1 nL nL nLp1 rNsu,
    .setR rNsuP (.pow (rv rNsu) nLm1 nL),
    nrmC aV nZ nNb nD nD nNb rNbv,
    .setR rIb (indE (.sub (rv rNbv) (rv pRb))),
    .setR rNbv2 (.pow (rv rNbv) nTDMnb nD),
    .setR rNbvb1 (.pow (rv rNbv) nNbMD nD),
    sgF] := rfl

theorem nrm_nonneg (e : ℝ) (x : Vec d) : 0 ≤ nrm e x :=
  Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _

theorem clk_sg {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 d n W : ℕ}
    (h1 : c1 = c0 + 2 + d * 37) (h2 : c2 ≤ c1 + 60 * (d + 1)) (h3 : c3 = c2 + 11)
    (h4 : c4 ≤ c3 + 2 + d * 200) (h5 : c5 = c4 + 2) (h6 : c6 ≤ c5 + 2 + n * (100 * (d + 1)))
    (h7 : c7 ≤ c6 + 2 + d * (40 * (n + 1))) (h8 : c8 ≤ c7 + 60 * (d + 1)) (h9 : c9 = c8 + 12)
    (h10 : c10 = c9 + 11) (h11 : c11 ≤ c10 + 60 * (d + 1)) (h12 : c12 = c11 + 11)
    (h13 : c13 ≤ c12 + 60 * (d + 1)) (h14 : c14 = c13 + 12) (h15 : c15 = c14 + 11)
    (h16 : c16 = c15 + 11) (h17 : c17 ≤ c16 + 2 + d * 1000) (hW1 : d + 1 ≤ W)
    (hW2 : n * (100 * (d + 1)) ≤ 100 * W) (hW3 : d * (40 * (n + 1)) ≤ 40 * W) :
    c17 ≤ c0 + 3000 * W := by
  omega

theorem sgC_main (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP) (n : ℕ)
    (Cs : ℕ → Vec d × ℝ) (Q : ℕ) (hB : Base σ) (hP : SPok σ P) (hdQ : d ≤ Q) (hnQ : n ≤ Q)
    (hn : σ.n sN = n) (hC : CutsOK σ n Cs) :
    vecOf (den O ω sgC σ) aGu 0 =
      (subgrad P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) (vecOf σ aU 0) (vecOf σ aV 0)).1 ∧
    vecOf (den O ω sgC σ) aGv 0 =
      (subgrad P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) (vecOf σ aU 0) (vecOf σ aV 0)).2 ∧
    (den O ω sgC σ).clock ≤ σ.clock + 3000 * (Q + 1) ^ 2 := by
  rw [sgC_eq]
  simp only [den_seqs_cons, den_seqs_nil]
  set u := vecOf σ aU 0 with hu
  set v := vecOf σ aV 0 with hv
  set g := vecOf σ aGB (σ.n nJB) with hg
  set σ1 := den O ω (addUV) σ with h1
  set σ2 := den O ω (nrmC aX nZ nNa nD nD nNa rNaX) σ1 with h2
  set σ3 := den O ω (.setR rNaXa1 (.pow (rv rNaX) nNaMD nD)) σ2 with h3
  set σ4 := den O ω (sgGa) σ3 with h4
  set σ5 := den O ω (.setN nIB (.const 0)) σ4 with h5
  set σ6 := den O ω (sgInd) σ5 with h6
  set σ7 := den O ω (sgGc) σ6 with h7
  set σ8 := den O ω (nrmC aU nZ nOne nOne nOne nOne rN1u) σ7 with h8
  set σ9 := den O ω (.setR rI1 (indE (.sub (rv rN1u) (rv pR1)))) σ8 with h9
  set σ10 := den O ω (.setR rIa (indE (.sub (rv rNaX) (.const 1)))) σ9 with h10
  set σ11 := den O ω (nrmC aU nZ nLp1 nL nL nLp1 rNsu) σ10 with h11
  set σ12 := den O ω (.setR rNsuP (.pow (rv rNsu) nLm1 nL)) σ11 with h12
  set σ13 := den O ω (nrmC aV nZ nNb nD nD nNb rNbv) σ12 with h13
  set σ14 := den O ω (.setR rIb (indE (.sub (rv rNbv) (rv pRb)))) σ13 with h14
  set σ15 := den O ω (.setR rNbv2 (.pow (rv rNbv) nTDMnb nD)) σ14 with h15
  set σ16 := den O ω (.setR rNbvb1 (.pow (rv rNbv) nNbMD nD)) σ15 with h16
  have R1 : RO σ σ1 := (RO.refl σ).den O ω (by decide)
  have R2 : RO σ σ2 := R1.den O ω (by decide)
  have R3 : RO σ σ3 := R2.den O ω (by decide)
  have R4 : RO σ σ4 := R3.den O ω (by decide)
  have R5 : RO σ σ5 := R4.den O ω (by decide)
  have R6 : RO σ σ6 := R5.den O ω (by decide)
  have R7 : RO σ σ7 := R6.den O ω (by decide)
  have R8 : RO σ σ8 := R7.den O ω (by decide)
  have R9 : RO σ σ9 := R8.den O ω (by decide)
  have R10 : RO σ σ10 := R9.den O ω (by decide)
  have R11 : RO σ σ11 := R10.den O ω (by decide)
  have R12 : RO σ σ12 := R11.den O ω (by decide)
  have R13 : RO σ σ13 := R12.den O ω (by decide)
  have R14 : RO σ σ14 := R13.den O ω (by decide)
  have R15 : RO σ σ15 := R14.den O ω (by decide)
  have R16 : RO σ σ16 := R15.den O ω (by decide)
  have hd : σ.n nd = d := hB.d
  have hz : σ.n nZ = 0 := hB.z
  obtain ⟨hx1, hc1⟩ := addUV_spec O ω σ hd hz
  have hx1' : vecOf σ1 aX 0 = u + v := hx1
  obtain ⟨q2, c2⟩ := nrmC_spec O ω aX nZ nNa nD nD nNa rNaX σ1 P.a
    ((R1.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R1.spok hP).a (R1.spok hP).ai
  have f2 : σ2.r rNaX = nrm P.a (u + v) := by
    rw [h2, q2, (R1.n nZ (by decide)).trans hz, hx1']
  have f3 : σ3.r rNaXa1 = nrm P.a (u + v) ^ (P.a - 1) := by
    rw [h3, den_setR_r, Function.update_self]
    simp only [RE.eval, eval_rv]
    rw [f2, powG_of_ExpR (R2.spok hP).am1 (nrm_nonneg _ _)]
  have hx3 : vecOf σ3 aX 0 = u + v := by
    have : σ3.arr aX = σ1.arr aX := by
      rw [h3, den_arr O ω (by decide), h2, den_arr O ω (by decide)]
    unfold vecOf; rw [this]; exact hx1'
  obtain ⟨q4, c4⟩ := sgGa_spec O ω σ3 (nrm P.a (u + v) ^ (P.a - 1)) (P.a - 1)
    ((R3.n nd (by decide)).trans hd) ((R3.n nZ (by decide)).trans hz) f3 (R3.spok hP).am1
  have f4 : vecOf σ4 aGa 0 = gradNorm P.a (u + v) := by
    rw [h4, q4, hx3]; rfl
  have hx5 : vecOf σ5 aX 0 = u + v := by
    have : σ5.arr aX = σ3.arr aX := by
      rw [h5, den_arr O ω (by decide), h4, den_arr O ω (by decide)]
    unfold vecOf; rw [this]; exact hx3
  have hI5 : σ5.n nIB = 0 := by
    rw [h5, den_setN_n, Function.update_self]; rfl
  obtain ⟨q6, c6⟩ := sgInd_spec O ω σ5 n Cs (u + v) ((R5.n nd (by decide)).trans hd)
    ((R5.n nZ (by decide)).trans hz) ((R5.n sN (by decide)).trans hn) (R5.cuts hC) hx5 hI5
  have hH5 : σ5.r rH = σ.r rH := R5.r rH (by decide)
  have f6 : ∀ i < n, σ6.arr aInd i = ind (0 < cutVal Cs i (u + v) - σ.r rH) := by
    intro i hi
    have := q6 i hi
    simp only [hH5] at this
    exact this
  obtain ⟨q7, c7⟩ := sgGc_spec O ω σ6 n Cs (fun i => ind (0 < cutVal Cs i (u + v) - σ.r rH))
    ((R6.n nd (by decide)).trans hd) ((R6.n nZ (by decide)).trans hz)
    ((R6.n sN (by decide)).trans hn) (R6.cuts hC) f6
  have f7 : vecOf σ7 aGc 0 =
      (fun k => ∑ i ∈ Finset.range n, ind (0 < cutVal Cs i (u + v) - σ.r rH) * (Cs i).1 k) := by
    rw [h7, q7]
  obtain ⟨q8, c8⟩ := nrmC_spec O ω aU nZ nOne nOne nOne nOne rN1u σ7 1
    ((R7.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R7.spok hP).one (ExpR.one_one (R7.spok hP).one)
  have f8 : σ8.r rN1u = nrm 1 u := by
    rw [h8, q8, (R7.n nZ (by decide)).trans hz, R7.vec aU (by decide)]
  have f9 : σ9.r rI1 = ind (0 < nrm 1 u - P.R1) := by
    rw [h9, den_setR_r, Function.update_self]
    simp only [eval_indE, RE.eval, eval_rv]
    simp only [f8, (R8.spok hP).R1]
  have g9 : σ9.r rNaX = σ2.r rNaX := by
    rw [h9, den_r O ω (by decide), h8, den_r O ω (by decide), h7, den_r O ω (by decide), h6, den_r O ω (by decide), h5, den_r O ω (by decide), h4, den_r O ω (by decide), h3, den_r O ω (by decide)]
  have f10 : σ10.r rIa = ind (0 < nrm P.a (u + v) - 1) := by
    rw [h10, den_setR_r, Function.update_self]
    simp only [eval_indE, RE.eval, eval_rv]
    simp only [g9, f2]
  obtain ⟨q11, c11⟩ := nrmC_spec O ω aU nZ nLp1 nL nL nLp1 rNsu σ10 P.s
    ((R10.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R10.spok hP).s (R10.spok hP).si
  have f11 : σ11.r rNsu = nrm P.s u := by
    rw [h11, q11, (R10.n nZ (by decide)).trans hz, R10.vec aU (by decide)]
  have f12 : σ12.r rNsuP = nrm P.s u ^ (2 - P.s) := by
    rw [h12, den_setR_r, Function.update_self]
    simp only [RE.eval, eval_rv]
    rw [f11, powG_of_ExpR (R11.spok hP).s2m (nrm_nonneg _ _)]
  obtain ⟨q13, c13⟩ := nrmC_spec O ω aV nZ nNb nD nD nNb rNbv σ12 P.b
    ((R12.n nd (by decide)).trans hd) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (R12.spok hP).b (R12.spok hP).bi
  have f13 : σ13.r rNbv = nrm P.b v := by
    rw [h13, q13, (R12.n nZ (by decide)).trans hz, R12.vec aV (by decide)]
  have f14 : σ14.r rIb = ind (0 < nrm P.b v - P.Rb) := by
    rw [h14, den_setR_r, Function.update_self]
    simp only [eval_indE, RE.eval, eval_rv]
    simp only [f13, (R13.spok hP).Rb]
  have g14 : σ14.r rNbv = nrm P.b v := by
    rw [← f13]; rw [h14, den_r O ω (by decide)]
  have f15 : σ15.r rNbv2 = nrm P.b v ^ (2 - P.b) := by
    rw [h15, den_setR_r, Function.update_self]
    simp only [RE.eval, eval_rv]
    rw [g14, powG_of_ExpR (R14.spok hP).b2m (nrm_nonneg _ _)]
  have g15 : σ15.r rNbv = nrm P.b v := by
    rw [← f13]; rw [h15, den_r O ω (by decide), h14, den_r O ω (by decide)]
  have f16 : σ16.r rNbvb1 = nrm P.b v ^ (P.b - 1) := by
    rw [h16, den_setR_r, Function.update_self]
    simp only [RE.eval, eval_rv]
    rw [g15, powG_of_ExpR (R15.spok hP).bm1 (nrm_nonneg _ _)]
  have e1 : σ16.r rNsuP = nrm P.s u ^ (2 - P.s) := by
    rw [← f12]; rw [h16, den_r O ω (by decide), h15, den_r O ω (by decide), h14, den_r O ω (by decide), h13, den_r O ω (by decide)]
  have e4 : σ16.r rI1 = ind (0 < nrm 1 u - P.R1) := by
    rw [← f9]; rw [h16, den_r O ω (by decide), h15, den_r O ω (by decide), h14, den_r O ω (by decide), h13, den_r O ω (by decide), h12, den_r O ω (by decide), h11, den_r O ω (by decide), h10, den_r O ω (by decide)]
  have e5 : σ16.r rIa = ind (0 < nrm P.a (u + v) - 1) := by
    rw [← f10]; rw [h16, den_r O ω (by decide), h15, den_r O ω (by decide), h14, den_r O ω (by decide), h13, den_r O ω (by decide), h12, den_r O ω (by decide), h11, den_r O ω (by decide)]
  have e6 : σ16.r rIb = ind (0 < nrm P.b v - P.Rb) := by
    rw [← f14]; rw [h16, den_r O ω (by decide), h15, den_r O ω (by decide)]
  have e2 : σ16.r rNbv2 = nrm P.b v ^ (2 - P.b) := by
    rw [← f15]; rw [h16, den_r O ω (by decide)]
  have ega : vecOf σ16 aGa 0 = gradNorm P.a (u + v) := by
    have : σ16.arr aGa = σ4.arr aGa := by
      rw [h16, den_arr O ω (by decide), h15, den_arr O ω (by decide), h14, den_arr O ω (by decide), h13, den_arr O ω (by decide), h12, den_arr O ω (by decide), h11, den_arr O ω (by decide), h10, den_arr O ω (by decide), h9, den_arr O ω (by decide), h8, den_arr O ω (by decide), h7, den_arr O ω (by decide), h6, den_arr O ω (by decide), h5, den_arr O ω (by decide)]
    unfold vecOf; rw [this]; exact f4
  have egc : vecOf σ16 aGc 0 =
      (fun k => ∑ i ∈ Finset.range n, ind (0 < cutVal Cs i (u + v) - σ.r rH) * (Cs i).1 k) := by
    have : σ16.arr aGc = σ7.arr aGc := by
      rw [h16, den_arr O ω (by decide), h15, den_arr O ω (by decide), h14, den_arr O ω (by decide), h13, den_arr O ω (by decide), h12, den_arr O ω (by decide), h11, den_arr O ω (by decide), h10, den_arr O ω (by decide), h9, den_arr O ω (by decide), h8, den_arr O ω (by decide)]
    unfold vecOf; rw [this]; exact f7
  obtain ⟨r1, r2, r3⟩ := sgF_spec O ω σ16 P u v g (gradNorm P.a (u + v))
    (fun k => ∑ i ∈ Finset.range n, ind (0 < cutVal Cs i (u + v) - σ.r rH) * (Cs i).1 k)
    (subgrad P n Cs (σ.r rH) g u v).1 (subgrad P n Cs (σ.r rH) g u v).2
    (nrm P.s u ^ (2 - P.s)) (nrm P.b v ^ (2 - P.b)) (nrm P.b v ^ (P.b - 1))
    (ind (0 < nrm 1 u - P.R1)) (ind (0 < nrm P.a (u + v) - 1)) (ind (0 < nrm P.b v - P.Rb))
    ((R16.n nd (by decide)).trans hd) ((R16.n nZ (by decide)).trans hz) (R16.spok hP)
    (R16.vec aU (by decide) 0) (R16.vec aV (by decide) 0)
    (by rw [R16.n nJB (by decide)]; exact R16.vec aGB (by decide) _) ega egc
    e1 e2 f16 e4 e5 e6 (fun k => rfl) (fun k => rfl)
  refine ⟨r1, r2, ?_⟩
  obtain ⟨W1, W2, W3, W4⟩ := qbound hdQ hnQ
  have hW2 : n * (100 * (d + 1)) ≤ 100 * (Q + 1) ^ 2 := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ W3
  have hW3 : d * (40 * (n + 1)) ≤ 40 * (Q + 1) ^ 2 := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ W4
  have hga : gaE.len + 14 ≤ 200 := by decide
  have k1 : σ1.clock = σ.clock + 2 + d * 37 := hc1
  have k2 : σ2.clock ≤ σ1.clock + 60 * (d + 1) := c2
  have k3 : σ3.clock = σ2.clock + 11 := by rw [h3, den_setR_clock]; rfl
  have k4 : σ4.clock ≤ σ3.clock + 2 + d * 200 := by
    rw [h4, c4]; have := Nat.mul_le_mul_left d hga; omega
  have k5 : σ5.clock = σ4.clock + 2 := by rw [h5, den_setN_clock]; rfl
  have k6 : σ6.clock ≤ σ5.clock + 2 + n * (100 * (d + 1)) := c6
  have k7 : σ7.clock ≤ σ6.clock + 2 + d * (40 * (n + 1)) := c7
  have k8 : σ8.clock ≤ σ7.clock + 60 * (d + 1) := c8
  have k9 : σ9.clock = σ8.clock + 12 := by rw [h9, den_setR_clock]; rfl
  have k10 : σ10.clock = σ9.clock + 11 := by rw [h10, den_setR_clock]; rfl
  have k11 : σ11.clock ≤ σ10.clock + 60 * (d + 1) := c11
  have k12 : σ12.clock = σ11.clock + 11 := by rw [h12, den_setR_clock]; rfl
  have k13 : σ13.clock ≤ σ12.clock + 60 * (d + 1) := c13
  have k14 : σ14.clock = σ13.clock + 12 := by rw [h14, den_setR_clock]; rfl
  have k15 : σ15.clock = σ14.clock + 11 := by rw [h15, den_setR_clock]; rfl
  have k16 : σ16.clock = σ15.clock + 11 := by rw [h16, den_setR_clock]; rfl
  exact clk_sg k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 r3 W2 hW2 hW3

end NSI.PHI

namespace NSI

theorem PhiC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP) (n : ℕ)
    (Cs : ℕ → Vec d × ℝ) (Q : ℕ), Base σ → SPok σ P → d ≤ Q → n ≤ Q → σ.n sN = n →
    CutsOK σ n Cs →
    (den O ω PhiC σ).r rPhi =
      Phi P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) (vecOf σ aU 0) (vecOf σ aV 0) ∧
    (den O ω PhiC σ).clock ≤ σ.clock + C * (Q + 1) ^ k :=
  ⟨1000, 2, fun O ω σ P n Cs Q hB hP hdQ hnQ hn hC =>
    PHI.PhiC_main O ω σ P n Cs Q hB hP hdQ hnQ hn hC⟩

theorem violC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP) (n : ℕ)
    (Cs : ℕ → Vec d × ℝ) (Q : ℕ), Base σ → SPok σ P → d ≤ Q → n ≤ Q → σ.n sN = n →
    CutsOK σ n Cs →
    (den O ω violC σ).r rVi = viol P n Cs (σ.r rH) (vecOf σ aU 0) (vecOf σ aV 0) ∧
    (den O ω violC σ).clock ≤ σ.clock + C * (Q + 1) ^ k :=
  ⟨1000, 2, fun O ω σ P n Cs Q hB hP hdQ hnQ hn hC =>
    PHI.violC_main O ω σ P n Cs Q hB hP hdQ hnQ hn hC⟩

theorem sgC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP) (n : ℕ)
    (Cs : ℕ → Vec d × ℝ) (Q : ℕ), Base σ → SPok σ P → d ≤ Q → n ≤ Q → σ.n sN = n →
    CutsOK σ n Cs →
    vecOf (den O ω sgC σ) aGu 0 =
      (subgrad P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) (vecOf σ aU 0) (vecOf σ aV 0)).1 ∧
    vecOf (den O ω sgC σ) aGv 0 =
      (subgrad P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) (vecOf σ aU 0) (vecOf σ aV 0)).2 ∧
    (den O ω sgC σ).clock ≤ σ.clock + C * (Q + 1) ^ k :=
  ⟨3000, 2, fun O ω σ P n Cs Q hB hP hdQ hnQ hn hC =>
    PHI.sgC_main O ω σ P n Cs Q hB hP hdQ hnQ hn hC⟩

end NSI
end

section
open NondualStable.Optimization

namespace NSI.PRSOLVE

open NSI

variable {d : ℕ} (O : Oracle d) (ω : Tape)

theorem fill_succ (o j : ℕ) (f base : ℕ → ℝ) (v : ℝ) (hv : v = f j) :
    Function.update (fun m => if o ≤ m ∧ m < o + j then f (m - o) else base m) (o + j) v =
      (fun m => if o ≤ m ∧ m < o + (j + 1) then f (m - o) else base m) := by
  funext m
  by_cases hm : m = o + j
  · subst hm; simp [hv]
  · rw [Function.update_of_ne hm]
    by_cases h3 : o ≤ m ∧ m < o + j
    · rw [if_pos h3, if_pos ⟨h3.1, by omega⟩]
    · rw [if_neg h3, if_neg (by omega)]

theorem fill_at (o j : ℕ) (f base : ℕ → ℝ) :
    (fun m => if o ≤ m ∧ m < o + j then f (m - o) else base m) (o + j) = base (o + j) := by
  simp

theorem vecOf_congr {σ τ : HState d} {A : Fin NA} {o : ℕ} (h : τ.arr A = σ.arr A) :
    vecOf τ A o = vecOf σ A o := by
  funext k; simp [vecOf_apply, h]

theorem loop_setA2 (i n o : Fin NN) (A B : Fin NA) (e1 e2 : RE) (σ : HState d) (f g : ℕ → ℝ)
    (hio : i ≠ o) (hAB : A ≠ B)
    (hf : ∀ j < σ.n n, ∀ τ : HState d, τ.n i = j →
      Agree (.loop i n (seqs [.setA A o i e1, .setA B o i e2])) σ τ →
      τ.arr A = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then f (m - σ.n o) else σ.arr A m) →
      τ.arr B = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then g (m - σ.n o) else σ.arr B m) →
      e1.eval τ = f j)
    (hg : ∀ j < σ.n n, ∀ τ : HState d, τ.n i = j →
      Agree (.loop i n (seqs [.setA A o i e1, .setA B o i e2])) σ τ →
      τ.arr A = (fun m => if σ.n o ≤ m ∧ m < σ.n o + (j + 1) then f (m - σ.n o) else σ.arr A m) →
      τ.arr B = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then g (m - σ.n o) else σ.arr B m) →
      e2.eval τ = g j) :
    (den O ω (.loop i n (seqs [.setA A o i e1, .setA B o i e2])) σ).arr A =
        (fun m => if σ.n o ≤ m ∧ m < σ.n o + σ.n n then f (m - σ.n o) else σ.arr A m) ∧
    (den O ω (.loop i n (seqs [.setA A o i e1, .setA B o i e2])) σ).arr B =
        (fun m => if σ.n o ≤ m ∧ m < σ.n o + σ.n n then g (m - σ.n o) else σ.arr B m) ∧
    (den O ω (.loop i n (seqs [.setA A o i e1, .setA B o i e2])) σ).clock =
        σ.clock + 2 + σ.n n * (e1.len + e2.len + 25) := by
  obtain ⟨τ, ⟨hIA, hIB, hc⟩, -, -, hden⟩ :=
    loop_rule O ω i n (seqs [.setA A o i e1, .setA B o i e2]) σ
    (fun j τ => τ.arr A =
        (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then f (m - σ.n o) else σ.arr A m) ∧
      τ.arr B = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then g (m - σ.n o) else σ.arr B m) ∧
      τ.clock = σ.clock + 1 + j * (e1.len + e2.len + 25))
    (by simp [seqs, Cmd.wN]) (by
      refine ⟨?_, ?_, by simp [loopInit]⟩ <;> funext m <;> simp [loopInit]) (by
      intro j hj τ ⟨h1, h2, h3⟩ hi hA
      have hon : τ.n o = σ.n o := hA.n o (by simp [seqs, Cmd.wN, hio])
      have hA1 : Agree (.loop i n (seqs [.setA A o i e1, .setA B o i e2])) σ
          {τ with clock := τ.clock + 1} := hA.trans (Agree.clockUp _ τ 1)
      have hfe := hf j hj {τ with clock := τ.clock + 1} hi hA1 h1 h2
      have hτ2A : (den O ω (.setA A o i e1) {τ with clock := τ.clock + 1}).arr A =
          (fun m => if σ.n o ≤ m ∧ m < σ.n o + (j + 1) then f (m - σ.n o) else σ.arr A m) := by
        rw [den_setA_arr, Function.update_self]
        show Function.update (τ.arr A) (τ.n o + τ.n i) _ = _
        rw [hon, hi, h1]; exact fill_succ _ _ _ _ _ hfe
      have hτ2B : (den O ω (.setA A o i e1) {τ with clock := τ.clock + 1}).arr B = τ.arr B := by
        rw [den_setA_arr, Function.update_of_ne hAB.symm]
      have hA2 : Agree (.loop i n (seqs [.setA A o i e1, .setA B o i e2])) σ
          (den O ω (.setA A o i e1) {τ with clock := τ.clock + 1}) :=
        hA1.trans ((agree_den O ω _ _).weaken ((sub_seq_left _ _).trans (sub_loop i n _)))
      have hge := hg j hj (den O ω (.setA A o i e1) {τ with clock := τ.clock + 1}) hi hA2 hτ2A (hτ2B.trans h2)
      refine ⟨?_, ?_, ?_⟩
      · show (den O ω (.setA B o i e2)
          (den O ω (.setA A o i e1) {τ with clock := τ.clock + 1})).arr A = _
        rw [den_setA_arr, Function.update_of_ne hAB, hτ2A]
      · show (den O ω (.setA B o i e2)
          (den O ω (.setA A o i e1) {τ with clock := τ.clock + 1})).arr B = _
        rw [den_setA_arr, Function.update_self, hτ2B]
        show Function.update (τ.arr B) (τ.n o + τ.n i) _ = _
        rw [hon, hi, h2]; exact fill_succ _ _ _ _ _ hge
      · show (den O ω (.setA B o i e2)
          (den O ω (.setA A o i e1) {τ with clock := τ.clock + 1})).clock + 2 = _
        simp only [den_setA_clock]; rw [h3]; ring)
  rw [hden]
  exact ⟨hIA, hIB, by simp only [hc]; ring⟩

theorem loop_RA2 (i n o : Fin NN) (x : Fin NR) (A B : Fin NA) (e0 e1 e2 : RE) (σ : HState d)
    (r f g : ℕ → ℝ) (hio : i ≠ o) (hAB : A ≠ B)
    (hr : ∀ j < σ.n n, ∀ τ : HState d, τ.n i = j →
      Agree (.loop i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2])) σ τ →
      τ.arr A = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then f (m - σ.n o) else σ.arr A m) →
      τ.arr B = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then g (m - σ.n o) else σ.arr B m) →
      e0.eval τ = r j)
    (hf : ∀ j < σ.n n, ∀ τ : HState d, τ.n i = j →
      Agree (.loop i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2])) σ τ →
      τ.r x = r j →
      τ.arr A = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then f (m - σ.n o) else σ.arr A m) →
      τ.arr B = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then g (m - σ.n o) else σ.arr B m) →
      e1.eval τ = f j)
    (hg : ∀ j < σ.n n, ∀ τ : HState d, τ.n i = j →
      Agree (.loop i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2])) σ τ →
      τ.r x = r j →
      τ.arr A = (fun m => if σ.n o ≤ m ∧ m < σ.n o + (j + 1) then f (m - σ.n o) else σ.arr A m) →
      τ.arr B = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then g (m - σ.n o) else σ.arr B m) →
      e2.eval τ = g j) :
    (den O ω (.loop i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2])) σ).arr A =
        (fun m => if σ.n o ≤ m ∧ m < σ.n o + σ.n n then f (m - σ.n o) else σ.arr A m) ∧
    (den O ω (.loop i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2])) σ).arr B =
        (fun m => if σ.n o ≤ m ∧ m < σ.n o + σ.n n then g (m - σ.n o) else σ.arr B m) ∧
    (den O ω (.loop i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2])) σ).clock =
        σ.clock + 2 + σ.n n * (e0.len + e1.len + e2.len + 27) := by
  obtain ⟨τ, ⟨hIA, hIB, hc⟩, -, -, hden⟩ :=
    loop_rule O ω i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2]) σ
    (fun j τ => τ.arr A =
        (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then f (m - σ.n o) else σ.arr A m) ∧
      τ.arr B = (fun m => if σ.n o ≤ m ∧ m < σ.n o + j then g (m - σ.n o) else σ.arr B m) ∧
      τ.clock = σ.clock + 1 + j * (e0.len + e1.len + e2.len + 27))
    (by simp [seqs, Cmd.wN]) (by
      refine ⟨?_, ?_, by simp [loopInit]⟩ <;> funext m <;> simp [loopInit]) (by
      intro j hj τ ⟨h1, h2, h3⟩ hi hA
      have hon : τ.n o = σ.n o := hA.n o (by simp [seqs, Cmd.wN, hio])
      have hA1 : Agree (.loop i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2])) σ
          {τ with clock := τ.clock + 1} := hA.trans (Agree.clockUp _ τ 1)
      have hre := hr j hj {τ with clock := τ.clock + 1} hi hA1 h1 h2
      have hA1' : Agree (.loop i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2])) σ
          (den O ω (.setR x e0) {τ with clock := τ.clock + 1}) :=
        hA1.trans ((agree_den O ω _ _).weaken ((sub_seq_left _ _).trans (sub_loop i n _)))
      have hx1 : (den O ω (.setR x e0) {τ with clock := τ.clock + 1}).r x = r j := by
        rw [den_setR_r, Function.update_self, hre]
      have hfe := hf j hj (den O ω (.setR x e0) {τ with clock := τ.clock + 1}) hi hA1' hx1 h1 h2
      set τ1 := den O ω (.setR x e0) {τ with clock := τ.clock + 1} with hτ1
      have hτ1n : τ1.n = τ.n := rfl
      have hτ1a : τ1.arr = τ.arr := rfl
      have hτ2A : (den O ω (.setA A o i e1) τ1).arr A =
          (fun m => if σ.n o ≤ m ∧ m < σ.n o + (j + 1) then f (m - σ.n o) else σ.arr A m) := by
        rw [den_setA_arr, Function.update_self, hτ1n, hτ1a, hon, hi, h1]
        exact fill_succ _ _ _ _ _ hfe
      have hτ2B : (den O ω (.setA A o i e1) τ1).arr B = τ.arr B := by
        rw [den_setA_arr, Function.update_of_ne hAB.symm, hτ1a]
      have hA2 : Agree (.loop i n (seqs [.setR x e0, .setA A o i e1, .setA B o i e2])) σ
          (den O ω (.setA A o i e1) τ1) :=
        hA1'.trans ((agree_den O ω _ _).weaken
          ((sub_seq_left _ _).trans ((sub_seq_right _ _).trans (sub_loop i n _))))
      have hx2 : (den O ω (.setA A o i e1) τ1).r x = r j := by rw [den_setA_r]; exact hx1
      have hge := hg j hj (den O ω (.setA A o i e1) τ1) hi hA2 hx2 hτ2A (hτ2B.trans h2)
      refine ⟨?_, ?_, ?_⟩
      · show (den O ω (.setA B o i e2) (den O ω (.setA A o i e1) τ1)).arr A = _
        rw [den_setA_arr, Function.update_of_ne hAB, hτ2A]
      · show (den O ω (.setA B o i e2) (den O ω (.setA A o i e1) τ1)).arr B = _
        rw [den_setA_arr, Function.update_self, hτ2B, den_setA_n, hτ1n, hon, hi, h2]
        exact fill_succ _ _ _ _ _ hge
      · show (den O ω (.setA B o i e2) (den O ω (.setA A o i e1) τ1)).clock + 2 = _
        simp only [den_setA_clock, τ1, den_setR_clock]; rw [h3]; ring)
  rw [hden]
  exact ⟨hIA, hIB, by simp only [hc]; ring⟩

def fN : List (Fin NN) :=
  [nd, nZ, nNa, nD, nNaMD, nNb, nNbMD, nTDMnb, nLp1, nL, nOne, nLm1, nTwo, nK2, sN, nJB]
def fR : List (Fin NR) := [pR1, pRb, pMu, pEta, pRho, pM, pStep, pSig, pThr, rH, rGam]
def fA : List (Fin NA) := [aCg, aCc, aGB, aY]

def frameOK (c : Cmd) : Bool :=
  fN.all (fun i => !c.wN i) && fR.all (fun x => !c.wR x) && fA.all (fun A => !c.wA A)

structure Frame (σ τ : HState d) : Prop where
  n : ∀ i ∈ fN, τ.n i = σ.n i
  r : ∀ x ∈ fR, τ.r x = σ.r x
  a : ∀ A ∈ fA, τ.arr A = σ.arr A

theorem Frame.refl (σ : HState d) : Frame σ σ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.trans {σ τ υ : HState d} (h₁ : Frame σ τ) (h₂ : Frame τ υ) : Frame σ υ :=
  ⟨fun i hi => (h₂.n i hi).trans (h₁.n i hi), fun x hx => (h₂.r x hx).trans (h₁.r x hx),
    fun A hA => (h₂.a A hA).trans (h₁.a A hA)⟩

theorem frame_clock (σ : HState d) (k : ℕ) : Frame σ {σ with clock := k} :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem frame_of_agree {c : Cmd} {σ τ : HState d} (h : Agree c σ τ) (hc : frameOK c = true) :
    Frame σ τ := by
  simp only [frameOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    at hc
  exact ⟨fun i hi => h.n i (hc.1.1 i hi), fun x hx => h.r x (hc.1.2 x hx),
    fun A hA => h.arr A (hc.2 A hA)⟩

theorem frame_den (c : Cmd) (hc : frameOK c = true) (σ : HState d) :
    Frame σ (den O ω c σ) := frame_of_agree (agree_den O ω c σ) hc

theorem expR_tr {σ τ : HState d} {p q : Fin NN} {e : ℝ} (h : ExpR σ p q e)
    (hp : τ.n p = σ.n p) (hq : τ.n q = σ.n q) : ExpR τ p q e :=
  ⟨by rw [hq]; exact h.pos, by rw [hp, hq]; exact h.eq⟩

theorem Frame.spok {σ τ : HState d} {P : SP} (F : Frame σ τ) (h : SPok σ P) : SPok τ P := by
  have hn : ∀ i ∈ fN, τ.n i = σ.n i := F.n
  have hr : ∀ x ∈ fR, τ.r x = σ.r x := F.r
  exact
  { a := expR_tr h.a (hn _ (by decide)) (hn _ (by decide))
    ai := expR_tr h.ai (hn _ (by decide)) (hn _ (by decide))
    am1 := expR_tr h.am1 (hn _ (by decide)) (hn _ (by decide))
    b := expR_tr h.b (hn _ (by decide)) (hn _ (by decide))
    bi := expR_tr h.bi (hn _ (by decide)) (hn _ (by decide))
    bm1 := expR_tr h.bm1 (hn _ (by decide)) (hn _ (by decide))
    b2m := expR_tr h.b2m (hn _ (by decide)) (hn _ (by decide))
    s := expR_tr h.s (hn _ (by decide)) (hn _ (by decide))
    si := expR_tr h.si (hn _ (by decide)) (hn _ (by decide))
    sm1 := expR_tr h.sm1 (hn _ (by decide)) (hn _ (by decide))
    s2m := expR_tr h.s2m (hn _ (by decide)) (hn _ (by decide))
    one := expR_tr h.one (hn _ (by decide)) (hn _ (by decide))
    half := expR_tr h.half (hn _ (by decide)) (hn _ (by decide))
    R1 := (hr _ (by decide)).trans h.R1
    Rb := (hr _ (by decide)).trans h.Rb
    mu := (hr _ (by decide)).trans h.mu
    eta := (hr _ (by decide)).trans h.eta
    rho := (hr _ (by decide)).trans h.rho
    M := (hr _ (by decide)).trans h.M
    step := (hr _ (by decide)).trans h.step
    sig := (hr _ (by decide)).trans h.sig
    thr := (hr _ (by decide)).trans h.thr
    K := (hn _ (by decide)).trans h.K }

structure Ctx (σ : HState d) (P : SP) (n : ℕ) (Cs : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d) :
    Prop where
  base : Base σ
  sp : SPok σ P
  hsN : σ.n sN = n
  cuts : CutsOK σ n Cs
  h : σ.r rH = h
  g : vecOf σ aGB (σ.n nJB) = g

theorem Ctx.fr {σ τ : HState d} {P : SP} {n : ℕ} {Cs : ℕ → Vec d × ℝ} {h : ℝ} {g : Vec d}
    (c : Ctx σ P n Cs h g) (F : Frame σ τ) : Ctx τ P n Cs h g where
  base := ⟨(F.n nd (by decide)).trans c.base.d, (F.n nZ (by decide)).trans c.base.z⟩
  sp := F.spok c.sp
  hsN := (F.n sN (by decide)).trans c.hsN
  cuts := fun i hi => by
    refine ⟨?_, ?_⟩
    · rw [vecOf_congr (F.a aCg (by decide))]; exact (c.cuts i hi).1
    · rw [F.a aCc (by decide)]; exact (c.cuts i hi).2
  h := (F.r rH (by decide)).trans c.h
  g := by rw [vecOf_congr (F.a aGB (by decide)), F.n nJB (by decide)]; exact c.g

theorem copyC_spec (A B : Fin NA) (k : Fin NN) (σ : HState d) (hd : σ.n nd = d)
    (hz : σ.n nZ = 0) (hk : k ≠ nZ) (hAB : A ≠ B) :
    vecOf (den O ω (copyC A B k) σ) B 0 = vecOf σ A 0 ∧
    (den O ω (copyC A B k) σ).clock = σ.clock + 2 + d * 25 := by
  obtain ⟨h1, h2⟩ := loop_setA O ω k nd nZ B (av A nZ k) σ (fun j => σ.arr A j) hk (by
    intro j _ τ hi hA _
    have har : τ.arr A = σ.arr A := hA.arr A (by simp [Cmd.wA]; exact hAB.symm)
    have hzz : τ.n nZ = σ.n nZ := hA.n nZ (by simp [Cmd.wN]; exact hk)
    simp only [eval_av, har, hzz, hz, hi, zero_add])
  refine ⟨?_, ?_⟩
  · rw [hz, hd] at h1
    show vecOf (den O ω (.loop k nd (.setA B nZ k (av A nZ k))) σ) B 0 = _
    rw [vecOf_of_fill h1]
    funext k; simp
  · show (den O ω (.loop k nd (.setA B nZ k (av A nZ k))) σ).clock = _
    rw [h2, hd]; rfl

end NSI.PRSOLVE
end

section
open NondualStable.Optimization

namespace NSI.PRSOLVE

open NSI

variable {d : ℕ} (O : Oracle d) (ω : Tape)

def sgS2 : Cmd := .ifR (rv rPhi) (rv rBval)
  (seqs [copyC aU aBu kG, copyC aV aBv kG, .setR rBval (rv rPhi)]) .skip

def sgS4 : Cmd :=
  .loop kG nd (seqs [.setA aU nZ kG (.sub (av aU nZ kG) (.mul (rv pStep) (av aGu nZ kG))),
                     .setA aV nZ kG (.sub (av aV nZ kG) (.mul (rv pStep) (av aGv nZ kG)))])

def sgS8 : Cmd := .ifR (.mul (rv pRho) (rv pRho)) (rv rR2)
  (seqs [.setR rSc (.div (rv pRho) (.pow (rv rR2) nOne nTwo)),
         .loop kG nd (seqs [.setA aU nZ kG (.mul (rv rSc) (av aU nZ kG)),
                            .setA aV nZ kG (.mul (rv rSc) (av aV nZ kG))])]) .skip

theorem sgStepC_eq : sgStepC = seqs [PhiC, sgS2, sgC, sgS4, dotC aU nZ aU nZ rDu,
    dotC aV nZ aV nZ rDv, .setR rR2 (.add (rv rDu) (rv rDv)), sgS8] := rfl

theorem sgS2_spec (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    vecOf (den O ω sgS2 σ) aBu 0 =
      (if σ.r rPhi < σ.r rBval then vecOf σ aU 0 else vecOf σ aBu 0) ∧
    vecOf (den O ω sgS2 σ) aBv 0 =
      (if σ.r rPhi < σ.r rBval then vecOf σ aV 0 else vecOf σ aBv 0) ∧
    (den O ω sgS2 σ).r rBval = (if σ.r rPhi < σ.r rBval then σ.r rPhi else σ.r rBval) ∧
    (den O ω sgS2 σ).clock ≤ σ.clock + 100 * (d + 1) := by
  rw [sgS2, den_ifR, eval_rv, eval_rv]
  by_cases hb : σ.r rPhi < σ.r rBval
  · simp only [if_pos hb]
    rw [den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_nil]
    set σ' : HState d := {σ with clock := σ.clock + (rv rPhi).len + (rv rBval).len + 2}
      with hσ'
    obtain ⟨c1v, c1c⟩ := copyC_spec O ω aU aBu kG σ' hd hz (by decide) (by decide)
    set σa := den O ω (copyC aU aBu kG) σ' with hσa
    have had : σa.n nd = d := (den_n O ω (by decide) σ').trans hd
    have haz : σa.n nZ = 0 := (den_n O ω (by decide) σ').trans hz
    obtain ⟨c2v, c2c⟩ := copyC_spec O ω aV aBv kG σa had haz (by decide) (by decide)
    set σb := den O ω (copyC aV aBv kG) σa with hσb
    have e1 : σb.arr aBu = σa.arr aBu := den_arr O ω (by decide) σa
    have e2 : σa.arr aV = σ'.arr aV := den_arr O ω (by decide) σ'
    have e3 : σb.r rPhi = σ.r rPhi :=
      (den_r O ω (by decide) σa).trans (den_r O ω (by decide) σ')
    refine ⟨?_, ?_, ?_, ?_⟩
    · show vecOf σb aBu 0 = _
      rw [vecOf_congr e1, c1v]; rfl
    · show vecOf σb aBv 0 = _
      rw [c2v, vecOf_congr e2]; rfl
    · rw [den_setR_r, Function.update_self, eval_rv, e3]
    · rw [den_setR_clock, c2c, c1c]
      simp only [σ', rv, RE.len]; omega
  · rw [if_neg hb, den_skip]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [if_neg hb]; try rfl
    · simp only [if_neg hb]; try rfl
    · simp only [if_neg hb]; try rfl
    show σ.clock + (rv rPhi).len + (rv rBval).len + 2 ≤ _
    simp only [rv, RE.len]; omega

theorem sgS4_spec (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    vecOf (den O ω sgS4 σ) aU 0 = vecOf σ aU 0 - σ.r pStep • vecOf σ aGu 0 ∧
    vecOf (den O ω sgS4 σ) aV 0 = vecOf σ aV 0 - σ.r pStep • vecOf σ aGv 0 ∧
    (den O ω sgS4 σ).clock ≤ σ.clock + 100 * (d + 1) := by
  obtain ⟨h1, h2, h3⟩ := loop_setA2 O ω kG nd nZ aU aV
    (.sub (av aU nZ kG) (.mul (rv pStep) (av aGu nZ kG)))
    (.sub (av aV nZ kG) (.mul (rv pStep) (av aGv nZ kG))) σ
    (fun j => σ.arr aU j - σ.r pStep * σ.arr aGu j)
    (fun j => σ.arr aV j - σ.r pStep * σ.arr aGv j) (by decide) (by decide)
    (by
      intro j _ τ hi hA h1 _
      have hzz : τ.n nZ = σ.n nZ := hA.n nZ (by decide)
      have hst : τ.r pStep = σ.r pStep := hA.r pStep (by decide)
      have hg : τ.arr aGu = σ.arr aGu := hA.arr aGu (by decide)
      simp only [RE.eval, eval_av, eval_rv, hzz, hz, hi, hst, hg, h1, zero_add]
      rw [if_neg (by omega)])
    (by
      intro j _ τ hi hA _ h2
      have hzz : τ.n nZ = σ.n nZ := hA.n nZ (by decide)
      have hst : τ.r pStep = σ.r pStep := hA.r pStep (by decide)
      have hg : τ.arr aGv = σ.arr aGv := hA.arr aGv (by decide)
      simp only [RE.eval, eval_av, eval_rv, hzz, hz, hi, hst, hg, h2, zero_add]
      rw [if_neg (by omega)])
  rw [hz, hd] at h1 h2
  rw [hd] at h3
  refine ⟨?_, ?_, ?_⟩
  · rw [sgS4, vecOf_of_fill (f := fun j => σ.arr aU j - σ.r pStep * σ.arr aGu j) h1]; funext k; simp
  · rw [sgS4, vecOf_of_fill (f := fun j => σ.arr aV j - σ.r pStep * σ.arr aGv j) h2]; funext k; simp
  · rw [sgS4, h3]; simp only [RE.len, av, rv]; omega

theorem sgS567_spec (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    (den O ω (.setR rR2 (.add (rv rDu) (rv rDv)))
      (den O ω (dotC aV nZ aV nZ rDv) (den O ω (dotC aU nZ aU nZ rDu) σ))).r rR2 =
      dotV (vecOf σ aU 0) (vecOf σ aU 0) + dotV (vecOf σ aV 0) (vecOf σ aV 0) ∧
    (den O ω (.setR rR2 (.add (rv rDu) (rv rDv)))
      (den O ω (dotC aV nZ aV nZ rDv) (den O ω (dotC aU nZ aU nZ rDu) σ))).clock ≤
      σ.clock + 100 * (d + 1) := by
  obtain ⟨d1, c1⟩ := dotC_spec O ω aU nZ aU nZ rDu σ hd (by decide) (by decide)
  set σ5 := den O ω (dotC aU nZ aU nZ rDu) σ with hσ5
  have h5d : σ5.n nd = d := (den_n O ω (by decide) σ).trans hd
  have h5z : σ5.n nZ = 0 := (den_n O ω (by decide) σ).trans hz
  have h5a : σ5.arr aV = σ.arr aV := den_arr O ω (by decide) σ
  obtain ⟨d2, c2⟩ := dotC_spec O ω aV nZ aV nZ rDv σ5 h5d (by decide) (by decide)
  set σ6 := den O ω (dotC aV nZ aV nZ rDv) σ5 with hσ6
  have e1 : σ6.r rDu = dotV (vecOf σ aU 0) (vecOf σ aU 0) := by
    rw [show σ6.r rDu = σ5.r rDu from den_r O ω (by decide) σ5, d1, hz]
  have e2 : σ6.r rDv = dotV (vecOf σ aV 0) (vecOf σ aV 0) := by
    rw [d2, h5z, vecOf_congr h5a]
  refine ⟨?_, ?_⟩
  · rw [den_setR_r, Function.update_self]
    simp only [RE.eval, eval_rv, rv] at e1 e2 ⊢
    rw [e1, e2]
  · rw [den_setR_clock]
    simp only [rv, RE.len]
    omega

theorem dotV_self_nonneg (x : Vec d) : 0 ≤ dotV x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem sgS8_spec (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0)
    (hh : ExpR σ nOne nTwo (1 / 2))
    (hr : σ.r rR2 = dotV (vecOf σ aU 0) (vecOf σ aU 0) + dotV (vecOf σ aV 0) (vecOf σ aV 0)) :
    vecOf (den O ω sgS8 σ) aU 0 = (projB (σ.r pRho) (vecOf σ aU 0) (vecOf σ aV 0)).1 ∧
    vecOf (den O ω sgS8 σ) aV 0 = (projB (σ.r pRho) (vecOf σ aU 0) (vecOf σ aV 0)).2 ∧
    (den O ω sgS8 σ).clock ≤ σ.clock + 100 * (d + 1) := by
  have hr0 : 0 ≤ σ.r rR2 := by
    rw [hr]; exact add_nonneg (dotV_self_nonneg _) (dotV_self_nonneg _)
  rw [sgS8, den_ifR]
  have hev : (RE.mul (rv pRho) (rv pRho)).eval σ = σ.r pRho * σ.r pRho := rfl
  rw [hev, eval_rv]
  by_cases hb : σ.r pRho * σ.r pRho < σ.r rR2
  · rw [if_pos hb, den_seqs_cons, den_seqs_cons, den_seqs_nil]
    have hpj : projB (σ.r pRho) (vecOf σ aU 0) (vecOf σ aV 0) =
        ((σ.r pRho / Real.sqrt (σ.r rR2)) • vecOf σ aU 0,
          (σ.r pRho / Real.sqrt (σ.r rR2)) • vecOf σ aV 0) := by
      simp only [projB]; rw [← hr, if_pos (by rw [sq]; exact hb)]
    rw [hpj]
    set σ' : HState d := {σ with clock := σ.clock + (RE.mul (rv pRho) (rv pRho)).len +
      (rv rR2).len + 2} with hσ'
    set σa := den O ω (.setR rSc (.div (rv pRho) (.pow (rv rR2) nOne nTwo))) σ' with hσa
    have hsc : σa.r rSc = σ.r pRho / Real.sqrt (σ.r rR2) := by
      rw [den_setR_r, Function.update_self]
      show σ.r pRho / powG (σ.r rR2) (σ.n nOne) (σ.n nTwo) = _
      rw [powG_of_ExpR hh hr0, Real.sqrt_eq_rpow]
    have han : σa.n = σ.n := rfl
    have haa : σa.arr = σ.arr := rfl
    have har : σa.r rSc = σa.r rSc := rfl
    obtain ⟨h1, h2, h3⟩ := loop_setA2 O ω kG nd nZ aU aV
      (.mul (rv rSc) (av aU nZ kG)) (.mul (rv rSc) (av aV nZ kG)) σa
      (fun j => σa.r rSc * σ.arr aU j) (fun j => σa.r rSc * σ.arr aV j) (by decide) (by decide)
      (by
        intro j _ τ hi hA h1 _
        have hzz : τ.n nZ = σa.n nZ := hA.n nZ (by decide)
        have hst : τ.r rSc = σa.r rSc := hA.r rSc (by decide)
        simp only [RE.eval, eval_av, eval_rv, hzz, han, hz, hi, hst, h1, zero_add, haa]
        rw [if_neg (by omega)])
      (by
        intro j _ τ hi hA _ h2
        have hzz : τ.n nZ = σa.n nZ := hA.n nZ (by decide)
        have hst : τ.r rSc = σa.r rSc := hA.r rSc (by decide)
        simp only [RE.eval, eval_av, eval_rv, hzz, han, hz, hi, hst, h2, zero_add, haa]
        rw [if_neg (by omega)])
    rw [han, hz, hd, haa] at h1 h2
    rw [han, hd] at h3
    refine ⟨?_, ?_, ?_⟩
    · rw [vecOf_of_fill (f := fun j => σa.r rSc * σ.arr aU j) h1, ← hsc]; funext k; simp
    · rw [vecOf_of_fill (f := fun j => σa.r rSc * σ.arr aV j) h2, ← hsc]; funext k; simp
    · rw [h3, hσa, den_setR_clock]
      simp only [σ', rv, av, RE.len]; omega
  · rw [if_neg hb, den_skip]
    have hpj : projB (σ.r pRho) (vecOf σ aU 0) (vecOf σ aV 0) =
        (vecOf σ aU 0, vecOf σ aV 0) := by
      simp only [projB]; rw [← hr, if_neg (by rw [sq]; exact hb)]
    rw [hpj]
    refine ⟨rfl, rfl, ?_⟩
    show σ.clock + (RE.mul (rv pRho) (rv pRho)).len + (rv rR2).len + 2 ≤ _
    simp only [rv, RE.len]; omega

theorem sgStep_u (P : SP) (n : ℕ) (Cs : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d) (s : SGState d) :
    (sgStep P n Cs h g s).u = (projB P.rho (s.u - P.step • (subgrad P n Cs h g s.u s.v).1)
      (s.v - P.step • (subgrad P n Cs h g s.u s.v).2)).1 := rfl

theorem sgStep_v (P : SP) (n : ℕ) (Cs : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d) (s : SGState d) :
    (sgStep P n Cs h g s).v = (projB P.rho (s.u - P.step • (subgrad P n Cs h g s.u s.v).1)
      (s.v - P.step • (subgrad P n Cs h g s.u s.v).2)).2 := rfl

theorem sgStep_bu (P : SP) (n : ℕ) (Cs : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d) (s : SGState d) :
    (sgStep P n Cs h g s).bu = if Phi P n Cs h g s.u s.v < s.bval then s.u else s.bu := by
  simp only [sgStep, decide_eq_true_eq]

theorem sgStep_bv (P : SP) (n : ℕ) (Cs : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d) (s : SGState d) :
    (sgStep P n Cs h g s).bv = if Phi P n Cs h g s.u s.v < s.bval then s.v else s.bv := by
  simp only [sgStep, decide_eq_true_eq]

theorem sgStep_bval (P : SP) (n : ℕ) (Cs : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d)
    (s : SGState d) : (sgStep P n Cs h g s).bval =
      if Phi P n Cs h g s.u s.v < s.bval then Phi P n Cs h g s.u s.v else s.bval := by
  simp only [sgStep, decide_eq_true_eq]

theorem clk_sg (Q d C1 C3 k1 k3 a : ℕ) (hd : d ≤ Q)
    (ha : a ≤ C1 * (Q + 1) ^ k1 + C3 * (Q + 1) ^ k3 + 500 * (d + 1)) :
    a ≤ (C1 + C3 + 500) * (Q + 1) ^ (k1 + k3 + 1) := by
  have p1 : (Q + 1) ^ k1 ≤ (Q + 1) ^ (k1 + k3 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have p3 : (Q + 1) ^ k3 ≤ (Q + 1) ^ (k1 + k3 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have p0 : d + 1 ≤ (Q + 1) ^ (k1 + k3 + 1) := by
    have := Nat.pow_le_pow_right (n := Q + 1) (by omega) (show 1 ≤ k1 + k3 + 1 by omega)
    rw [pow_one] at this; omega
  calc a ≤ C1 * (Q + 1) ^ k1 + C3 * (Q + 1) ^ k3 + 500 * (d + 1) := ha
    _ ≤ C1 * (Q + 1) ^ (k1 + k3 + 1) + C3 * (Q + 1) ^ (k1 + k3 + 1) +
        500 * (Q + 1) ^ (k1 + k3 + 1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ p1) (Nat.mul_le_mul_left _ p3))
        (Nat.mul_le_mul_left _ p0)
    _ = (C1 + C3 + 500) * (Q + 1) ^ (k1 + k3 + 1) := by ring

end NSI.PRSOLVE

namespace NSI

open NSI.PRSOLVE

theorem sgStepC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP)
    (n : ℕ) (Cs : ℕ → Vec d × ℝ) (Q : ℕ) (s : SGState d), Base σ → SPok σ P → d ≤ Q → n ≤ Q →
    σ.n sN = n → CutsOK σ n Cs →
    vecOf σ aU 0 = s.u → vecOf σ aV 0 = s.v → vecOf σ aBu 0 = s.bu → vecOf σ aBv 0 = s.bv →
    σ.r rBval = s.bval →
    vecOf (den O ω sgStepC σ) aU 0 = (sgStep P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) s).u ∧
    vecOf (den O ω sgStepC σ) aV 0 = (sgStep P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) s).v ∧
    vecOf (den O ω sgStepC σ) aBu 0 = (sgStep P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) s).bu ∧
    vecOf (den O ω sgStepC σ) aBv 0 = (sgStep P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) s).bv ∧
    (den O ω sgStepC σ).r rBval = (sgStep P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) s).bval ∧
    (den O ω sgStepC σ).clock ≤ σ.clock + C * (Q + 1) ^ k := by
  obtain ⟨C1, k1, hPhi⟩ := PhiC_spec_pf
  obtain ⟨C3, k3, hSg⟩ := sgC_spec_pf
  refine ⟨C1 + C3 + 500, k1 + k3 + 1, ?_⟩
  intro d O ω σ P n Cs Q s hB hP hdQ hnQ hsN hC hu hv hbu hbv hbval
  have c0 : Ctx σ P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) := ⟨hB, hP, hsN, hC, rfl, rfl⟩
  generalize σ.r rH = h at c0 ⊢
  generalize vecOf σ aGB (σ.n nJB) = g at c0 ⊢
  rw [sgStepC_eq]
  simp only [den_seqs_cons, den_seqs_nil]

  obtain ⟨hφ, hc1⟩ := hPhi O ω σ P n Cs Q c0.base c0.sp hdQ hnQ c0.hsN c0.cuts
  rw [c0.h, c0.g, hu, hv] at hφ
  set σ1 := den O ω PhiC σ with hσ1
  have c1 : Ctx σ1 P n Cs h g := c0.fr (frame_den O ω PhiC (by decide) σ)
  have h1u : vecOf σ1 aU 0 = s.u := (vecOf_congr (den_arr O ω (by decide) σ)).trans hu
  have h1v : vecOf σ1 aV 0 = s.v := (vecOf_congr (den_arr O ω (by decide) σ)).trans hv
  have h1bu : vecOf σ1 aBu 0 = s.bu := (vecOf_congr (den_arr O ω (by decide) σ)).trans hbu
  have h1bv : vecOf σ1 aBv 0 = s.bv := (vecOf_congr (den_arr O ω (by decide) σ)).trans hbv
  have h1bval : σ1.r rBval = s.bval := (den_r O ω (by decide) σ).trans hbval

  obtain ⟨h2bu, h2bv, h2bval, hc2⟩ := sgS2_spec O ω σ1 c1.base.d c1.base.z
  rw [hφ, h1bval, h1u, h1bu] at h2bu
  rw [hφ, h1bval, h1v, h1bv] at h2bv
  rw [hφ, h1bval] at h2bval
  set σ2 := den O ω sgS2 σ1 with hσ2
  have c2 : Ctx σ2 P n Cs h g := c1.fr (frame_den O ω sgS2 (by decide) σ1)
  have h2u : vecOf σ2 aU 0 = s.u := (vecOf_congr (den_arr O ω (by decide) σ1)).trans h1u
  have h2v : vecOf σ2 aV 0 = s.v := (vecOf_congr (den_arr O ω (by decide) σ1)).trans h1v

  obtain ⟨h3u, h3v, hc3⟩ := hSg O ω σ2 P n Cs Q c2.base c2.sp hdQ hnQ c2.hsN c2.cuts
  rw [c2.h, c2.g, h2u, h2v] at h3u h3v
  set σ3 := den O ω sgC σ2 with hσ3
  have c3 : Ctx σ3 P n Cs h g := c2.fr (frame_den O ω sgC (by decide) σ2)
  have h3U : vecOf σ3 aU 0 = s.u := (vecOf_congr (den_arr O ω (by decide) σ2)).trans h2u
  have h3V : vecOf σ3 aV 0 = s.v := (vecOf_congr (den_arr O ω (by decide) σ2)).trans h2v
  have h3bu : σ3.arr aBu = σ2.arr aBu := den_arr O ω (by decide) σ2
  have h3bv : σ3.arr aBv = σ2.arr aBv := den_arr O ω (by decide) σ2
  have h3bval : σ3.r rBval = σ2.r rBval := den_r O ω (by decide) σ2

  obtain ⟨h4u, h4v, hc4⟩ := sgS4_spec O ω σ3 c3.base.d c3.base.z
  rw [h3U, h3u, c3.sp.step] at h4u
  rw [h3V, h3v, c3.sp.step] at h4v
  set σ4 := den O ω sgS4 σ3 with hσ4
  have c4 : Ctx σ4 P n Cs h g := c3.fr (frame_den O ω sgS4 (by decide) σ3)
  have h4bu : σ4.arr aBu = σ2.arr aBu := (den_arr O ω (by decide) σ3).trans h3bu
  have h4bv : σ4.arr aBv = σ2.arr aBv := (den_arr O ω (by decide) σ3).trans h3bv
  have h4bval : σ4.r rBval = σ2.r rBval := (den_r O ω (by decide) σ3).trans h3bval

  obtain ⟨h7r, hc7⟩ := sgS567_spec O ω σ4 c4.base.d c4.base.z
  set σ5 := den O ω (dotC aU nZ aU nZ rDu) σ4 with hσ5
  set σ6 := den O ω (dotC aV nZ aV nZ rDv) σ5 with hσ6
  set σ7 := den O ω (.setR rR2 (.add (rv rDu) (rv rDv))) σ6 with hσ7
  have F47 : Frame σ4 σ7 :=
    ((frame_den O ω _ (by decide) σ4).trans (frame_den O ω _ (by decide) σ5)).trans
      (frame_den O ω (.setR rR2 (.add (rv rDu) (rv rDv))) (by decide) σ6)
  have c7 : Ctx σ7 P n Cs h g := c4.fr F47
  have h7a : ∀ A : Fin NA, Cmd.wA A (.setR rR2 (.add (rv rDu) (rv rDv))) = false →
      Cmd.wA A (dotC aV nZ aV nZ rDv) = false → Cmd.wA A (dotC aU nZ aU nZ rDu) = false →
      σ7.arr A = σ4.arr A := fun A a b c =>
    (den_arr O ω a σ6).trans ((den_arr O ω b σ5).trans (den_arr O ω c σ4))
  have h7U : vecOf σ7 aU 0 = vecOf σ4 aU 0 := vecOf_congr (h7a aU (by decide) (by decide) (by decide))
  have h7V : vecOf σ7 aV 0 = vecOf σ4 aV 0 := vecOf_congr (h7a aV (by decide) (by decide) (by decide))
  have h7bu : σ7.arr aBu = σ2.arr aBu := (h7a aBu (by decide) (by decide) (by decide)).trans h4bu
  have h7bv : σ7.arr aBv = σ2.arr aBv := (h7a aBv (by decide) (by decide) (by decide)).trans h4bv
  have h7bval : σ7.r rBval = σ2.r rBval :=
    ((den_r O ω (by decide) σ6).trans ((den_r O ω (by decide) σ5).trans
      (den_r O ω (by decide) σ4))).trans h4bval
  rw [← h7U, ← h7V] at h7r

  obtain ⟨h8u, h8v, hc8⟩ := sgS8_spec O ω σ7 c7.base.d c7.base.z c7.sp.half h7r
  rw [c7.sp.rho, h7U, h7V, h4u, h4v] at h8u h8v
  have h8bu : (den O ω sgS8 σ7).arr aBu = σ2.arr aBu := (den_arr O ω (by decide) σ7).trans h7bu
  have h8bv : (den O ω sgS8 σ7).arr aBv = σ2.arr aBv := (den_arr O ω (by decide) σ7).trans h7bv
  have h8bval : (den O ω sgS8 σ7).r rBval = σ2.r rBval :=
    (den_r O ω (by decide) σ7).trans h7bval
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h8u, sgStep_u]
  · rw [h8v, sgStep_v]
  · rw [vecOf_congr h8bu, h2bu, sgStep_bu]
  · rw [vecOf_congr h8bv, h2bv, sgStep_bv]
  · rw [h8bval, h2bval, sgStep_bval]
  · have := clk_sg Q d C1 C3 k1 k3 ((den O ω sgS8 σ7).clock - σ.clock) hdQ (by omega)
    omega

end NSI
end

section
open NondualStable.Optimization

namespace NSI.PRSOLVE

open NSI

variable {d : ℕ} (O : Oracle d) (ω : Tape)

def slv1 : Cmd :=
  .loop kV2 nd (seqs [
    .setR rUk (.ite (rv pThr) (absE (av aY nZ kV2)) (av aY nZ kV2) (.const 0)),
    .setA aU0 nZ kV2 (.mul (.sub (.const 1) (.div (rv rGam) (.const 64))) (rv rUk)),
    .setA aV0 nZ kV2 (.mul (.sub (.const 1) (.div (rv rGam) (.const 64)))
      (.sub (av aY nZ kV2) (rv rUk)))])

def slvHead : Cmd :=
  seqs [slv1, copyC aU0 aU kV2, copyC aV0 aV kV2, copyC aU0 aBu kV2, copyC aV0 aBv kV2]

def slvTh : Cmd := .setR rTh (.div (rv rVi) (.add (rv rVi) (rv pSig)))

def slvOut : Cmd :=
  .loop kV2 nd (.setA aOut nZ kV2
    (.add (.add (.mul (.sub (.const 1) (rv rTh)) (av aBu nZ kV2)) (.mul (rv rTh) (av aU0 nZ kV2)))
          (.add (.mul (.sub (.const 1) (rv rTh)) (av aBv nZ kV2)) (.mul (rv rTh) (av aV0 nZ kV2)))))

def slvTail : Cmd := seqs [copyC aBu aU kV2, copyC aBv aV kV2, violC, slvTh, slvOut]

theorem solveC_den (σ : HState d) :
    den O ω solveC σ = den O ω slvTail (den O ω (.loop nSG nK2 sgStepC)
      (den O ω (.setR rBval (rv rPhi)) (den O ω PhiC (den O ω slvHead σ)))) := by
  simp only [solveC, slvHead, slvTail, slv1, slvTh, slvOut, den_seqs_cons, den_seqs_nil]

theorem solveSample_eq (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) :
    solveSample P n C h Γ y g =
      ((1 - viol P n C h ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bu
          ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bv /
        (viol P n C h ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bu
          ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bv + P.sig)) •
        ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bu +
        (viol P n C h ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bu
          ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bv /
        (viol P n C h ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bu
          ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bv + P.sig)) •
          (slaterLift P Γ y).1) +
      ((1 - viol P n C h ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bu
          ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bv /
        (viol P n C h ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bu
          ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bv + P.sig)) •
        ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bv +
        (viol P n C h ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bu
          ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bv /
        (viol P n C h ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bu
          ((sgStep P n C h g)^[P.K] ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2,
          (slaterLift P Γ y).1, (slaterLift P Γ y).2,
          Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩).bv + P.sig)) •
          (slaterLift P Γ y).2) := rfl

theorem slv1_spec (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) (P : SP)
    (hthr : σ.r pThr = P.thr) :
    vecOf (den O ω slv1 σ) aU0 0 = (slaterLift P (σ.r rGam) (vecOf σ aY 0)).1 ∧
    vecOf (den O ω slv1 σ) aV0 0 = (slaterLift P (σ.r rGam) (vecOf σ aY 0)).2 ∧
    (den O ω slv1 σ).clock ≤ σ.clock + 200 * (d + 1) := by
  obtain ⟨h1, h2, h3⟩ := loop_RA2 O ω kV2 nd nZ rUk aU0 aV0
    (.ite (rv pThr) (absE (av aY nZ kV2)) (av aY nZ kV2) (.const 0))
    (.mul (.sub (.const 1) (.div (rv rGam) (.const 64))) (rv rUk))
    (.mul (.sub (.const 1) (.div (rv rGam) (.const 64))) (.sub (av aY nZ kV2) (rv rUk))) σ
    (fun j => if σ.r pThr < |σ.arr aY j| then σ.arr aY j else 0)
    (fun j => (1 - σ.r rGam / 64) * (if σ.r pThr < |σ.arr aY j| then σ.arr aY j else 0))
    (fun j => (1 - σ.r rGam / 64) *
      (σ.arr aY j - (if σ.r pThr < |σ.arr aY j| then σ.arr aY j else 0)))
    (by decide) (by decide)
    (by
      intro j _ τ hi hA _ _
      have hzz : τ.n nZ = σ.n nZ := hA.n nZ (by decide)
      have hst : τ.r pThr = σ.r pThr := hA.r pThr (by decide)
      have hy : τ.arr aY = σ.arr aY := hA.arr aY (by decide)
      rw [eval_ite, eval_absE]
      simp only [RE.eval, eval_av, eval_rv, hzz, hz, hi, hst, hy, zero_add])
    (by
      intro j _ τ hi hA hx _ _
      have hg : τ.r rGam = σ.r rGam := hA.r rGam (by decide)
      simp only [RE.eval, eval_rv, hg, hx])
    (by
      intro j _ τ hi hA hx _ _
      have hzz : τ.n nZ = σ.n nZ := hA.n nZ (by decide)
      have hg : τ.r rGam = σ.r rGam := hA.r rGam (by decide)
      have hy : τ.arr aY = σ.arr aY := hA.arr aY (by decide)
      simp only [RE.eval, eval_rv, eval_av, hg, hx, hzz, hz, hi, hy, zero_add])
  rw [hz, hd] at h1 h2
  rw [hd] at h3
  refine ⟨?_, ?_, ?_⟩
  · rw [slv1, vecOf_of_fill (f := fun j => (1 - σ.r rGam / 64) *
      (if σ.r pThr < |σ.arr aY j| then σ.arr aY j else 0)) h1]
    funext k; simp [slaterLift, hthr]
  · rw [slv1, vecOf_of_fill (f := fun j => (1 - σ.r rGam / 64) *
      (σ.arr aY j - (if σ.r pThr < |σ.arr aY j| then σ.arr aY j else 0))) h2]
    funext k; simp [slaterLift, hthr]
  · rw [slv1, h3]; simp only [RE.len, av, rv, absE]; omega

theorem slvHead_spec (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) (P : SP)
    (hthr : σ.r pThr = P.thr) :
    vecOf (den O ω slvHead σ) aU 0 = (slaterLift P (σ.r rGam) (vecOf σ aY 0)).1 ∧
    vecOf (den O ω slvHead σ) aV 0 = (slaterLift P (σ.r rGam) (vecOf σ aY 0)).2 ∧
    vecOf (den O ω slvHead σ) aBu 0 = (slaterLift P (σ.r rGam) (vecOf σ aY 0)).1 ∧
    vecOf (den O ω slvHead σ) aBv 0 = (slaterLift P (σ.r rGam) (vecOf σ aY 0)).2 ∧
    vecOf (den O ω slvHead σ) aU0 0 = (slaterLift P (σ.r rGam) (vecOf σ aY 0)).1 ∧
    vecOf (den O ω slvHead σ) aV0 0 = (slaterLift P (σ.r rGam) (vecOf σ aY 0)).2 ∧
    (den O ω slvHead σ).clock ≤ σ.clock + 300 * (d + 1) := by
  obtain ⟨e1, e2, c1⟩ := slv1_spec O ω σ hd hz P hthr
  rw [slvHead]
  simp only [den_seqs_cons, den_seqs_nil]
  set σ1 := den O ω slv1 σ with hσ1
  have d1 : σ1.n nd = d := (den_n O ω (by decide) σ).trans hd
  have z1 : σ1.n nZ = 0 := (den_n O ω (by decide) σ).trans hz
  obtain ⟨a2, c2⟩ := copyC_spec O ω aU0 aU kV2 σ1 d1 z1 (by decide) (by decide)
  set σ2 := den O ω (copyC aU0 aU kV2) σ1 with hσ2
  have d2 : σ2.n nd = d := (den_n O ω (by decide) σ1).trans d1
  have z2 : σ2.n nZ = 0 := (den_n O ω (by decide) σ1).trans z1
  obtain ⟨a3, c3⟩ := copyC_spec O ω aV0 aV kV2 σ2 d2 z2 (by decide) (by decide)
  set σ3 := den O ω (copyC aV0 aV kV2) σ2 with hσ3
  have d3 : σ3.n nd = d := (den_n O ω (by decide) σ2).trans d2
  have z3 : σ3.n nZ = 0 := (den_n O ω (by decide) σ2).trans z2
  obtain ⟨a4, c4⟩ := copyC_spec O ω aU0 aBu kV2 σ3 d3 z3 (by decide) (by decide)
  set σ4 := den O ω (copyC aU0 aBu kV2) σ3 with hσ4
  have d4 : σ4.n nd = d := (den_n O ω (by decide) σ3).trans d3
  have z4 : σ4.n nZ = 0 := (den_n O ω (by decide) σ3).trans z3
  obtain ⟨a5, c5⟩ := copyC_spec O ω aV0 aBv kV2 σ4 d4 z4 (by decide) (by decide)
  set σ5 := den O ω (copyC aV0 aBv kV2) σ4 with hσ5
  have u02 : vecOf σ2 aU0 0 = vecOf σ1 aU0 0 := vecOf_congr (den_arr O ω (by decide) σ1)
  have u03 : vecOf σ3 aU0 0 = vecOf σ2 aU0 0 := vecOf_congr (den_arr O ω (by decide) σ2)
  have u04 : vecOf σ4 aU0 0 = vecOf σ3 aU0 0 := vecOf_congr (den_arr O ω (by decide) σ3)
  have u05 : vecOf σ5 aU0 0 = vecOf σ4 aU0 0 := vecOf_congr (den_arr O ω (by decide) σ4)
  have v02 : vecOf σ2 aV0 0 = vecOf σ1 aV0 0 := vecOf_congr (den_arr O ω (by decide) σ1)
  have v03 : vecOf σ3 aV0 0 = vecOf σ2 aV0 0 := vecOf_congr (den_arr O ω (by decide) σ2)
  have v04 : vecOf σ4 aV0 0 = vecOf σ3 aV0 0 := vecOf_congr (den_arr O ω (by decide) σ3)
  have v05 : vecOf σ5 aV0 0 = vecOf σ4 aV0 0 := vecOf_congr (den_arr O ω (by decide) σ4)
  have u3 : vecOf σ3 aU 0 = vecOf σ2 aU 0 := vecOf_congr (den_arr O ω (by decide) σ2)
  have u4 : vecOf σ4 aU 0 = vecOf σ3 aU 0 := vecOf_congr (den_arr O ω (by decide) σ3)
  have u5 : vecOf σ5 aU 0 = vecOf σ4 aU 0 := vecOf_congr (den_arr O ω (by decide) σ4)
  have v4 : vecOf σ4 aV 0 = vecOf σ3 aV 0 := vecOf_congr (den_arr O ω (by decide) σ3)
  have v5 : vecOf σ5 aV 0 = vecOf σ4 aV 0 := vecOf_congr (den_arr O ω (by decide) σ4)
  have bu5 : vecOf σ5 aBu 0 = vecOf σ4 aBu 0 := vecOf_congr (den_arr O ω (by decide) σ4)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u5, u4, u3, a2, e1]
  · rw [v5, v4, a3, v02, e2]
  · rw [bu5, a4, u03, u02, e1]
  · rw [a5, v04, v03, v02, e2]
  · rw [u05, u04, u03, u02, e1]
  · rw [v05, v04, v03, v02, e2]
  · omega

theorem slvTail_spec (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) (sig V : ℝ) (X : ℕ)
    (hsig : σ.r pSig = sig)
    (hV : (den O ω violC (den O ω (copyC aBv aV kV2) (den O ω (copyC aBu aU kV2) σ))).r rVi = V)
    (hX : (den O ω violC (den O ω (copyC aBv aV kV2) (den O ω (copyC aBu aU kV2) σ))).clock ≤
      (den O ω (copyC aBv aV kV2) (den O ω (copyC aBu aU kV2) σ)).clock + X) :
    vecOf (den O ω slvTail σ) aOut 0 =
      ((1 - V / (V + sig)) • vecOf σ aBu 0 + (V / (V + sig)) • vecOf σ aU0 0) +
        ((1 - V / (V + sig)) • vecOf σ aBv 0 + (V / (V + sig)) • vecOf σ aV0 0) ∧
    (den O ω slvTail σ).clock ≤ σ.clock + X + 300 * (d + 1) := by
  rw [slvTail]
  simp only [den_seqs_cons, den_seqs_nil]
  obtain ⟨-, c9⟩ := copyC_spec O ω aBu aU kV2 σ hd hz (by decide) (by decide)
  set σ9 := den O ω (copyC aBu aU kV2) σ with hσ9
  have d9 : σ9.n nd = d := (den_n O ω (by decide) σ).trans hd
  have z9 : σ9.n nZ = 0 := (den_n O ω (by decide) σ).trans hz
  obtain ⟨-, c10⟩ := copyC_spec O ω aBv aV kV2 σ9 d9 z9 (by decide) (by decide)
  set σ10 := den O ω (copyC aBv aV kV2) σ9 with hσ10
  set σ11 := den O ω violC σ10 with hσ11
  set σ12 := den O ω slvTh σ11 with hσ12
  have hA : ∀ A : Fin NA, Cmd.wA A slvTh = false → Cmd.wA A violC = false →
      Cmd.wA A (copyC aBv aV kV2) = false → Cmd.wA A (copyC aBu aU kV2) = false →
      σ12.arr A = σ.arr A := fun A a b c e =>
    (den_arr O ω a σ11).trans ((den_arr O ω b σ10).trans
      ((den_arr O ω c σ9).trans (den_arr O ω e σ)))
  have hbu := hA aBu (by decide) (by decide) (by decide) (by decide)
  have hbv := hA aBv (by decide) (by decide) (by decide) (by decide)
  have hu0 := hA aU0 (by decide) (by decide) (by decide) (by decide)
  have hv0 := hA aV0 (by decide) (by decide) (by decide) (by decide)
  have n12 : σ12.n nd = d ∧ σ12.n nZ = 0 := by
    have hN : ∀ i : Fin NN, Cmd.wN i slvTh = false → Cmd.wN i violC = false →
        Cmd.wN i (copyC aBv aV kV2) = false → Cmd.wN i (copyC aBu aU kV2) = false →
        σ12.n i = σ.n i := fun i a b c e =>
      (den_n O ω a σ11).trans ((den_n O ω b σ10).trans
        ((den_n O ω c σ9).trans (den_n O ω e σ)))
    exact ⟨(hN nd (by decide) (by decide) (by decide) (by decide)).trans hd,
      (hN nZ (by decide) (by decide) (by decide) (by decide)).trans hz⟩
  have s11 : σ11.r pSig = sig :=
    ((den_r O ω (by decide) σ10).trans ((den_r O ω (by decide) σ9).trans
      (den_r O ω (by decide) σ))).trans hsig
  have hth : σ12.r rTh = V / (V + sig) := by
    rw [hσ12, slvTh, den_setR_r, Function.update_self]
    simp only [RE.eval, eval_rv]
    rw [hV, s11]
  have c12 : σ12.clock = σ11.clock + 15 := by
    rw [hσ12, slvTh, den_setR_clock]; simp only [RE.len, rv]
  obtain ⟨h1, h2⟩ := loop_setA O ω kV2 nd nZ aOut
    (.add (.add (.mul (.sub (.const 1) (rv rTh)) (av aBu nZ kV2)) (.mul (rv rTh) (av aU0 nZ kV2)))
          (.add (.mul (.sub (.const 1) (rv rTh)) (av aBv nZ kV2)) (.mul (rv rTh) (av aV0 nZ kV2))))
    σ12
    (fun j => ((1 - V / (V + sig)) * σ.arr aBu j + V / (V + sig) * σ.arr aU0 j) +
      ((1 - V / (V + sig)) * σ.arr aBv j + V / (V + sig) * σ.arr aV0 j)) (by decide) (by
      intro j _ τ hi hA' _
      have hzz : τ.n nZ = σ12.n nZ := hA'.n nZ (by decide)
      have ht : τ.r rTh = σ12.r rTh := hA'.r rTh (by decide)
      have a1 : τ.arr aBu = σ12.arr aBu := hA'.arr aBu (by decide)
      have a2 : τ.arr aBv = σ12.arr aBv := hA'.arr aBv (by decide)
      have a3 : τ.arr aU0 = σ12.arr aU0 := hA'.arr aU0 (by decide)
      have a4 : τ.arr aV0 = σ12.arr aV0 := hA'.arr aV0 (by decide)
      simp only [RE.eval, eval_rv, eval_av, hzz, n12.2, hi, ht, hth, a1, a2, a3, a4, hbu, hbv,
        hu0, hv0, zero_add])
  rw [n12.2, n12.1] at h1
  rw [n12.1] at h2
  refine ⟨?_, ?_⟩
  · show vecOf (den O ω slvOut σ12) aOut 0 = _
    rw [slvOut, vecOf_of_fill (f := fun j => ((1 - V / (V + sig)) * σ.arr aBu j +
      V / (V + sig) * σ.arr aU0 j) + ((1 - V / (V + sig)) * σ.arr aBv j +
      V / (V + sig) * σ.arr aV0 j)) h1]
    funext k; simp
  · show (den O ω slvOut σ12).clock ≤ _
    rw [slvOut, h2]
    simp only [RE.len, rv, av]
    omega

theorem loopInit_arr (i : Fin NN) (σ : HState d) : (loopInit i σ).arr = σ.arr := rfl
theorem loopInit_r (i : Fin NN) (σ : HState d) : (loopInit i σ).r = σ.r := rfl
theorem loopInit_clock (i : Fin NN) (σ : HState d) : (loopInit i σ).clock = σ.clock + 1 := rfl
theorem loopStep_arr (i : Fin NN) (body : Cmd) (τ : HState d) :
    (loopStep O ω i body τ).arr = (den O ω body {τ with clock := τ.clock + 1}).arr := rfl
theorem loopStep_r (i : Fin NN) (body : Cmd) (τ : HState d) :
    (loopStep O ω i body τ).r = (den O ω body {τ with clock := τ.clock + 1}).r := rfl
theorem loopStep_clock' (i : Fin NN) (body : Cmd) (τ : HState d) :
    (loopStep O ω i body τ).clock = (den O ω body {τ with clock := τ.clock + 1}).clock + 2 := rfl

structure StEnc (τ : HState d) (s : SGState d) : Prop where
  u : vecOf τ aU 0 = s.u
  v : vecOf τ aV 0 = s.v
  bu : vecOf τ aBu 0 = s.bu
  bv : vecOf τ aBv 0 = s.bv
  bval : τ.r rBval = s.bval

theorem clk_slv (Q d K C1 Cv Cs k1 kv ks a : ℕ) (hd : d ≤ Q) (hK : K ≤ Q)
    (ha : a ≤ C1 * (Q + 1) ^ k1 + Cv * (Q + 1) ^ kv + K * (Cs * (Q + 1) ^ ks + 3) +
      700 * (d + 1)) :
    a ≤ (C1 + Cv + Cs + 1000) * (Q + 1) ^ (k1 + kv + ks + 1) := by
  have hX : 1 ≤ (Q + 1) ^ ks := Nat.one_le_pow _ _ (by omega)
  have p1 : (Q + 1) ^ k1 ≤ (Q + 1) ^ (k1 + kv + ks + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have pv : (Q + 1) ^ kv ≤ (Q + 1) ^ (k1 + kv + ks + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have ps : (Q + 1) ^ (ks + 1) ≤ (Q + 1) ^ (k1 + kv + ks + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have p0 : d + 1 ≤ (Q + 1) ^ (k1 + kv + ks + 1) := by
    have := Nat.pow_le_pow_right (n := Q + 1) (by omega) (show 1 ≤ k1 + kv + ks + 1 by omega)
    rw [pow_one] at this; omega
  have hKX : K * (Cs * (Q + 1) ^ ks + 3) ≤ (Cs + 3) * (Q + 1) ^ (ks + 1) := by
    calc K * (Cs * (Q + 1) ^ ks + 3) ≤ (Q + 1) * ((Cs + 3) * (Q + 1) ^ ks) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (Cs + 3) * (Q + 1) ^ (ks + 1) := by ring
  have q1 := Nat.mul_le_mul_left C1 p1
  have qv := Nat.mul_le_mul_left Cv pv
  have qs := Nat.mul_le_mul_left (Cs + 3) ps
  have q0 := Nat.mul_le_mul_left 700 p0
  nlinarith

end NSI.PRSOLVE

namespace NSI

open NSI.PRSOLVE

theorem solveC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : SP)
    (n : ℕ) (Cs : ℕ → Vec d × ℝ) (Q : ℕ), Base σ → SPok σ P → d ≤ Q → n ≤ Q → P.K ≤ Q →
    σ.n sN = n → CutsOK σ n Cs →
    vecOf (den O ω solveC σ) aOut 0 =
      solveSample P n Cs (σ.r rH) (σ.r rGam) (vecOf σ aY 0) (vecOf σ aGB (σ.n nJB)) ∧
    (den O ω solveC σ).clock ≤ σ.clock + C * (Q + 1) ^ k := by
  obtain ⟨C1, k1, hPhi⟩ := PhiC_spec_pf
  obtain ⟨Cv, kv, hVi⟩ := violC_spec_pf
  obtain ⟨Cs', ks, hSt⟩ := sgStepC_spec_pf
  refine ⟨C1 + Cv + Cs' + 1000, k1 + kv + ks + 1, ?_⟩
  intro d O ω σ P n Cs Q hB hP hdQ hnQ hKQ hsN hC
  have c0 : Ctx σ P n Cs (σ.r rH) (vecOf σ aGB (σ.n nJB)) := ⟨hB, hP, hsN, hC, rfl, rfl⟩
  generalize σ.r rH = h at c0 ⊢
  generalize vecOf σ aGB (σ.n nJB) = g at c0 ⊢
  obtain ⟨e1, e2, e3, e4, e5, e6, hc5⟩ := slvHead_spec O ω σ c0.base.d c0.base.z P c0.sp.thr
  rw [solveSample_eq]
  generalize slaterLift P (σ.r rGam) (vecOf σ aY 0) = w0 at e1 e2 e3 e4 e5 e6 ⊢
  rw [solveC_den]
  set σ5 := den O ω slvHead σ with hσ5
  have c5 : Ctx σ5 P n Cs h g := c0.fr (frame_den O ω slvHead (by decide) σ)

  obtain ⟨hφ, hc6⟩ := hPhi O ω σ5 P n Cs Q c5.base c5.sp hdQ hnQ c5.hsN c5.cuts
  rw [c5.h, c5.g, e1, e2] at hφ
  set σ6 := den O ω PhiC σ5 with hσ6
  have c6 : Ctx σ6 P n Cs h g := c5.fr (frame_den O ω PhiC (by decide) σ5)
  set σ7 := den O ω (.setR rBval (rv rPhi)) σ6 with hσ7
  have c7 : Ctx σ7 P n Cs h g := c6.fr (frame_den O ω _ (by decide) σ6)
  have hc7 : σ7.clock = σ6.clock + 4 := rfl
  set s0 : SGState d := ⟨w0.1, w0.2, w0.1, w0.2, Phi P n Cs h g w0.1 w0.2⟩ with hs0
  have h76 : σ7.arr = σ6.arr := den_setR_arr O ω σ6 rBval (rv rPhi)
  have h75 : ∀ A : Fin NA, Cmd.wA A PhiC = false → σ7.arr A = σ5.arr A := fun A hA =>
    (congrFun h76 A).trans (den_arr O ω hA σ5)
  have E7 : StEnc σ7 s0 :=
    ⟨(vecOf_congr (h75 aU (by decide))).trans e1,
     (vecOf_congr (h75 aV (by decide))).trans e2,
     (vecOf_congr (h75 aBu (by decide))).trans e3,
     (vecOf_congr (h75 aBv (by decide))).trans e4,
     by rw [hσ7, den_setR_r, Function.update_self, eval_rv]; exact hφ⟩
  have u07 : vecOf σ7 aU0 0 = w0.1 := (vecOf_congr (h75 aU0 (by decide))).trans e5
  have v07 : vecOf σ7 aV0 0 = w0.2 := (vecOf_congr (h75 aV0 (by decide))).trans e6

  have hi0 : (loopInit nSG σ7).arr = σ7.arr := loopInit_arr nSG σ7
  have hi0r : (loopInit nSG σ7).r = σ7.r := loopInit_r nSG σ7
  have hi0c : (loopInit nSG σ7).clock = σ7.clock + 1 := loopInit_clock nSG σ7
  have E0 : StEnc (loopInit nSG σ7) ((sgStep P n Cs h g)^[0] s0) :=
    ⟨(vecOf_congr (congrFun hi0 aU)).trans E7.u, (vecOf_congr (congrFun hi0 aV)).trans E7.v,
     (vecOf_congr (congrFun hi0 aBu)).trans E7.bu, (vecOf_congr (congrFun hi0 aBv)).trans E7.bv,
     (congrFun hi0r rBval).trans E7.bval⟩
  obtain ⟨τ, ⟨hE, hcl⟩, -, hAg, hden⟩ := loop_rule O ω nSG nK2 sgStepC σ7
    (fun j τ => StEnc τ ((sgStep P n Cs h g)^[j] s0) ∧
      τ.clock ≤ σ7.clock + 1 + j * (Cs' * (Q + 1) ^ ks + 3))
    (by decide) ⟨E0, by rw [hi0c]; omega⟩ (by
      intro j _ τ ⟨hE, hcl⟩ _ hA
      have F : Frame σ7 τ := frame_of_agree hA (by decide)
      have cτ : Ctx {τ with clock := τ.clock + 1} P n Cs h g :=
        (c7.fr F).fr (frame_clock τ _)
      have hτa : ({τ with clock := τ.clock + 1} : HState d).arr = τ.arr := rfl
      have hτr : ({τ with clock := τ.clock + 1} : HState d).r = τ.r := rfl
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hSt O ω {τ with clock := τ.clock + 1} P n Cs Q
        ((sgStep P n Cs h g)^[j] s0) cτ.base cτ.sp hdQ hnQ cτ.hsN cτ.cuts
        ((vecOf_congr (congrFun hτa aU)).trans hE.u) ((vecOf_congr (congrFun hτa aV)).trans hE.v)
        ((vecOf_congr (congrFun hτa aBu)).trans hE.bu)
        ((vecOf_congr (congrFun hτa aBv)).trans hE.bv) ((congrFun hτr rBval).trans hE.bval)
      rw [cτ.h, cτ.g, ← Function.iterate_succ_apply' (sgStep P n Cs h g)] at a1 a2 a3 a4 a5
      have har := loopStep_arr O ω nSG sgStepC τ
      have hrr := loopStep_r O ω nSG sgStepC τ
      have hcc := loopStep_clock' O ω nSG sgStepC τ
      refine ⟨⟨(vecOf_congr (congrFun har aU)).trans a1, (vecOf_congr (congrFun har aV)).trans a2,
        (vecOf_congr (congrFun har aBu)).trans a3, (vecOf_congr (congrFun har aBv)).trans a4,
        (congrFun hrr rBval).trans a5⟩, ?_⟩
      rw [hcc]
      have hr1 : ({τ with clock := τ.clock + 1} : HState d).clock = τ.clock + 1 := rfl
      rw [hr1] at a6
      revert a6 hcl
      generalize (den O ω sgStepC {τ with clock := τ.clock + 1}).clock = c
      generalize Cs' * (Q + 1) ^ ks = X
      intro hcl a6
      rw [add_mul, one_mul]
      generalize j * (X + 3) = Y at hcl ⊢
      omega)
  rw [hden]
  rw [c7.sp.K] at hE hcl
  set σ8 : HState d := {τ with clock := τ.clock + 1} with hσ8
  have F8 : Frame σ7 σ8 := (frame_of_agree hAg (by decide)).trans (frame_clock τ _)
  have c8 : Ctx σ8 P n Cs h g := c7.fr F8
  have h8a : σ8.arr = τ.arr := rfl
  have u08 : vecOf σ8 aU0 0 = w0.1 :=
    (vecOf_congr ((congrFun h8a aU0).trans (hAg.arr aU0 (by decide)))).trans u07
  have v08 : vecOf σ8 aV0 0 = w0.2 :=
    (vecOf_congr ((congrFun h8a aV0).trans (hAg.arr aV0 (by decide)))).trans v07
  have E8 : StEnc σ8 ((sgStep P n Cs h g)^[P.K] s0) :=
    ⟨(vecOf_congr (congrFun h8a aU)).trans hE.u, (vecOf_congr (congrFun h8a aV)).trans hE.v,
     (vecOf_congr (congrFun h8a aBu)).trans hE.bu, (vecOf_congr (congrFun h8a aBv)).trans hE.bv,
     hE.bval⟩
  set sK := (sgStep P n Cs h g)^[P.K] s0 with hsK

  obtain ⟨b9, -⟩ := copyC_spec O ω aBu aU kV2 σ8 c8.base.d c8.base.z (by decide) (by decide)
  set σ9 := den O ω (copyC aBu aU kV2) σ8 with hσ9
  have c9 : Ctx σ9 P n Cs h g := c8.fr (frame_den O ω _ (by decide) σ8)
  obtain ⟨b10, -⟩ := copyC_spec O ω aBv aV kV2 σ9 c9.base.d c9.base.z (by decide) (by decide)
  set σ10 := den O ω (copyC aBv aV kV2) σ9 with hσ10
  have c10 : Ctx σ10 P n Cs h g := c9.fr (frame_den O ω _ (by decide) σ9)
  have u10 : vecOf σ10 aU 0 = sK.bu := by
    have : σ10.arr aU = σ9.arr aU := den_arr O ω (c := copyC aBv aV kV2) (by decide) σ9
    rw [vecOf_congr this, b9]; exact E8.bu
  have v10 : vecOf σ10 aV 0 = sK.bv := by
    have : σ9.arr aBv = σ8.arr aBv := den_arr O ω (c := copyC aBu aU kV2) (by decide) σ8
    rw [b10, vecOf_congr this]; exact E8.bv
  obtain ⟨hV, hcV⟩ := hVi O ω σ10 P n Cs Q c10.base c10.sp hdQ hnQ c10.hsN c10.cuts
  rw [c10.h, u10, v10] at hV
  obtain ⟨t1, t2⟩ := slvTail_spec O ω σ8 c8.base.d c8.base.z P.sig _ _ c8.sp.sig hV hcV
  refine ⟨?_, ?_⟩
  · rw [t1, E8.bu, E8.bv, u08, v08]
  · have := clk_slv Q d P.K C1 Cv Cs' k1 kv ks ((den O ω slvTail σ8).clock - σ.clock) hdQ hKQ
      (by
        have : σ8.clock = τ.clock + 1 := rfl
        omega)
    omega

end NSI
end


