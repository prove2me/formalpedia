-- Prove2me | Definitions.hex_5a.hex_ba.Def_NSP_P6
-- name    : NSP_P6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:36:14.26591+00:00
-- url     : https://prove2.me/theorems/5abab120-ae06-5b70-882c-ce7f1e78986c
-- title:
--   NSP program unit 6: bundle step routine
-- statement:
--   Support library for the Nondual Stable Movement mission (program side, unit 6). It verifies the routines performing the initialization and one step of the phased level bundle method (query of the oracle at the approximate center, cut update, phase bookkeeping, best-point tracking), showing that the register state continues to encode the abstract algorithm state and that the oracle history agrees exactly.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_5a.hex_4c.Def_NSP_P4

section
open NondualStable.Optimization

namespace NSI.STEP
open NSI

variable {d : ℕ}

def parN : List (Fin NN) := [nd, nZ, nNa, nD, nNaMD, nNb, nNbMD, nTDMnb, nLp1, nL, nOne, nLm1, nTwo,
  nK2, nA1, nT, nK1, nNs, nNsD, nMaxit]
def parR : List (Fin NR) :=
  [pR1, pRb, pMu, pEta, pRho, pM, pStep, pSig, pThr, pEps, pEtaMW, pTheta, rG, rR]

def frzP (c : Cmd) : Bool := parN.all (fun i => !c.wN i) && parR.all (fun x => !c.wR x)

structure SamePar (σ τ : HState d) : Prop where
  n : ∀ i ∈ parN, τ.n i = σ.n i
  r : ∀ x ∈ parR, τ.r x = σ.r x

theorem SamePar.trans {σ τ υ : HState d} (h₁ : SamePar σ τ) (h₂ : SamePar τ υ) : SamePar σ υ :=
  ⟨fun i hi => (h₂.n i hi).trans (h₁.n i hi), fun x hx => (h₂.r x hx).trans (h₁.r x hx)⟩

theorem SamePar.of_agree {c : Cmd} {σ τ : HState d} (hA : Agree c σ τ) (hc : frzP c = true) :
    SamePar σ τ := by
  simp only [frzP, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact ⟨fun i hi => hA.n i (hc.1 i hi), fun x hx => hA.r x (hc.2 x hx)⟩

theorem SamePar.clk (σ : HState d) (k : ℕ) : SamePar σ {σ with clock := k} :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem etr {σ τ : HState d} {p q : Fin NN} {e : ℝ} (h : ExpR σ p q e)
    (hp : τ.n p = σ.n p) (hq : τ.n q = σ.n q) : ExpR τ p q e :=
  ⟨by rw [hq]; exact h.pos, by rw [hp, hq]; exact h.eq⟩

theorem baseTr {σ τ : HState d} (h : Base σ) (hS : SamePar σ τ) : Base τ :=
  ⟨(hS.n nd (by decide)).trans h.d, (hS.n nZ (by decide)).trans h.z⟩

theorem spTr {σ τ : HState d} {P : SP} (h : SPok σ P) (hS : SamePar σ τ) : SPok τ P where
  a := etr h.a (hS.n _ (by decide)) (hS.n _ (by decide))
  ai := etr h.ai (hS.n _ (by decide)) (hS.n _ (by decide))
  am1 := etr h.am1 (hS.n _ (by decide)) (hS.n _ (by decide))
  b := etr h.b (hS.n _ (by decide)) (hS.n _ (by decide))
  bi := etr h.bi (hS.n _ (by decide)) (hS.n _ (by decide))
  bm1 := etr h.bm1 (hS.n _ (by decide)) (hS.n _ (by decide))
  b2m := etr h.b2m (hS.n _ (by decide)) (hS.n _ (by decide))
  s := etr h.s (hS.n _ (by decide)) (hS.n _ (by decide))
  si := etr h.si (hS.n _ (by decide)) (hS.n _ (by decide))
  sm1 := etr h.sm1 (hS.n _ (by decide)) (hS.n _ (by decide))
  s2m := etr h.s2m (hS.n _ (by decide)) (hS.n _ (by decide))
  one := etr h.one (hS.n _ (by decide)) (hS.n _ (by decide))
  half := etr h.half (hS.n _ (by decide)) (hS.n _ (by decide))
  R1 := (hS.r _ (by decide)).trans h.R1
  Rb := (hS.r _ (by decide)).trans h.Rb
  mu := (hS.r _ (by decide)).trans h.mu
  eta := (hS.r _ (by decide)).trans h.eta
  rho := (hS.r _ (by decide)).trans h.rho
  M := (hS.r _ (by decide)).trans h.M
  step := (hS.r _ (by decide)).trans h.step
  sig := (hS.r _ (by decide)).trans h.sig
  thr := (hS.r _ (by decide)).trans h.thr
  K := (hS.n _ (by decide)).trans h.K

theorem lmoTr {σ τ : HState d} {a1 : Bool} {ex : ℝ} (h : LMOok σ a1 ex) (hS : SamePar σ τ) :
    LMOok τ a1 ex where
  flag := (hS.n _ (by decide)).trans h.flag
  e1 := fun ha => etr (h.e1 ha) (hS.n _ (by decide)) (hS.n _ (by decide))
  e2 := fun ha => etr (h.e2 ha) (hS.n _ (by decide)) (hS.n _ (by decide))
  e3 := fun ha => etr (h.e3 ha) (hS.n _ (by decide)) (hS.n _ (by decide))

theorem apTr {σ τ : HState d} {P : AP} (h : APok σ P) (hS : SamePar σ τ) : APok τ P where
  sp := spTr h.sp hS
  lmo := lmoTr h.lmo hS
  eps := (hS.r _ (by decide)).trans h.eps
  etaMW := (hS.r _ (by decide)).trans h.etaMW
  theta := (hS.r _ (by decide)).trans h.theta
  G := (hS.r _ (by decide)).trans h.G
  R := (hS.r _ (by decide)).trans h.R
  T := (hS.n _ (by decide)).trans h.T
  K1 := (hS.n _ (by decide)).trans h.K1
  Ns := (hS.n _ (by decide)).trans h.Ns
  NsD := (hS.n _ (by decide)).trans h.NsD
  maxit := (hS.n _ (by decide)).trans h.maxit

theorem qTr {σ τ : HState d} {Q : ℕ} (h : Qok σ Q) (hS : SamePar σ τ) : Qok τ Q where
  d := (hS.n _ (by decide)).trans_le h.d
  T := (hS.n _ (by decide)).trans_le h.T
  Ns := (hS.n _ (by decide)).trans_le h.Ns
  NsD := (hS.n _ (by decide)).trans_le h.NsD
  K1 := (hS.n _ (by decide)).trans_le h.K1
  K2 := (hS.n _ (by decide)).trans_le h.K2
  maxit := (hS.n _ (by decide)).trans_le h.maxit

def frzS (c : Cmd) : Bool :=
  !c.wN sN && !c.wN sND && !c.wA aCg && !c.wA aCc && !c.wR sLower && !c.wR sUpper && !c.wR sL0 &&
    !c.wR sGap && !c.wA aBest && !c.wN sInPh && !c.hasQuery

structure SameSt (σ τ : HState d) : Prop where
  n : τ.n sN = σ.n sN
  nd : τ.n sND = σ.n sND
  cg : τ.arr aCg = σ.arr aCg
  cc : τ.arr aCc = σ.arr aCc
  lower : τ.r sLower = σ.r sLower
  upper : τ.r sUpper = σ.r sUpper
  l0 : τ.r sL0 = σ.r sL0
  gap : τ.r sGap = σ.r sGap
  best : τ.arr aBest = σ.arr aBest
  inPh : τ.n sInPh = σ.n sInPh
  hist : τ.history = σ.history

theorem SameSt.trans {σ τ υ : HState d} (h₁ : SameSt σ τ) (h₂ : SameSt τ υ) : SameSt σ υ :=
  ⟨h₂.n.trans h₁.n, h₂.nd.trans h₁.nd, h₂.cg.trans h₁.cg, h₂.cc.trans h₁.cc,
    h₂.lower.trans h₁.lower, h₂.upper.trans h₁.upper, h₂.l0.trans h₁.l0, h₂.gap.trans h₁.gap,
    h₂.best.trans h₁.best, h₂.inPh.trans h₁.inPh, h₂.hist.trans h₁.hist⟩

theorem SameSt.of_agree {c : Cmd} {σ τ : HState d} (hA : Agree c σ τ) (hc : frzS c = true) :
    SameSt σ τ := by
  simp only [frzS, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hc
  exact ⟨hA.n _ h1, hA.n _ h2, hA.arr _ h3, hA.arr _ h4, hA.r _ h5, hA.r _ h6, hA.r _ h7,
    hA.r _ h8, hA.arr _ h9, hA.n _ h10, hA.hist h11⟩

theorem SameSt.clk (σ : HState d) (k : ℕ) : SameSt σ {σ with clock := k} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem vecOf_congr {σ τ : HState d} {A : Fin NA} {o : ℕ} (h : τ.arr A = σ.arr A) :
    vecOf τ A o = vecOf σ A o := by
  unfold vecOf; rw [h]

structure StW (σ : HState d) (P : AP) (s : AState d) : Prop where
  n : σ.n sN = s.n
  nd : σ.n sND = s.n * d
  cuts : CutsOK σ s.n s.C
  lower : σ.r sLower = s.lower
  upper : σ.r sUpper = s.upper
  l0 : σ.r sL0 = s.l0
  gap : σ.r sGap = s.gap
  best : vecOf σ aBest 0 = s.best
  inPh : σ.n sInPh = if s.inPh then 1 else 0
  done : σ.n sDone = if s.done then 1 else 0
  hist : σ.history = s.hist
  npos : 1 ≤ s.n
  nle : s.n ≤ P.T

theorem StOK.w {σ : HState d} {P : AP} {s : AState d} (h : StOK σ P s) : StW σ P s :=
  ⟨h.n, h.nd, h.cuts, h.lower, h.upper, h.l0, h.gap, h.best, h.inPh, h.done, h.hist, h.npos,
    h.nle⟩

theorem StW.ok {σ : HState d} {P : AP} {s : AState d} (h : StW σ P s)
    (hc : s.done = false → σ.cursor = (s.n - 1) * P.Ns * d) : StOK σ P s :=
  ⟨h.n, h.nd, h.cuts, h.lower, h.upper, h.l0, h.gap, h.best, h.inPh, h.done, h.hist, hc, h.npos,
    h.nle⟩

theorem StW.okDone {σ : HState d} {P : AP} {s : AState d} (h : StW σ P s) (hs : s.done = true) :
    StOK σ P s :=
  h.ok (fun h' => by rw [hs] at h'; exact absurd h' (by decide))

theorem StW.same {σ τ : HState d} {P : AP} {s : AState d} (h : StW σ P s) (hS : SameSt σ τ)
    (hd : τ.n sDone = σ.n sDone) : StW τ P s :=
  ⟨hS.n.trans h.n, hS.nd.trans h.nd,
    fun i hi => by rw [vecOf_congr hS.cg, hS.cc]; exact h.cuts i hi,
    hS.lower.trans h.lower, hS.upper.trans h.upper, hS.l0.trans h.l0, hS.gap.trans h.gap,
    by rw [vecOf_congr hS.best]; exact h.best, hS.inPh.trans h.inPh, hd.trans h.done,
    hS.hist.trans h.hist, h.npos, h.nle⟩

theorem StW.setDone {σ τ : HState d} {P : AP} {s : AState d} (h : StW σ P s) (hS : SameSt σ τ)
    (hd : τ.n sDone = 1) : StW τ P {s with done := true} :=
  ⟨hS.n.trans h.n, hS.nd.trans h.nd,
    fun i hi => by rw [vecOf_congr hS.cg, hS.cc]; exact h.cuts i hi,
    hS.lower.trans h.lower, hS.upper.trans h.upper, hS.l0.trans h.l0, hS.gap.trans h.gap,
    by rw [vecOf_congr hS.best]; exact h.best, hS.inPh.trans h.inPh, by simp [hd],
    hS.hist.trans h.hist, h.npos, h.nle⟩

section q
variable (O : Oracle d) (ω : Tape) (σ : HState d) (x : Fin NR)

theorem den_query_r : (den O ω (.query x) σ).r =
    Function.update σ.r x (O σ.history (fun j : Fin d => σ.qp j.val)).val := rfl
theorem den_query_n : (den O ω (.query x) σ).n = σ.n := rfl
theorem den_query_arr : (den O ω (.query x) σ).arr = σ.arr := rfl
theorem den_query_qg : (den O ω (.query x) σ).qg = fun j =>
    if h : j < d then (O σ.history (fun j : Fin d => σ.qp j.val)).grad ⟨j, h⟩ else σ.qg j := rfl
theorem den_query_history : (den O ω (.query x) σ).history =
    σ.history ++ [⟨fun j : Fin d => σ.qp j.val, O σ.history (fun j : Fin d => σ.qp j.val)⟩] := rfl
theorem den_query_cursor : (den O ω (.query x) σ).cursor = σ.cursor := rfl
theorem den_query_clock : (den O ω (.query x) σ).clock = σ.clock + 1 := rfl

theorem den_setQP_of_lt (i : Fin NN) (e : RE) (h : σ.n i < d) :
    den O ω (.setQP i e) σ =
      {σ with qp := Function.update σ.qp (σ.n i) (e.eval σ), clock := σ.clock + e.len + 3} := by
  simp only [den, if_pos h]

end q

theorem loop_setQP (O : Oracle d) (ω : Tape) (σ : HState d) (e : RE) (f : ℕ → ℝ)
    (hd : σ.n nd = d)
    (hf : ∀ j < d, ∀ τ : HState d, τ.n kA = j → Agree (.loop kA nd (.setQP kA e)) σ τ →
      e.eval τ = f j) :
    (∀ j < d, (den O ω (.loop kA nd (.setQP kA e)) σ).qp j = f j) ∧
    (den O ω (.loop kA nd (.setQP kA e)) σ).clock = σ.clock + 2 + d * (e.len + 6) := by
  obtain ⟨τ, ⟨hI, hc⟩, -, -, hden⟩ := loop_rule O ω kA nd (.setQP kA e) σ
    (fun j τ => (∀ j' < j, τ.qp j' = f j') ∧ τ.clock = σ.clock + 1 + j * (e.len + 6))
    rfl (by simp [loopInit]) (by
      intro j hj τ ⟨h1, h2⟩ hi hA
      rw [hd] at hj
      have hfe : e.eval {τ with clock := τ.clock + 1} = f j := hf j hj _ hi
        (hA.trans (Agree.clockUp _ τ 1))
      have hlt : ({τ with clock := τ.clock + 1} : HState d).n kA < d := by
        show τ.n kA < d; rw [hi]; exact hj
      refine ⟨?_, ?_⟩
      · intro j' hj'
        simp only [loopStep]
        rw [den_setQP_of_lt O ω _ kA e hlt]
        show Function.update τ.qp (τ.n kA) (e.eval {τ with clock := τ.clock + 1}) j' = f j'
        rw [hfe, hi]
        by_cases hjj : j' = j
        · subst hjj; simp
        · rw [Function.update_of_ne hjj]; exact h1 j' (by omega)
      · simp only [loopStep]
        rw [den_setQP_of_lt O ω _ kA e hlt]
        show τ.clock + 1 + e.len + 3 + 2 = _
        rw [h2]; ring)
  rw [hden]
  rw [hd] at hI
  exact ⟨hI, by simp only [hc]; rw [hd]; ring⟩

theorem fill (O : Oracle d) (ω : Tape) (i o : Fin NN) (B : Fin NA) (e : RE) (σ : HState d)
    (f : ℕ → ℝ) (hd : σ.n nd = d) (hio : i ≠ o)
    (hf : ∀ j < d, ∀ τ : HState d, τ.n i = j → Agree (.loop i nd (.setA B o i e)) σ τ →
      e.eval τ = f j) :
    (den O ω (.loop i nd (.setA B o i e)) σ).arr B =
        (fun m => if σ.n o ≤ m ∧ m < σ.n o + d then f (m - σ.n o) else σ.arr B m) ∧
    (den O ω (.loop i nd (.setA B o i e)) σ).clock = σ.clock + 2 + d * (e.len + 14) := by
  obtain ⟨h1, h2⟩ := loop_setA O ω i nd o B e σ f hio
    (fun j hj τ hi hA _ => hf j (hd ▸ hj) τ hi hA)
  rw [hd] at h1 h2
  exact ⟨h1, h2⟩

noncomputable def qZ (P : AP) (z0 : Vec d) : Vec d := clampA P.sp.a z0
noncomputable def qAns (P : AP) (O : Oracle d) (s1 : AState d) (z0 : Vec d) : Answer d :=
  O s1.hist (P.R • qZ P z0)
noncomputable def qF (P : AP) (O : Oracle d) (s1 : AState d) (z0 : Vec d) : ℝ :=
  (qAns P O s1 z0).val / (P.G * P.R)
noncomputable def qG (P : AP) (O : Oracle d) (s1 : AState d) (z0 : Vec d) : Vec d :=
  (1 / P.G) • (qAns P O s1 z0).grad

noncomputable def qRes (P : AP) (O : Oracle d) (s1 : AState d) (z0 : Vec d) : AState d :=
  {s1 with n := s1.n + 1,
           C := Function.update s1.C s1.n
             (qG P O s1 z0, qF P O s1 z0 - dotV (qG P O s1 z0) (qZ P z0)),
           hist := s1.hist ++ [⟨P.R • qZ P z0, qAns P O s1 z0⟩],
           upper := if qF P O s1 z0 < s1.upper then qF P O s1 z0 else s1.upper,
           best := if qF P O s1 z0 < s1.upper then qZ P z0 else s1.best,
           inPh := decide (s1.l0 + 3 * s1.gap / 4 < qF P O s1 z0)}

def q2C : Cmd := .ifR (.const 1) (rv rNz)
  (.loop kA nd (.setA aZ nZ kA (.mul (.div (.const 1) (rv rNz)) (av aZ0 nZ kA))))
  (.loop kA nd (.setA aZ nZ kA (av aZ0 nZ kA)))
def q9C : Cmd := .ifR (rv rFz) (rv sUpper) (seqs [.setR sUpper (rv rFz), copyC aZ aBest kA]) .skip
def q10C : Cmd := .ifR (.add (rv sL0) (.div (.mul (.const 3) (rv sGap)) (.const 4))) (rv rFz)
  (.setN sInPh (.const 1)) (.setN sInPh (.const 0))

def qA : Cmd := seqs [nrmC aZ0 nZ nNa nD nD nNa rNz, q2C,
  .loop kA nd (.setQP kA (.mul (rv rR) (av aZ nZ kA))), .query rVal]
def qB : Cmd := seqs [.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR))),
  .loop kA nd (.setA aCg sND kA (.mul (.div (.const 1) (rv rG)) (.qg kA))),
  dotC aCg sND aZ nZ rCv, .setA aCc sN nZ (.sub (rv rFz) (rv rCv))]
def qC : Cmd := seqs [q9C, q10C, .setN sN (.add (nv sN) (.const 1)),
  .setN sND (.add (nv sND) (nv nd))]

theorem den_seqs_append (O : Oracle d) (ω : Tape) (l₁ l₂ : List Cmd) (σ : HState d) :
    den O ω (seqs (l₁ ++ l₂)) σ = den O ω (seqs l₂) (den O ω (seqs l₁) σ) := by
  induction l₁ generalizing σ with
  | nil => rfl
  | cons c l ih => exact ih (den O ω c σ)

theorem queryC_eq (O : Oracle d) (ω : Tape) (σ : HState d) :
    den O ω queryC σ = den O ω qC (den O ω qB (den O ω qA σ)) := by
  have h1 : queryC = seqs ([nrmC aZ0 nZ nNa nD nD nNa rNz, q2C,
      .loop kA nd (.setQP kA (.mul (rv rR) (av aZ nZ kA))), .query rVal] ++
      ([.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR))),
      .loop kA nd (.setA aCg sND kA (.mul (.div (.const 1) (rv rG)) (.qg kA))),
      dotC aCg sND aZ nZ rCv, .setA aCc sN nZ (.sub (rv rFz) (rv rCv))] ++
      [q9C, q10C, .setN sN (.add (nv sN) (.const 1)), .setN sND (.add (nv sND) (nv nd))])) := rfl
  rw [h1, den_seqs_append, den_seqs_append]
  rfl

theorem q2_spec (O : Oracle d) (ω : Tape) (σ : HState d) (a : ℝ) (hd : σ.n nd = d)
    (hz : σ.n nZ = 0) (hN : σ.r rNz = nrm a (vecOf σ aZ0 0)) :
    vecOf (den O ω q2C σ) aZ 0 = clampA a (vecOf σ aZ0 0) ∧
    (den O ω q2C σ).clock ≤ σ.clock + 40 * (d + 1) := by
  unfold q2C
  rw [den_ifR]
  by_cases h : (RE.const 1).eval σ < (rv rNz).eval σ
  · rw [if_pos h]
    have h' : 1 < nrm a (vecOf σ aZ0 0) := by
      simp only [RE.eval, eval_rv, hN] at h; exact h
    obtain ⟨h1, h2⟩ := fill O ω kA nZ aZ (.mul (.div (.const 1) (rv rNz)) (av aZ0 nZ kA))
      {σ with clock := σ.clock + (RE.const 1).len + (rv rNz).len + 2}
      (fun j => 1 / σ.r rNz * σ.arr aZ0 j) hd (by decide) (by
        intro j hj τ hi hA
        simp only [RE.eval, eval_rv, eval_av, hi]
        rw [hA.r rNz (by decide), hA.arr aZ0 (by decide), hA.n nZ (by decide)]
        show 1 / σ.r rNz * σ.arr aZ0 (σ.n nZ + j) = _
        rw [hz, zero_add])
    refine ⟨?_, ?_⟩
    · have h1' := h1
      rw [show ({σ with clock := σ.clock + (RE.const 1).len + (rv rNz).len + 2} : HState d).n nZ = 0
        from hz] at h1'
      rw [vecOf_of_fill (f := fun j => 1 / σ.r rNz * σ.arr aZ0 j) h1']
      funext k
      simp only [clampA, if_neg (not_le.mpr h'), Pi.smul_apply, smul_eq_mul, vecOf_apply,
        zero_add, hN]
    · rw [h2]; simp only [RE.len, rv, av]; omega
  · rw [if_neg h]
    have h' : nrm a (vecOf σ aZ0 0) ≤ 1 := by
      simp only [RE.eval, eval_rv, hN, not_lt] at h; exact h
    obtain ⟨h1, h2⟩ := fill O ω kA nZ aZ (av aZ0 nZ kA)
      {σ with clock := σ.clock + (RE.const 1).len + (rv rNz).len + 2}
      (fun j => σ.arr aZ0 j) hd (by decide) (by
        intro j hj τ hi hA
        simp only [eval_av, hi]
        rw [hA.arr aZ0 (by decide), hA.n nZ (by decide)]
        show σ.arr aZ0 (σ.n nZ + j) = _
        rw [hz, zero_add])
    refine ⟨?_, ?_⟩
    · have h1' := h1
      rw [show ({σ with clock := σ.clock + (RE.const 1).len + (rv rNz).len + 2} : HState d).n nZ = 0
        from hz] at h1'
      rw [vecOf_of_fill (f := fun j => σ.arr aZ0 j) h1']
      funext k
      simp only [clampA, if_pos h', vecOf_apply, zero_add]
    · rw [h2]; simp only [RE.len, rv, av]; omega

theorem partA (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP) (s1 : AState d) (z0 : Vec d)
    (hB : Base σ) (hP : APok σ P) (hh : σ.history = s1.hist) (hz0 : vecOf σ aZ0 0 = z0) :
    vecOf (den O ω qA σ) aZ 0 = qZ P z0 ∧
    (den O ω qA σ).r rVal = (qAns P O s1 z0).val ∧
    (∀ j (h : j < d), (den O ω qA σ).qg j = (qAns P O s1 z0).grad ⟨j, h⟩) ∧
    (den O ω qA σ).history = s1.hist ++ [⟨P.R • qZ P z0, qAns P O s1 z0⟩] ∧
    (den O ω qA σ).clock ≤ σ.clock + 200 * (d + 1) := by
  unfold qA
  rw [den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_nil]
  have hA1 := agree_den O ω (nrmC aZ0 nZ nNa nD nD nNa rNz) σ
  obtain ⟨h1v, h1c⟩ := nrmC_spec O ω aZ0 nZ nNa nD nD nNa rNz σ P.sp.a hB.d (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hP.sp.a hP.sp.ai
  generalize den O ω (nrmC aZ0 nZ nNa nD nD nNa rNz) σ = σ1 at hA1 h1v h1c ⊢
  have P1 := SamePar.of_agree hA1 (by decide)
  have hd1 : σ1.n nd = d := (P1.n nd (by decide)).trans hB.d
  have hz1 : σ1.n nZ = 0 := (P1.n nZ (by decide)).trans hB.z
  have hv1 : vecOf σ1 aZ0 0 = z0 := by rw [vecOf_congr (hA1.arr aZ0 (by decide)), hz0]
  rw [hB.z, hz0] at h1v
  have hA2 := agree_den O ω q2C σ1
  obtain ⟨h2v, h2c⟩ := q2_spec O ω σ1 P.sp.a hd1 hz1 (by rw [h1v, hv1])
  rw [hv1] at h2v
  generalize den O ω q2C σ1 = σ2 at hA2 h2v h2c ⊢
  have P2 := P1.trans (SamePar.of_agree hA2 (by decide))
  have hd2 : σ2.n nd = d := (P2.n nd (by decide)).trans hB.d
  have hz2 : σ2.n nZ = 0 := (P2.n nZ (by decide)).trans hB.z
  have hR2 : σ2.r rR = P.R := (P2.r rR (by decide)).trans hP.R
  have hA3 := agree_den O ω (.loop kA nd (.setQP kA (.mul (rv rR) (av aZ nZ kA)))) σ2
  obtain ⟨h3v, h3c⟩ := loop_setQP O ω σ2 (.mul (rv rR) (av aZ nZ kA))
    (fun j => P.R * σ2.arr aZ j) hd2 (by
      intro j hj τ hi hA
      simp only [RE.eval, eval_rv, eval_av, hi]
      rw [hA.r rR (by decide), hA.n nZ (by decide), hA.arr aZ (by decide), hz2, zero_add, hR2])
  generalize den O ω (.loop kA nd (.setQP kA (.mul (rv rR) (av aZ nZ kA)))) σ2 = σ3
    at hA3 h3v h3c ⊢
  have hpt : (fun j : Fin d => σ3.qp j.val) = P.R • qZ P z0 := by
    funext j
    unfold qZ
    rw [h3v j.val j.2, ← h2v]
    simp only [Pi.smul_apply, smul_eq_mul, vecOf_apply, zero_add]
  have hist3 : σ3.history = s1.hist :=
    (hA3.hist (by decide)).trans ((hA2.hist (by decide)).trans ((hA1.hist (by decide)).trans hh))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show vecOf σ3 aZ 0 = _
    rw [vecOf_congr (hA3.arr aZ (by decide)), h2v]; rfl
  · rw [den_query_r, Function.update_self, hist3, hpt]; rfl
  · intro j h
    rw [den_query_qg]
    simp only [dif_pos h]
    rw [hist3, hpt]; rfl
  · rw [den_query_history, hist3, hpt]; rfl
  · rw [den_query_clock]
    simp only [RE.len, rv, av] at h3c
    omega

theorem partB (O : Oracle d) (ω : Tape) (σ : HState d) (G R v : ℝ) (g z : Vec d) (n : ℕ)
    (hB : Base σ) (hG : σ.r rG = G) (hR : σ.r rR = R) (hv : σ.r rVal = v)
    (hg : ∀ j (h : j < d), σ.qg j = g ⟨j, h⟩) (hz : vecOf σ aZ 0 = z) (hn : σ.n sN = n)
    (hnd : σ.n sND = n * d) :
    (den O ω qB σ).r rFz = v / (G * R) ∧
    vecOf (den O ω qB σ) aCg (n * d) = (1 / G) • g ∧
    (∀ m < n * d, (den O ω qB σ).arr aCg m = σ.arr aCg m) ∧
    (den O ω qB σ).arr aCc =
      Function.update (σ.arr aCc) n (v / (G * R) - dotV ((1 / G) • g) z) ∧
    (den O ω qB σ).clock ≤ σ.clock + 200 * (d + 1) := by
  unfold qB
  rw [den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_nil]

  have hA5 := agree_den O ω (.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR)))) σ
  have h5v : (den O ω (.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR)))) σ).r rFz =
      v / (G * R) := by
    simp only [den_setR_r, Function.update_self, RE.eval, eval_rv, hv, hG, hR]
  have h5c : (den O ω (.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR)))) σ).clock =
      σ.clock + 15 := by
    simp only [den_setR_clock, RE.len, rv]
  generalize den O ω (.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR)))) σ = σ5
    at hA5 h5v h5c ⊢
  have hd5 : σ5.n nd = d := (hA5.n nd (by decide)).trans hB.d
  have hnd5 : σ5.n sND = n * d := (hA5.n sND (by decide)).trans hnd

  have hA6 := agree_den O ω (.loop kA nd (.setA aCg sND kA (.mul (.div (.const 1) (rv rG))
    (.qg kA)))) σ5
  obtain ⟨h6a, h6c⟩ := fill O ω kA sND aCg (.mul (.div (.const 1) (rv rG)) (.qg kA)) σ5
    (fun j => 1 / G * (if h : j < d then g ⟨j, h⟩ else 0)) hd5 (by decide) (by
      intro j hj τ hi hA
      simp only [RE.eval, eval_rv, hi, if_pos hj, dif_pos hj]
      rw [hA.r rG (by decide), hA.qg (by decide), hA5.r rG (by decide), hA5.qg (by decide), hG,
        hg j hj])
  rw [hnd5] at h6a
  generalize den O ω (.loop kA nd (.setA aCg sND kA (.mul (.div (.const 1) (rv rG))
    (.qg kA)))) σ5 = σ6 at hA6 h6a h6c ⊢
  have hg6 : vecOf σ6 aCg (n * d) = (1 / G) • g := by
    rw [vecOf_of_fill (f := fun j => 1 / G * (if h : j < d then g ⟨j, h⟩ else 0)) h6a]
    funext k
    simp only [dif_pos k.2, Pi.smul_apply, smul_eq_mul]
  have hd6 : σ6.n nd = d := (hA6.n nd (by decide)).trans hd5
  have hnd6 : σ6.n sND = n * d := (hA6.n sND (by decide)).trans hnd5
  have hz6 : σ6.n nZ = 0 := (hA6.n nZ (by decide)).trans ((hA5.n nZ (by decide)).trans hB.z)
  have hzv6 : vecOf σ6 aZ 0 = z := by
    rw [vecOf_congr (hA6.arr aZ (by decide)), vecOf_congr (hA5.arr aZ (by decide)), hz]

  have hA7 := agree_den O ω (dotC aCg sND aZ nZ rCv) σ6
  obtain ⟨h7v, h7c⟩ := dotC_spec O ω aCg sND aZ nZ rCv σ6 hd6 (by decide) (by decide)
  rw [hnd6, hz6, hg6, hzv6] at h7v
  generalize den O ω (dotC aCg sND aZ nZ rCv) σ6 = σ7 at hA7 h7v h7c ⊢
  have hfz7 : σ7.r rFz = v / (G * R) := (hA7.r rFz (by decide)).trans ((hA6.r rFz (by decide)).trans h5v)
  have hn7 : σ7.n sN = n :=
    (hA7.n sN (by decide)).trans ((hA6.n sN (by decide)).trans ((hA5.n sN (by decide)).trans hn))
  have hz7 : σ7.n nZ = 0 := (hA7.n nZ (by decide)).trans hz6
  have hcc7 : σ7.arr aCc = σ.arr aCc :=
    (hA7.arr aCc (by decide)).trans ((hA6.arr aCc (by decide)).trans (hA5.arr aCc (by decide)))
  have hcg7 : σ7.arr aCg = σ6.arr aCg := hA7.arr aCg (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [den_setA_r]; exact hfz7
  · rw [vecOf_congr (show (den O ω (.setA aCc sN nZ (.sub (rv rFz) (rv rCv))) σ7).arr aCg =
      σ6.arr aCg from by simp only [den_setA_arr]; rw [Function.update_of_ne (by decide)]; exact hcg7)]
    exact hg6
  · intro m hm
    simp only [den_setA_arr]
    rw [Function.update_of_ne (by decide), hcg7, h6a]
    dsimp only
    rw [if_neg (by omega), hA5.arr aCg (by decide)]
  · simp only [den_setA_arr, Function.update_self, RE.eval, eval_rv, hn7, hz7, hfz7, h7v,
      hcc7, add_zero]
  · simp only [den_setA_clock, RE.len, rv]
    simp only [RE.len, rv] at h6c
    omega

theorem q9_spec (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    (den O ω q9C σ).r sUpper = (if σ.r rFz < σ.r sUpper then σ.r rFz else σ.r sUpper) ∧
    vecOf (den O ω q9C σ) aBest 0 =
      (if σ.r rFz < σ.r sUpper then vecOf σ aZ 0 else vecOf σ aBest 0) ∧
    (den O ω q9C σ).clock ≤ σ.clock + 30 * (d + 1) := by
  unfold q9C
  rw [den_ifR]
  by_cases h : (rv rFz).eval σ < (rv sUpper).eval σ
  · have h' : σ.r rFz < σ.r sUpper := h
    rw [if_pos h, if_pos h', if_pos h', den_seqs_cons, den_seqs_cons, den_seqs_nil]
    unfold copyC
    obtain ⟨h1, h2⟩ := fill O ω kA nZ aBest (av aZ nZ kA)
      (den O ω (.setR sUpper (rv rFz)) {σ with clock := σ.clock + (rv rFz).len + (rv sUpper).len + 2})
      (fun j => σ.arr aZ j) hd (by decide) (by
        intro j hj τ hi hA
        simp only [eval_av, hi]
        rw [hA.arr aZ (by decide), hA.n nZ (by decide)]
        show σ.arr aZ (σ.n nZ + j) = _
        rw [hz, zero_add])
    refine ⟨?_, ?_, ?_⟩
    · rw [den_r O ω (by decide)]
      simp only [den_setR_r, Function.update_self, eval_rv]
    · have h1' := h1
      rw [show (den O ω (.setR sUpper (rv rFz))
        {σ with clock := σ.clock + (rv rFz).len + (rv sUpper).len + 2}).n nZ = 0 from hz] at h1'
      rw [vecOf_of_fill (f := fun j => σ.arr aZ j) h1']
      funext k
      simp only [vecOf_apply, zero_add]
    · rw [h2]; simp only [den_setR_clock, RE.len, rv, av]; omega
  · have h' : ¬ σ.r rFz < σ.r sUpper := h
    rw [if_neg h, if_neg h', if_neg h']
    refine ⟨rfl, rfl, ?_⟩
    simp only [den_skip, RE.len, rv]; omega

theorem q10_spec (O : Oracle d) (ω : Tape) (σ : HState d) :
    (den O ω q10C σ).n sInPh =
      (if decide (σ.r sL0 + 3 * σ.r sGap / 4 < σ.r rFz) then 1 else 0) ∧
    (∀ i, i ≠ sInPh → (den O ω q10C σ).n i = σ.n i) ∧
    (den O ω q10C σ).r = σ.r ∧ (den O ω q10C σ).arr = σ.arr ∧
    (den O ω q10C σ).clock ≤ σ.clock + 20 := by
  unfold q10C
  rw [den_ifR]
  by_cases h : (RE.add (rv sL0) (.div (.mul (.const 3) (rv sGap)) (.const 4))).eval σ <
    (rv rFz).eval σ
  · have h' : σ.r sL0 + 3 * σ.r sGap / 4 < σ.r rFz := by
      simp only [RE.eval, eval_rv] at h; exact h
    rw [if_pos h]
    refine ⟨?_, fun i hi => ?_, rfl, rfl, ?_⟩
    · simp [h', NE.eval]
    · simp only [den_setN_n]; rw [Function.update_of_ne hi]
    · simp only [den_setN_clock, RE.len, rv, NE.len]; omega
  · have h' : ¬ σ.r sL0 + 3 * σ.r sGap / 4 < σ.r rFz := by
      simp only [RE.eval, eval_rv] at h; exact h
    rw [if_neg h]
    refine ⟨?_, fun i hi => ?_, rfl, rfl, ?_⟩
    · simp [h', NE.eval]
    · simp only [den_setN_n]; rw [Function.update_of_ne hi]
    · simp only [den_setN_clock, RE.len, rv, NE.len]; omega

theorem idx_lt {i k n : ℕ} (hk : k < d) (hi : i < n) : i * d + k < n * d := by
  have h1 : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.succ_mul] at h1
  omega

theorem queryC_spec (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP) (s1 : AState d)
    (z0 : Vec d) (hB : Base σ) (hP : APok σ P) (hS : StW σ P s1) (hT : s1.n < P.T)
    (hz0 : vecOf σ aZ0 0 = z0) :
    StW (den O ω queryC σ) P (qRes P O s1 z0) ∧ (den O ω queryC σ).cursor = σ.cursor ∧
    (den O ω queryC σ).clock ≤ σ.clock + 1000 * (d + 1) := by
  have hAq := agree_den O ω queryC σ
  have hlow := hAq.r sLower (by decide)
  have hl0 := hAq.r sL0 (by decide)
  have hgap := hAq.r sGap (by decide)
  have hdone := hAq.n sDone (by decide)
  have hcur := hAq.cursor (by decide)
  rw [queryC_eq] at hlow hl0 hgap hdone hcur ⊢

  have hAa := agree_den O ω qA σ
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := partA O ω σ P s1 z0 hB hP hS.hist hz0
  generalize den O ω qA σ = σa at hAa ha1 ha2 ha3 ha4 ha5 hlow hl0 hgap hdone hcur ⊢
  have Pa := SamePar.of_agree hAa (by decide)

  have hAb := agree_den O ω qB σa
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := partB O ω σa P.G P.R (qAns P O s1 z0).val
    (qAns P O s1 z0).grad (qZ P z0) s1.n (baseTr hB Pa) ((Pa.r rG (by decide)).trans hP.G)
    ((Pa.r rR (by decide)).trans hP.R) ha2 ha3 ha1 ((hAa.n sN (by decide)).trans hS.n)
    ((hAa.n sND (by decide)).trans hS.nd)
  generalize den O ω qB σa = σb at hAb hb1 hb2 hb3 hb4 hb5 hlow hl0 hgap hdone hcur ⊢
  have Pb := Pa.trans (SamePar.of_agree hAb (by decide))

  rw [show qC = seqs [q9C, q10C, .setN sN (.add (nv sN) (.const 1)),
    .setN sND (.add (nv sND) (nv nd))] from rfl] at hlow hl0 hgap hdone hcur ⊢
  rw [den_seqs_cons] at hlow hl0 hgap hdone hcur ⊢
  have hA9 := agree_den O ω q9C σb
  obtain ⟨h9u, h9b, h9c⟩ := q9_spec O ω σb ((Pb.n nd (by decide)).trans hB.d)
    ((Pb.n nZ (by decide)).trans hB.z)
  generalize den O ω q9C σb = σ9 at hA9 h9u h9b h9c hlow hl0 hgap hdone hcur ⊢
  rw [den_seqs_cons] at hlow hl0 hgap hdone hcur ⊢
  have hA10 := agree_den O ω q10C σ9
  obtain ⟨h10i, h10n, h10r, h10a, h10c⟩ := q10_spec O ω σ9
  generalize den O ω q10C σ9 = σ10 at hA10 h10i h10n h10r h10a h10c hlow hl0 hgap hdone hcur ⊢
  rw [den_seqs_cons, den_seqs_cons, den_seqs_nil] at hlow hl0 hgap hdone hcur ⊢

  have hfz : σb.r rFz = qF P O s1 z0 := hb1
  have hupb : σb.r sUpper = s1.upper :=
    (hAb.r sUpper (by decide)).trans ((hAa.r sUpper (by decide)).trans hS.upper)
  have hcg : σ10.arr aCg = σb.arr aCg := by rw [h10a]; exact hA9.arr aCg (by decide)
  have hcc : σ10.arr aCc = σb.arr aCc := by rw [h10a]; exact hA9.arr aCc (by decide)
  have hcca : σa.arr aCc = σ.arr aCc := hAa.arr aCc (by decide)
  have hcga : σa.arr aCg = σ.arr aCg := hAa.arr aCg (by decide)
  have hn10 : σ10.n sN = s1.n := by
    rw [h10n sN (by decide), hA9.n sN (by decide), hAb.n sN (by decide), hAa.n sN (by decide),
      hS.n]
  have hnd10 : σ10.n sND = s1.n * d := by
    rw [h10n sND (by decide), hA9.n sND (by decide), hAb.n sND (by decide),
      hAa.n sND (by decide), hS.nd]
  have hd10 : σ10.n nd = d := by
    rw [h10n nd (by decide), hA9.n nd (by decide), Pb.n nd (by decide), hB.d]
  set τ := den O ω (.setN sND (.add (nv sND) (nv nd)))
    (den O ω (.setN sN (.add (nv sN) (.const 1))) σ10) with hτ
  have hτa : τ.arr = σ10.arr := by rw [hτ]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcur, ?_⟩
  · rw [hτ]; simp only [den_setN_n]
    rw [Function.update_of_ne (by decide), Function.update_self]
    simp only [NE.eval, nv]
    rw [hn10]; rfl
  · rw [hτ]; simp only [den_setN_n, Function.update_self, NE.eval, nv]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hnd10, hd10]
    show s1.n * d + d = (s1.n + 1) * d
    ring
  · intro i hi
    rw [vecOf_congr (show τ.arr aCg = σb.arr aCg by rw [hτa, hcg]),
      show τ.arr aCc = σb.arr aCc by rw [hτa, hcc]]
    show vecOf σb aCg (i * d) = (Function.update s1.C s1.n _ i).1 ∧
      σb.arr aCc i = (Function.update s1.C s1.n _ i).2
    by_cases hin : i = s1.n
    · subst hin
      rw [Function.update_self, hb4, Function.update_self]
      exact ⟨hb2, rfl⟩
    · have hi' : i < s1.n := by
        have : i < s1.n + 1 := hi
        omega
      rw [Function.update_of_ne hin, hb4, Function.update_of_ne hin, hcca]
      refine ⟨?_, (hS.cuts i hi').2⟩
      rw [← (hS.cuts i hi').1]
      funext k
      simp only [vecOf_apply]
      rw [hb3 _ (idx_lt k.2 hi'), hcga]
  · exact hlow.trans hS.lower
  · rw [hτ]; simp only [den_setN_r]
    rw [h10r, h9u, hfz, hupb]; rfl
  · exact hl0.trans hS.l0
  · exact hgap.trans hS.gap
  · rw [vecOf_congr (show τ.arr aBest = σ9.arr aBest by rw [hτa, h10a])]
    rw [h9b, hfz, hupb, vecOf_congr (hAb.arr aZ (by decide)), ha1,
      vecOf_congr (hAb.arr aBest (by decide)), vecOf_congr (hAa.arr aBest (by decide)), hS.best]
    rfl
  · rw [hτ]; simp only [den_setN_n]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h10i,
      hA9.r sL0 (by decide), hA9.r sGap (by decide), hA9.r rFz (by decide), hfz,
      hAb.r sL0 (by decide), hAb.r sGap (by decide), hAa.r sL0 (by decide),
      hAa.r sGap (by decide), hS.l0, hS.gap]
    rfl
  · rw [hdone]; exact hS.done
  · rw [hτ]; simp only [den_setN_history]
    rw [hA10.hist (by decide), hA9.hist (by decide), hAb.hist (by decide), ha4]
    rfl
  · show 1 ≤ s1.n + 1; omega
  · show s1.n + 1 ≤ P.T; omega
  · rw [hτ]
    simp only [den_setN_clock, NE.len, nv]
    omega

end NSI.STEP
end

section
open NondualStable.Optimization

namespace NSI.STEP
open NSI

variable {d : ℕ}

noncomputable def tailRes (P : AP) (O : Oracle d) (ω : Tape) (s1 : AState d)
    (cr : ℝ × ℝ × Vec d) : AState d :=
  if s1.l0 + s1.gap / 8 ≤ cr.1 then {s1 with lower := max s1.lower cr.1, inPh := false} else
  if P.T ≤ s1.n then {s1 with done := true} else
  match centerA P.sp s1.n s1.C (s1.l0 + s1.gap / 4) s1.gap cr.2.2 P.Ns P.theta
      (blockOf P.Ns (s1.n - 1) ω) with
  | none => {s1 with done := true}
  | some z0 => qRes P O s1 z0

theorem tailRes_none (P : AP) (O : Oracle d) (ω : Tape) (s1 : AState d) (cr : ℝ × ℝ × Vec d)
    (h1 : ¬ s1.l0 + s1.gap / 8 ≤ cr.1) (h2 : ¬ P.T ≤ s1.n)
    (h3 : centerA P.sp s1.n s1.C (s1.l0 + s1.gap / 4) s1.gap cr.2.2 P.Ns P.theta
      (blockOf P.Ns (s1.n - 1) ω) = none) :
    tailRes P O ω s1 cr = {s1 with done := true} := by
  unfold tailRes; rw [if_neg h1, if_neg h2, h3]

theorem tailRes_some (P : AP) (O : Oracle d) (ω : Tape) (s1 : AState d) (cr : ℝ × ℝ × Vec d)
    (z0 : Vec d) (h1 : ¬ s1.l0 + s1.gap / 8 ≤ cr.1) (h2 : ¬ P.T ≤ s1.n)
    (h3 : centerA P.sp s1.n s1.C (s1.l0 + s1.gap / 4) s1.gap cr.2.2 P.Ns P.theta
      (blockOf P.Ns (s1.n - 1) ω) = some z0) :
    tailRes P O ω s1 cr = qRes P O s1 z0 := by
  unfold tailRes; rw [if_neg h1, if_neg h2, h3]

def centerBr : Cmd :=
  seqs [.setR rH (.add (rv sL0) (.div (rv sGap) (.const 4))),
             .setR rGam (rv sGap),
             centerC,
             .ifN (.const 0) (nv nTr) (.setN sDone (.const 1)) queryC]

theorem astepTail_eq : astepTail =
    .ifR (rv rCrLow) (.add (rv sL0) (.div (rv sGap) (.const 8)))
      (.ifN (nv sN) (nv nT) centerBr (.setN sDone (.const 1)))
      (seqs [.setR sLower (maxE (rv sLower) (rv rCrLow)), .setN sInPh (.const 0)]) := rfl

theorem blk_eq (ω : Tape) (Ns n c : ℕ) (hc : c = (n - 1) * Ns * d) :
    (fun j (i : Fin d) => ω (c + j * d + i.val)) = blockOf Ns (n - 1) ω := by
  funext j i
  simp only [blockOf, sampleGaussian]
  congr 1
  rw [hc]; ring

theorem clock_arith (Q d k C b a : ℕ) (hd : d ≤ Q)
    (ha : a ≤ b + C * (Q + 1) ^ k + 1000 * (d + 1) + 100) :
    a ≤ b + (C + 2000) * (Q + 1) ^ (k + 1) := by
  have h1 : (Q + 1) ^ k ≤ (Q + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (Q + 1) ^ 1 ≤ (Q + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : C * (Q + 1) ^ k ≤ C * (Q + 1) ^ (k + 1) := Nat.mul_le_mul_left _ h1
  rw [pow_one] at h2
  rw [add_mul]
  omega

theorem lowerBr (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP) (s1 : AState d) (c : ℝ)
    (hS : StOK σ P s1) (hc : σ.r rCrLow = c) :
    StOK (den O ω (seqs [.setR sLower (maxE (rv sLower) (rv rCrLow)), .setN sInPh (.const 0)]) σ)
      P {s1 with lower := max s1.lower c, inPh := false} ∧
    (den O ω (seqs [.setR sLower (maxE (rv sLower) (rv rCrLow)), .setN sInPh (.const 0)]) σ).clock
      ≤ σ.clock + 20 := by
  rw [den_seqs_cons, den_seqs_cons, den_seqs_nil]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp (disch := decide) only [den_setN_n, den_setR_n, Function.update_of_ne]; exact hS.n
  · simp (disch := decide) only [den_setN_n, den_setR_n, Function.update_of_ne]; exact hS.nd
  · intro i hi
    simp only [vecOf, den_setN_arr, den_setR_arr]
    exact hS.cuts i hi
  · simp (disch := decide) only [den_setN_r, den_setR_r, Function.update_self, eval_maxE, eval_rv]
    rw [hS.lower, hc]
  · simp (disch := decide) only [den_setN_r, den_setR_r, Function.update_of_ne]; exact hS.upper
  · simp (disch := decide) only [den_setN_r, den_setR_r, Function.update_of_ne]; exact hS.l0
  · simp (disch := decide) only [den_setN_r, den_setR_r, Function.update_of_ne]; exact hS.gap
  · simp only [vecOf, den_setN_arr, den_setR_arr]; exact hS.best
  · simp (disch := decide) only [den_setN_n, Function.update_self, NE.eval]; rfl
  · simp (disch := decide) only [den_setN_n, den_setR_n, Function.update_of_ne]; exact hS.done
  · exact hS.hist
  · exact hS.cursor
  · exact hS.npos
  · exact hS.nle
  · simp only [den_setN_clock, den_setR_clock, NE.len, RE.len, maxE, rv]; omega

theorem tail_spec : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP)
    (s1 : AState d) (Q : ℕ) (cr : ℝ × ℝ × Vec d), 0 < d → Base σ → APok σ P → Qok σ Q →
    StOK σ P s1 → s1.done = false → σ.r rCrLow = cr.1 → vecOf σ aY 0 = cr.2.2 →
    StOK (den O ω astepTail σ) P (tailRes P O ω s1 cr) ∧
    (den O ω astepTail σ).clock ≤ σ.clock + C * (Q + 1) ^ k := by
  obtain ⟨C2, k2, hcen⟩ := centerC_spec_pf
  refine ⟨C2 + 2000, k2 + 1, ?_⟩
  intro d O ω σ P s1 Q cr hd0 hB hP hQ hS hdn hcr hy
  have hdQ : d ≤ Q := hB.d ▸ hQ.d
  rw [astepTail_eq, den_ifR]
  by_cases h1 : (rv rCrLow).eval σ < (RE.add (rv sL0) (.div (rv sGap) (.const 8))).eval σ
  · have h1' : ¬ s1.l0 + s1.gap / 8 ≤ cr.1 := by
      simp only [RE.eval, eval_rv, hcr, hS.l0, hS.gap] at h1
      exact not_le.mpr h1
    rw [if_pos h1, den_ifN]
    generalize hσ' : ({σ with clock := σ.clock + (rv rCrLow).len +
      (RE.add (rv sL0) (.div (rv sGap) (.const 8))).len + 2} : HState d) = σ'
    have Pσ' : SamePar σ σ' := hσ' ▸ SamePar.clk σ _
    have Sσ' : SameSt σ σ' := hσ' ▸ SameSt.clk σ _
    have hσ'd : σ'.n sDone = σ.n sDone := by rw [← hσ']
    have hσ'c : σ'.cursor = σ.cursor := by rw [← hσ']
    have hσ'k : σ'.clock = σ.clock + 16 := by rw [← hσ']; simp only [RE.len, rv]
    by_cases h2 : (nv sN).eval σ' < (nv nT).eval σ'
    · have h2' : ¬ P.T ≤ s1.n := by
        simp only [NE.eval, nv] at h2
        rw [Sσ'.n, Pσ'.n nT (by decide), hS.n, hP.T] at h2
        omega
      rw [if_pos h2]
      unfold centerBr
      rw [den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_nil]
      generalize hσ'' : ({σ' with clock := σ'.clock + (nv sN).len + (nv nT).len + 2} : HState d)
        = σ''
      have Pσ'' : SamePar σ σ'' := hσ'' ▸ Pσ'.trans (SamePar.clk σ' _)
      have Sσ'' : SameSt σ σ'' := hσ'' ▸ Sσ'.trans (SameSt.clk σ' _)
      have hσ''d : σ''.n sDone = σ.n sDone := by rw [← hσ'', ← hσ'd]
      have hσ''c : σ''.cursor = σ.cursor := by rw [← hσ'', ← hσ'c]
      have hσ''k : σ''.clock = σ.clock + 20 := by rw [← hσ'', hσ'k]; simp only [NE.len, nv]

      have hAh1 := agree_den O ω (.setR rH (.add (rv sL0) (.div (rv sGap) (.const 4)))) σ''
      have hh1 : (den O ω (.setR rH (.add (rv sL0) (.div (rv sGap) (.const 4)))) σ'').r rH =
          s1.l0 + s1.gap / 4 := by
        simp only [den_setR_r, Function.update_self, RE.eval, eval_rv]
        rw [Sσ''.l0, Sσ''.gap, hS.l0, hS.gap]
      have hk1 : (den O ω (.setR rH (.add (rv sL0) (.div (rv sGap) (.const 4)))) σ'').clock =
          σ''.clock + 14 := by
        simp only [den_setR_clock, RE.len, rv]
      generalize den O ω (.setR rH (.add (rv sL0) (.div (rv sGap) (.const 4)))) σ'' = σ1
        at hAh1 hh1 hk1 ⊢
      have hAh2 := agree_den O ω (.setR rGam (rv sGap)) σ1
      have hh2 : (den O ω (.setR rGam (rv sGap)) σ1).r rGam = s1.gap := by
        simp only [den_setR_r, Function.update_self, eval_rv]
        rw [hAh1.r sGap (by decide), Sσ''.gap, hS.gap]
      have hh2' : (den O ω (.setR rGam (rv sGap)) σ1).r rH = s1.l0 + s1.gap / 4 := by
        rw [den_r O ω (by decide)]; exact hh1
      have hk2 : (den O ω (.setR rGam (rv sGap)) σ1).clock = σ1.clock + 4 := by
        simp only [den_setR_clock, RE.len, rv]
      generalize den O ω (.setR rGam (rv sGap)) σ1 = σh at hAh2 hh2 hh2' hk2 ⊢
      have Ph : SamePar σ σh := (Pσ''.trans (SamePar.of_agree hAh1 (by decide))).trans
        (SamePar.of_agree hAh2 (by decide))
      have Sh : SameSt σ σh := (Sσ''.trans (SameSt.of_agree hAh1 (by decide))).trans
        (SameSt.of_agree hAh2 (by decide))
      have hhd : σh.n sDone = σ.n sDone := by
        rw [hAh2.n sDone (by decide), hAh1.n sDone (by decide), hσ''d]
      have hhc : σh.cursor = σ.cursor := by
        rw [hAh2.cursor (by decide), hAh1.cursor (by decide), hσ''c]
      have hhy : vecOf σh aY 0 = cr.2.2 := by
        rw [vecOf_congr (hAh2.arr aY (by decide)), vecOf_congr (hAh1.arr aY (by decide))]
        rw [← hσ'', ← hσ']; exact hy
      have SWh : StW σh P s1 := (StOK.w hS).same Sh hhd
      have hBh := baseTr hB Ph
      have hPh := apTr hP Ph

      have hAc := agree_den O ω centerC σh
      obtain ⟨hc1, hc2, hc3, hc4⟩ := hcen O ω σh P.sp s1.n s1.C Q P.Ns P.theta hd0 hBh hPh.sp
        hdQ (le_trans hS.nle (hP.T ▸ hQ.T)) (hP.sp.K ▸ hQ.K2) (hP.Ns ▸ hQ.Ns)
        (hP.NsD ▸ hQ.NsD) SWh.n SWh.cuts hPh.Ns hPh.NsD hPh.theta
      rw [hh2', hh2, hhy, blk_eq ω P.Ns s1.n σh.cursor (by rw [hhc]; exact hS.cursor hdn)]
        at hc2 hc3
      generalize den O ω centerC σh = σc at hAc hc1 hc2 hc3 hc4 ⊢
      have Pc : SamePar σ σc := Ph.trans (SamePar.of_agree hAc (by decide))
      have Sc : SameSt σ σc := Sh.trans (SameSt.of_agree hAc (by decide))
      have hcd : σc.n sDone = σ.n sDone := by rw [hAc.n sDone (by decide), hhd]
      rw [den_ifN]
      by_cases h3 : (NE.const 0).eval σc < (nv nTr).eval σc
      · rw [if_pos h3]
        have h3' : centerA P.sp s1.n s1.C (s1.l0 + s1.gap / 4) s1.gap cr.2.2 P.Ns P.theta
            (blockOf P.Ns (s1.n - 1) ω) = none := by
          cases hca : centerA P.sp s1.n s1.C (s1.l0 + s1.gap / 4) s1.gap cr.2.2 P.Ns P.theta
            (blockOf P.Ns (s1.n - 1) ω) with
          | none => rfl
          | some z => exfalso
                      have := hc2.mpr ⟨z, hca⟩
                      simp only [NE.eval, nv, this] at h3
                      exact lt_irrefl 0 h3
        rw [tailRes_none P O ω s1 cr h1' h2' h3']
        refine ⟨?_, ?_⟩
        · refine StW.okDone ?_ rfl
          refine (StOK.w hS).setDone ((Sc.trans (SameSt.clk σc _)).trans
            (SameSt.of_agree (agree_den O ω _ _) (by decide))) ?_
          simp only [den_setN_n, Function.update_self, NE.eval]
        · simp only [den_setN_clock, NE.len, nv]
          refine clock_arith Q d k2 C2 _ _ hdQ ?_
          omega
      · rw [if_neg h3]
        have hz : σc.n nTr = 0 := by
          simp only [NE.eval, nv] at h3; omega
        obtain ⟨z0, hz0⟩ := hc2.mp hz
        rw [tailRes_some P O ω s1 cr z0 h1' h2' hz0]
        have SWc : StW {σc with clock := σc.clock + (NE.const 0).len + (nv nTr).len + 2} P s1 :=
          SWh.same ((SameSt.of_agree hAc (by decide)).trans (SameSt.clk σc _))
            (by rw [← hhd] at hcd; exact hcd)
        obtain ⟨hq1, hq2, hq3⟩ := queryC_spec O ω
          {σc with clock := σc.clock + (NE.const 0).len + (nv nTr).len + 2} P s1 z0
          (baseTr hB (Pc.trans (SamePar.clk σc _))) (apTr hP (Pc.trans (SamePar.clk σc _))) SWc
          (not_le.mp h2') (hc3 z0 hz0)
        refine ⟨hq1.ok (fun _ => ?_), ?_⟩
        · rw [hq2]
          show σc.cursor = (s1.n + 1 - 1) * P.Ns * d
          rw [hc1, hhc, hS.cursor hdn]
          obtain ⟨m, hm⟩ : ∃ m, s1.n = m + 1 := ⟨s1.n - 1, by have := hS.npos; omega⟩
          rw [hm]
          simp only [Nat.add_sub_cancel]
          ring
        · refine le_trans hq3 ?_
          simp only [NE.len, nv]
          refine clock_arith Q d k2 C2 _ _ hdQ ?_
          omega
    · have h2' : P.T ≤ s1.n := by
        simp only [NE.eval, nv] at h2
        rw [Sσ'.n, Pσ'.n nT (by decide), hS.n, hP.T] at h2
        omega
      rw [if_neg h2]
      have hres : tailRes P O ω s1 cr = {s1 with done := true} := by
        unfold tailRes; rw [if_neg h1', if_pos h2']
      rw [hres]
      refine ⟨?_, ?_⟩
      · refine StW.okDone ?_ rfl
        refine (StOK.w hS).setDone ((Sσ'.trans (SameSt.clk σ' _)).trans
          (SameSt.of_agree (agree_den O ω _ _) (by decide))) ?_
        simp only [den_setN_n, Function.update_self, NE.eval]
      · simp only [den_setN_clock, NE.len, nv]
        refine clock_arith Q d k2 C2 _ _ hdQ ?_
        omega
  · have h1' : s1.l0 + s1.gap / 8 ≤ cr.1 := by
      simp only [RE.eval, eval_rv, hcr, hS.l0, hS.gap, not_lt] at h1
      exact h1
    rw [if_neg h1]
    have hres : tailRes P O ω s1 cr = {s1 with lower := max s1.lower cr.1, inPh := false} := by
      unfold tailRes; rw [if_pos h1']
    rw [hres]
    obtain ⟨hl1, hl2⟩ := lowerBr O ω {σ with clock := σ.clock + (rv rCrLow).len +
      (RE.add (rv sL0) (.div (rv sGap) (.const 8))).len + 2} P s1 cr.1
      (((StOK.w hS).same (SameSt.clk σ (σ.clock + (rv rCrLow).len +
      (RE.add (rv sL0) (.div (rv sGap) (.const 8))).len + 2)) rfl).ok (fun h => hS.cursor h)) hcr
    refine ⟨hl1, ?_⟩
    refine le_trans hl2 ?_
    simp only [RE.len, rv]
    refine clock_arith Q d k2 C2 _ _ hdQ ?_
    omega

end NSI.STEP
end

section
open NondualStable.Optimization

namespace NSI.STEP
open NSI

variable {d : ℕ}

def flagC : Cmd := .ifN (.const 0) (nv sInPh) .skip
  (.ifR (rv pEps) (.sub (rv sUpper) (rv sLower)) .skip (.setN nFl (.const 1)))
def phC : Cmd := .ifN (.const 0) (nv sInPh) .skip
  (seqs [.setN sInPh (.const 1), .setR sL0 (rv sLower), .setR sGap (.sub (rv sUpper) (rv sLower))])
def bodyC : Cmd := seqs [phC, certC, astepTail]
def mainB : Cmd := seqs [.setN nFl (.const 0), flagC,
  .ifN (.const 0) (nv nFl) (.setN sDone (.const 1)) bodyC]

theorem astepC_eq : astepC = .ifN (.const 0) (nv sDone) .skip mainB := rfl

theorem astep_eq (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) (hd : s.done = false)
    (hc : ¬ (s.inPh = false ∧ s.upper - s.lower ≤ P.eps)) :
    astep P O ω s = tailRes P O ω (startPhase s) (cert (startPhase s).n (startPhase s).C P.a1
      P.exA (startPhase s).upper (startPhase s).lower P.etaMW P.K1) := by
  unfold astep; rw [if_neg (by simp [hd]), if_neg hc]; rfl

theorem flag_val (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP) (s : AState d)
    (hE : σ.r pEps = P.eps) (hS : StW σ P s) (h0 : σ.n nFl = 0) :
    (den O ω flagC σ).n nFl = (if s.inPh = false ∧ s.upper - s.lower ≤ P.eps then 1 else 0) ∧
    (den O ω flagC σ).clock ≤ σ.clock + 20 := by
  unfold flagC
  rw [den_ifN]
  cases hin : s.inPh
  · have h1 : ¬ (NE.const 0).eval σ < (nv sInPh).eval σ := by
      simp only [NE.eval, nv, hS.inPh, hin]; decide
    rw [if_neg h1, den_ifR]
    generalize hσ' : ({σ with clock := σ.clock + (NE.const 0).len + (nv sInPh).len + 2} :
      HState d) = σ'
    have hr' : σ'.r = σ.r := by rw [← hσ']
    have hn' : σ'.n = σ.n := by rw [← hσ']
    have hk' : σ'.clock = σ.clock + 4 := by rw [← hσ']; simp only [NE.len, nv]
    by_cases h2 : (rv pEps).eval σ' < (RE.sub (rv sUpper) (rv sLower)).eval σ'
    · have h2' : ¬ (false = false ∧ s.upper - s.lower ≤ P.eps) := by
        simp only [RE.eval, eval_rv, hr', hE, hS.upper, hS.lower] at h2
        intro h; linarith [h.2]
      rw [if_pos h2, if_neg h2', den_skip]
      exact ⟨(congrFun hn' nFl).trans h0, by simp only [RE.len, rv]; omega⟩
    · have h2' : (false = false ∧ s.upper - s.lower ≤ P.eps) := by
        simp only [RE.eval, eval_rv, hr', hE, hS.upper, hS.lower, not_lt] at h2
        exact ⟨rfl, h2⟩
      rw [if_neg h2, if_pos h2']
      refine ⟨by simp only [den_setN_n, Function.update_self, NE.eval], ?_⟩
      simp only [den_setN_clock, NE.len, nv, RE.len, rv]; omega
  · have h1 : (NE.const 0).eval σ < (nv sInPh).eval σ := by
      simp only [NE.eval, nv, hS.inPh, hin]; decide
    have h2' : ¬ (true = false ∧ s.upper - s.lower ≤ P.eps) := by simp
    rw [if_pos h1, if_neg h2', den_skip]
    exact ⟨h0, by simp only [NE.len, nv]; omega⟩

theorem phC_spec (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP) (s : AState d)
    (hS : StOK σ P s) :
    StOK (den O ω phC σ) P (startPhase s) ∧ SamePar σ (den O ω phC σ) ∧
    (den O ω phC σ).clock ≤ σ.clock + 30 := by
  have hA := agree_den O ω phC σ
  have Pp := SamePar.of_agree hA (by decide)
  refine ⟨?_, Pp, ?_⟩
  · unfold phC
    rw [den_ifN]
    cases hin : s.inPh
    · have h1 : ¬ (NE.const 0).eval σ < (nv sInPh).eval σ := by
        simp only [NE.eval, nv, hS.inPh, hin]; decide
      have hsp : startPhase s = {s with inPh := true, l0 := s.lower, gap := s.upper - s.lower} := by
        simp [startPhase, hin]
      rw [if_neg h1, hsp, den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_nil]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp (disch := decide) only [den_setN_n, den_setR_n, Function.update_of_ne]; exact hS.n
      · simp (disch := decide) only [den_setN_n, den_setR_n, Function.update_of_ne]; exact hS.nd
      · intro i hi
        simp only [vecOf, den_setN_arr, den_setR_arr]
        exact hS.cuts i hi
      · simp (disch := decide) only [den_setN_r, den_setR_r, Function.update_of_ne]
        exact hS.lower
      · simp (disch := decide) only [den_setN_r, den_setR_r, Function.update_of_ne]
        exact hS.upper
      · simp (disch := decide) only [den_setN_r, den_setR_r, Function.update_of_ne,
          Function.update_self, eval_rv]
        exact hS.lower
      · simp (disch := decide) only [den_setN_r, den_setR_r, Function.update_of_ne,
          Function.update_self, eval_rv, RE.eval]
        rw [hS.upper, hS.lower]
      · simp only [vecOf, den_setN_arr, den_setR_arr]; exact hS.best
      · simp (disch := decide) only [den_setN_n, den_setR_n, Function.update_self, NE.eval]; rfl
      · simp (disch := decide) only [den_setN_n, den_setR_n, Function.update_of_ne]
        exact hS.done
      · exact hS.hist
      · exact hS.cursor
      · exact hS.npos
      · exact hS.nle
    · have h1 : (NE.const 0).eval σ < (nv sInPh).eval σ := by
        simp only [NE.eval, nv, hS.inPh, hin]; decide
      have hsp : startPhase s = s := by simp [startPhase, hin]
      rw [if_pos h1, hsp, den_skip]
      exact ((StOK.w hS).same (SameSt.clk σ (σ.clock + (NE.const 0).len + (nv sInPh).len + 2))
        rfl).ok hS.cursor
  · unfold phC
    rw [den_ifN]
    split_ifs
    · simp only [den_skip, NE.len, nv]; omega
    · simp only [den_seqs_cons, den_seqs_nil, den_setN_clock, den_setR_clock, NE.len, nv,
        RE.len, rv]
      omega

theorem startPhase_done (s : AState d) : (startPhase s).done = s.done := by
  unfold startPhase; split <;> rfl

theorem astepC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP)
    (s : AState d) (Q : ℕ), 0 < d → Base σ → APok σ P → Qok σ Q → StOK σ P s →
    StOK (den O ω astepC σ) P (astep P O ω s) ∧
    (den O ω astepC σ).clock ≤ σ.clock + C * (Q + 1) ^ k := by
  obtain ⟨C1, k1, hcert⟩ := certC_spec_pf
  obtain ⟨C3, k3, htail⟩ := tail_spec
  refine ⟨C1 + C3 + 100, k1 + k3, ?_⟩
  intro d O ω σ P s Q hd0 hB hP hQ hS
  have hX1 : (Q + 1) ^ k1 ≤ (Q + 1) ^ (k1 + k3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hX3 : (Q + 1) ^ k3 ≤ (Q + 1) ^ (k1 + k3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hX0 : 1 ≤ (Q + 1) ^ (k1 + k3) := Nat.one_le_pow _ _ (by omega)
  have hM1 := Nat.mul_le_mul_left C1 hX1
  have hM3 := Nat.mul_le_mul_left C3 hX3
  have hexp : (C1 + C3 + 100) * (Q + 1) ^ (k1 + k3) = C1 * (Q + 1) ^ (k1 + k3) +
      C3 * (Q + 1) ^ (k1 + k3) + 100 * (Q + 1) ^ (k1 + k3) := by ring
  rw [hexp, astepC_eq, den_ifN]
  cases hdn : s.done
  · have h0 : ¬ (NE.const 0).eval σ < (nv sDone).eval σ := by
      simp only [NE.eval, nv, hS.done, hdn]; decide
    rw [if_neg h0]
    unfold mainB
    rw [den_seqs_cons]
    generalize hσ' : ({σ with clock := σ.clock + (NE.const 0).len + (nv sDone).len + 2} :
      HState d) = σ'
    have S' : SameSt σ σ' := hσ' ▸ SameSt.clk σ _
    have P' : SamePar σ σ' := hσ' ▸ SamePar.clk σ _
    have hd' : σ'.n sDone = σ.n sDone := by rw [← hσ']
    have hc' : σ'.cursor = σ.cursor := by rw [← hσ']
    have hk' : σ'.clock = σ.clock + 4 := by rw [← hσ']; simp only [NE.len, nv]

    have hAa := agree_den O ω (.setN nFl (.const 0)) σ'
    have ha0 : (den O ω (.setN nFl (.const 0)) σ').n nFl = 0 := by
      simp only [den_setN_n, Function.update_self, NE.eval]
    have hka : (den O ω (.setN nFl (.const 0)) σ').clock = σ'.clock + 2 := by
      simp only [den_setN_clock, NE.len]
    generalize den O ω (.setN nFl (.const 0)) σ' = σa at hAa ha0 hka ⊢
    have Sa := S'.trans (SameSt.of_agree hAa (by decide))
    have Pa := P'.trans (SamePar.of_agree hAa (by decide))
    have hda : σa.n sDone = σ.n sDone := (hAa.n sDone (by decide)).trans hd'
    have hca : σa.cursor = σ.cursor := (hAa.cursor (by decide)).trans hc'
    have SWa : StW σa P s := (StOK.w hS).same Sa hda

    rw [den_seqs_cons]
    have hAb := agree_den O ω flagC σa
    obtain ⟨hf1, hkb⟩ := flag_val O ω σa P s ((Pa.r pEps (by decide)).trans hP.eps) SWa ha0
    generalize den O ω flagC σa = σb at hAb hf1 hkb ⊢
    have Sb := Sa.trans (SameSt.of_agree hAb (by decide))
    have Pb := Pa.trans (SamePar.of_agree hAb (by decide))
    have hdb : σb.n sDone = σ.n sDone := (hAb.n sDone (by decide)).trans hda
    have hcb : σb.cursor = σ.cursor := (hAb.cursor (by decide)).trans hca
    rw [den_seqs_cons, den_seqs_nil, den_ifN]
    by_cases hfl : s.inPh = false ∧ s.upper - s.lower ≤ P.eps
    · rw [if_pos hfl] at hf1
      have h1 : (NE.const 0).eval σb < (nv nFl).eval σb := by
        simp only [NE.eval, nv, hf1]; decide
      rw [if_pos h1]
      have hres : astep P O ω s = {s with done := true} := by
        unfold astep; rw [if_neg (by simp [hdn]), if_pos hfl]
      rw [hres]
      refine ⟨StW.okDone ((StOK.w hS).setDone ((Sb.trans (SameSt.clk σb _)).trans
        (SameSt.of_agree (agree_den O ω _ _) (by decide)))
        (by simp only [den_setN_n, Function.update_self, NE.eval])) rfl, ?_⟩
      simp only [den_setN_clock, NE.len, nv]; omega
    · rw [if_neg hfl] at hf1
      have h1 : ¬ (NE.const 0).eval σb < (nv nFl).eval σb := by
        simp only [NE.eval, nv, hf1]; exact lt_irrefl 0
      rw [if_neg h1, astep_eq P O ω s hdn hfl]
      unfold bodyC
      rw [den_seqs_cons]
      generalize hσb' : ({σb with clock := σb.clock + (NE.const 0).len + (nv nFl).len + 2} :
        HState d) = σb'
      have Sb2 : SameSt σ σb' := hσb' ▸ Sb.trans (SameSt.clk σb _)
      have Pb2 : SamePar σ σb' := hσb' ▸ Pb.trans (SamePar.clk σb _)
      have hdb2 : σb'.n sDone = σ.n sDone := by rw [← hσb', hdb]
      have hcb2 : σb'.cursor = σ.cursor := by rw [← hσb', hcb]
      have hkb2 : σb'.clock = σb.clock + 4 := by rw [← hσb']; simp only [NE.len, nv]
      have hSb' : StOK σb' P s :=
        ((StOK.w hS).same Sb2 hdb2).ok (fun h => hcb2.trans (hS.cursor h))

      obtain ⟨hp1, Pp', hkp⟩ := phC_spec O ω σb' P s hSb'
      rw [den_seqs_cons]
      generalize den O ω phC σb' = σp at hp1 Pp' hkp ⊢
      have Pp := Pb2.trans Pp'
      have hdn1 : (startPhase s).done = false := (startPhase_done s).trans hdn
      generalize startPhase s = s1 at hp1 hdn1 ⊢

      have hAc := agree_den O ω certC σp
      obtain ⟨hc1, hc2, hc3, hc4⟩ := hcert O ω σp s1.n s1.C Q P.a1 P.exA P.etaMW P.K1
        (baseTr hB Pp) (hB.d ▸ hQ.d) (le_trans hp1.nle (hP.T ▸ hQ.T)) hp1.npos (hP.K1 ▸ hQ.K1)
        hp1.n hp1.cuts (lmoTr hP.lmo Pp) ((Pp.r pEtaMW (by decide)).trans hP.etaMW)
        ((Pp.n nK1 (by decide)).trans hP.K1)
      rw [hp1.upper, hp1.lower] at hc1 hc2 hc3
      rw [den_seqs_cons, den_seqs_nil]
      generalize den O ω certC σp = σc at hAc hc1 hc2 hc3 hc4 ⊢
      have Pc := Pp.trans (SamePar.of_agree hAc (by decide))
      have hSc : StOK σc P s1 := ((StOK.w hp1).same (SameSt.of_agree hAc (by decide))
        (hAc.n sDone (by decide))).ok (fun h => (hAc.cursor (by decide)).trans (hp1.cursor h))
      obtain ⟨ht1, ht2⟩ := htail O ω σc P s1 Q
        (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1) hd0 (baseTr hB Pc)
        (apTr hP Pc) (qTr hQ Pc) hSc hdn1 hc1 hc3
      refine ⟨ht1, ?_⟩
      omega
  · have h0 : (NE.const 0).eval σ < (nv sDone).eval σ := by
      simp only [NE.eval, nv, hS.done, hdn]; decide
    rw [if_pos h0, den_skip]
    have hres : astep P O ω s = s := by unfold astep; rw [if_pos hdn]
    rw [hres]
    refine ⟨((StOK.w hS).same (SameSt.clk σ (σ.clock + (NE.const 0).len + (nv sDone).len + 2))
      rfl).okDone hdn, ?_⟩
    simp only [NE.len, nv]; omega

def initTail : List Cmd :=
  [.setA aCc nZ nZ (rv rFz),
   .setR sLower (.sub (rv rFz) (.const 1)),
   .setR sUpper (rv rFz),
   .setN sInPh (.const 0),
   .setR sL0 (.const 0),
   .setR sGap (.const 0),
   .setN sDone (.const 0),
   .setN sN (.const 1),
   .setN sND (nv nd)]

theorem aInitC_eq : aInitC = seqs ([.query rVal,
    .setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR))),
    .loop kA nd (.setA aCg nZ kA (.mul (.div (.const 1) (rv rG)) (.qg kA)))] ++ initTail) := rfl

theorem init_tail (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP) (f0 : ℝ) (g0 : Vec d)
    (hd : σ.n nd = d) (hz : σ.n nZ = 0) (hf : σ.r rFz = f0) (hg : vecOf σ aCg 0 = g0)
    (hbest : vecOf σ aBest 0 = 0) (hcur : σ.cursor = 0) (hT : 1 ≤ P.T) :
    StW (den O ω (seqs initTail) σ) P
      { n := 1, C := Function.update (fun _ => (0, 0)) 0 (g0, f0), lower := f0 - 1, upper := f0,
        best := 0, inPh := false, l0 := 0, gap := 0, done := false, hist := σ.history } ∧
    (den O ω (seqs initTail) σ).cursor = 0 ∧
    (den O ω (seqs initTail) σ).clock ≤ σ.clock + 100 := by
  unfold initTail
  simp only [den_seqs_cons, den_seqs_nil]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp (disch := decide) only [den_setN_n, den_setR_n, den_setA_n, Function.update_of_ne,
      Function.update_self, NE.eval]
  · simp (disch := decide) only [den_setN_n, den_setR_n, den_setA_n, Function.update_of_ne,
      Function.update_self, NE.eval, nv]
    rw [hd, one_mul]
  · intro i hi
    have hi0 : i = 0 := by
      have : i < 1 := hi
      omega
    subst hi0
    simp only [Function.update_self]
    refine ⟨?_, ?_⟩
    · rw [Nat.zero_mul, ← hg]
      apply vecOf_congr
      simp (disch := decide) only [den_setN_arr, den_setR_arr, den_setA_arr, Function.update_of_ne]
    · simp (disch := decide) only [den_setN_arr, den_setR_arr, den_setA_arr, Function.update_self,
        eval_rv, hz, add_zero]
      exact hf
  · simp (disch := decide) only [den_setN_r, den_setR_r, den_setA_r, Function.update_of_ne,
      Function.update_self, RE.eval, eval_rv, hf]
  · simp (disch := decide) only [den_setN_r, den_setR_r, den_setA_r, Function.update_of_ne,
      Function.update_self, eval_rv, hf]
  · simp (disch := decide) only [den_setN_r, den_setR_r, den_setA_r, Function.update_of_ne,
      Function.update_self, RE.eval]
  · simp (disch := decide) only [den_setN_r, den_setR_r, den_setA_r, Function.update_of_ne,
      Function.update_self, RE.eval]
  · rw [← hbest]; rfl
  · simp (disch := decide) only [den_setN_n, den_setR_n, den_setA_n, Function.update_of_ne,
      Function.update_self, NE.eval]
    rfl
  · simp (disch := decide) only [den_setN_n, den_setR_n, den_setA_n, Function.update_of_ne,
      Function.update_self, NE.eval]
    rfl
  · rfl
  · exact le_rfl
  · exact hT
  · exact hcur
  · simp only [den_setN_clock, den_setR_clock, den_setA_clock, NE.len, RE.len, rv, nv]
    omega

theorem aInitC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP)
    (Q : ℕ), Base σ → APok σ P → Qok σ Q → 1 ≤ P.T → σ.history = [] → σ.cursor = 0 →
    (∀ j, σ.qp j = 0) → vecOf σ aBest 0 = 0 →
    StOK (den O ω aInitC σ) P (aInit P O) ∧
    (den O ω aInitC σ).clock ≤ σ.clock + C * (Q + 1) ^ k := by
  refine ⟨200, 1, ?_⟩
  intro d O ω σ P Q hB hP hQ hT hh hc hqp hbest
  have hdQ : d ≤ Q := hB.d ▸ hQ.d
  have hpt : (fun j : Fin d => σ.qp j.val) = 0 := funext fun j => hqp j
  rw [aInitC_eq, den_seqs_append]
  rw [show den O ω (seqs [.query rVal, .setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR))),
      .loop kA nd (.setA aCg nZ kA (.mul (.div (.const 1) (rv rG)) (.qg kA)))]) σ =
    den O ω (.loop kA nd (.setA aCg nZ kA (.mul (.div (.const 1) (rv rG)) (.qg kA))))
      (den O ω (.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR)))) (den O ω (.query rVal) σ))
    from rfl]

  have hq1 : (den O ω (.query rVal) σ).r rVal = (O [] 0).val := by
    rw [den_query_r, Function.update_self, hh, hpt]
  have hq2 : ∀ j (h : j < d), (den O ω (.query rVal) σ).qg j = (O [] 0).grad ⟨j, h⟩ := by
    intro j h; rw [den_query_qg]; simp only [dif_pos h]; rw [hh, hpt]
  have hq3 : (den O ω (.query rVal) σ).history = [⟨0, O [] 0⟩] := by
    rw [den_query_history, hh, hpt]; rfl
  have hA1 := agree_den O ω (.query rVal) σ
  have hk1 : (den O ω (.query rVal) σ).clock = σ.clock + 1 := rfl
  generalize den O ω (.query rVal) σ = σ1 at hq1 hq2 hq3 hA1 hk1 ⊢
  have P1 := SamePar.of_agree hA1 (by decide)

  have hA2 := agree_den O ω (.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR)))) σ1
  have h2v : (den O ω (.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR)))) σ1).r rFz =
      (O [] 0).val / (P.G * P.R) := by
    simp only [den_setR_r, Function.update_self, RE.eval, eval_rv, hq1]
    rw [P1.r rG (by decide), P1.r rR (by decide), hP.G, hP.R]
  have hk2 : (den O ω (.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR)))) σ1).clock =
      σ1.clock + 15 := by
    simp only [den_setR_clock, RE.len, rv]
  generalize den O ω (.setR rFz (.div (rv rVal) (.mul (rv rG) (rv rR)))) σ1 = σ2
    at hA2 h2v hk2 ⊢
  have P2 := P1.trans (SamePar.of_agree hA2 (by decide))
  have hd2 : σ2.n nd = d := (P2.n nd (by decide)).trans hB.d
  have hz2 : σ2.n nZ = 0 := (P2.n nZ (by decide)).trans hB.z

  have hA3 := agree_den O ω (.loop kA nd (.setA aCg nZ kA (.mul (.div (.const 1) (rv rG))
    (.qg kA)))) σ2
  obtain ⟨h3a, h3c⟩ := fill O ω kA nZ aCg (.mul (.div (.const 1) (rv rG)) (.qg kA)) σ2
    (fun j => 1 / P.G * (if h : j < d then (O [] 0).grad ⟨j, h⟩ else 0)) hd2 (by decide) (by
      intro j hj τ hi hA
      simp only [RE.eval, eval_rv, hi, if_pos hj, dif_pos hj]
      rw [hA.r rG (by decide), hA.qg (by decide), hA2.r rG (by decide), hA2.qg (by decide),
        P1.r rG (by decide), hP.G, hq2 j hj])
  rw [hz2] at h3a
  generalize den O ω (.loop kA nd (.setA aCg nZ kA (.mul (.div (.const 1) (rv rG))
    (.qg kA)))) σ2 = σ3 at hA3 h3a h3c ⊢
  have hg3 : vecOf σ3 aCg 0 = (1 / P.G) • (O [] 0).grad := by
    rw [vecOf_of_fill (f := fun j => 1 / P.G * (if h : j < d then (O [] 0).grad ⟨j, h⟩ else 0))
      h3a]
    funext k
    simp only [dif_pos k.2, Pi.smul_apply, smul_eq_mul]
  have P3 := P2.trans (SamePar.of_agree hA3 (by decide))
  obtain ⟨ht1, ht2, ht3⟩ := init_tail O ω σ3 P ((O [] 0).val / (P.G * P.R))
    ((1 / P.G) • (O [] 0).grad) ((P3.n nd (by decide)).trans hB.d)
    ((P3.n nZ (by decide)).trans hB.z) ((hA3.r rFz (by decide)).trans h2v) hg3
    (by rw [vecOf_congr (hA3.arr aBest (by decide)), vecOf_congr (hA2.arr aBest (by decide)),
      vecOf_congr (hA1.arr aBest (by decide))]; exact hbest)
    ((hA3.cursor (by decide)).trans ((hA2.cursor (by decide)).trans
      ((hA1.cursor (by decide)).trans hc))) hT
  rw [hA3.hist (by decide), hA2.hist (by decide), hq3] at ht1
  refine ⟨ht1.ok (fun _ => by rw [ht2]; simp), ?_⟩
  refine le_trans ht3 ?_
  simp only [RE.len, rv] at h3c
  rw [pow_one]
  omega

end NSI.STEP

namespace NSI

theorem astepC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP)
    (s : AState d) (Q : ℕ), 0 < d → Base σ → APok σ P → Qok σ Q → StOK σ P s →
    StOK (den O ω astepC σ) P (astep P O ω s) ∧
    (den O ω astepC σ).clock ≤ σ.clock + C * (Q + 1) ^ k :=
  STEP.astepC_spec_pf

theorem aInitC_spec_pf : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP)
    (Q : ℕ), Base σ → APok σ P → Qok σ Q → 1 ≤ P.T → σ.history = [] → σ.cursor = 0 →
    (∀ j, σ.qp j = 0) → vecOf σ aBest 0 = 0 →
    StOK (den O ω aInitC σ) P (aInit P O) ∧
    (den O ω aInitC σ).clock ≤ σ.clock + C * (Q + 1) ^ k :=
  STEP.aInitC_spec_pf

end NSI
end


