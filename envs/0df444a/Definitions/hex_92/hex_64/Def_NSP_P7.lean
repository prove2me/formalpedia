-- Prove2me | Definitions.hex_92.hex_64.Def_NSP_P7
-- name    : NSP_P7
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:46:30.658312+00:00
-- url     : https://prove2.me/theorems/92646672-0215-5d21-b0c5-d6f5d9434de4
-- title:
--   NSP program unit 7: main program specification
-- statement:
--   Support library for the Nondual Stable Movement mission (program side, unit 7). It assembles the verified routines into one fixed real-RAM program and proves its specification: for all inputs the run halts within a fuel bound polynomial in d + T + log(1/delta), never faults, has its operation count bounded by C_p (d+1+T+log(1/delta))^{k_p}, outputs 0 without queries when G R = 0, and otherwise reproduces exactly the oracle history and output R times best of the abstract algorithm.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_27.hex_59.Def_NSP_P2
import Definitions.hex_cf.hex_85.Def_NSP_P5
import Definitions.hex_5a.hex_ba.Def_NSP_P6

section
open NondualStable.Optimization

namespace NSI

def Cmd.wfb : Cmd → Bool
  | .setR _ e => decide (RE.depth e ≤ 60)
  | .setA _ _ _ e => decide (RE.depth e ≤ 60)
  | .setQP _ e => decide (RE.depth e ≤ 60)
  | .setN _ e => decide (NE.depth e ≤ 28)
  | .ceilN _ e => decide (RE.depth e ≤ 60)
  | .seq c₁ c₂ => Cmd.wfb c₁ && Cmd.wfb c₂
  | .ifR e₁ e₂ c₁ c₂ =>
      decide (RE.depth e₁ ≤ 60) && decide (RE.depth e₂ ≤ 60) && Cmd.wfb c₁ && Cmd.wfb c₂
  | .ifN e₁ e₂ c₁ c₂ =>
      decide (NE.depth e₁ ≤ 28) && decide (NE.depth e₂ ≤ 28) && Cmd.wfb c₁ && Cmd.wfb c₂
  | .loop i n body => decide (i ≠ n) && !(Cmd.wN i body) && !(Cmd.wN n body) && Cmd.wfb body
  | _ => true

theorem Cmd.wf_of_wfb (c : Cmd) (h : c.wfb = true) : c.WF := by
  induction c with
  | skip => trivial
  | setR x e => simpa [Cmd.wfb, Cmd.WF] using h
  | setN i e => simpa [Cmd.wfb, Cmd.WF] using h
  | setA A i j e => simpa [Cmd.wfb, Cmd.WF] using h
  | setQP i e => simpa [Cmd.wfb, Cmd.WF] using h
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [Cmd.wfb, Bool.and_eq_true] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ifR e₁ e₂ c₁ c₂ ih₁ ih₂ =>
    simp only [Cmd.wfb, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, ih₁ h.1.2, ih₂ h.2⟩
  | ifN e₁ e₂ c₁ c₂ ih₁ ih₂ =>
    simp only [Cmd.wfb, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, ih₁ h.1.2, ih₂ h.2⟩
  | loop i n body ih =>
    simp only [Cmd.wfb, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, ih h.2⟩
  | gauss x => trivial
  | query x => trivial
  | ceilN i e => simpa [Cmd.wfb, Cmd.WF] using h

theorem mainC_wf (c : Consts) : (mainC c).WF := by
  apply Cmd.wf_of_wfb
  obtain ⟨pr, qr, q2, D0, cE, kSG⟩ := c
  cases q2 <;> rfl

variable {d : ℕ}

def frR (c : Cmd) (l : List (Fin NR)) : Bool := l.all fun x => !c.wR x
def frN (c : Cmd) (l : List (Fin NN)) : Bool := l.all fun x => !c.wN x

theorem frR_spec {c : Cmd} {l : List (Fin NR)} (h : frR c l = true) {x : Fin NR} (hx : x ∈ l) :
    c.wR x = false := by
  simp only [frR, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact h x hx

theorem frN_spec {c : Cmd} {l : List (Fin NN)} (h : frN c l = true) {x : Fin NN} (hx : x ∈ l) :
    c.wN x = false := by
  simp only [frN, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact h x hx

def apR : List (Fin NR) :=
  [pR1, pRb, pMu, pEta, pRho, pM, pStep, pSig, pThr, pEps, pEtaMW, pTheta, rG, rR]
def apN : List (Fin NN) :=
  [nNa, nD, nNaMD, nNb, nNbMD, nTDMnb, nLp1, nL, nOne, nLm1, nTwo, nK2, nA1, nT, nK1, nNs, nNsD,
    nMaxit, nd, nZ]

def apFix (c : Cmd) : Bool := frR c apR && frN c apN

theorem ExpR.tr {σ τ : HState d} {p q : Fin NN} {e : ℝ} (h : ExpR σ p q e)
    (hp : τ.n p = σ.n p) (hq : τ.n q = σ.n q) : ExpR τ p q e :=
  ⟨by rw [hq]; exact h.pos, by rw [hp, hq]; exact h.eq⟩

theorem APok.tr {c : Cmd} {σ τ : HState d} {P : AP} (hA : Agree c σ τ) (hf : apFix c = true)
    (h : APok σ P) : APok τ P ∧ Base τ = Base σ ∧ (∀ Q, Qok σ Q → Qok τ Q) := by
  simp only [apFix, Bool.and_eq_true] at hf
  have hr : ∀ x ∈ apR, τ.r x = σ.r x := fun x hx => hA.r x (frR_spec hf.1 hx)
  have hn : ∀ x ∈ apN, τ.n x = σ.n x := fun x hx => hA.n x (frN_spec hf.2 hx)
  have r := fun x (hx : x ∈ apR) => hr x hx
  have n := fun x (hx : x ∈ apN) => hn x hx
  have hsp := h.sp
  have hl := h.lmo
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | exact hsp.a.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.ai.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.am1.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.b.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.bi.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.bm1.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.b2m.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.s.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.si.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.sm1.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.s2m.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.one.tr (n _ (by decide)) (n _ (by decide))
    | exact hsp.half.tr (n _ (by decide)) (n _ (by decide))
    | skip
  · rw [r _ (by decide)]; exact hsp.R1
  · rw [r _ (by decide)]; exact hsp.Rb
  · rw [r _ (by decide)]; exact hsp.mu
  · rw [r _ (by decide)]; exact hsp.eta
  · rw [r _ (by decide)]; exact hsp.rho
  · rw [r _ (by decide)]; exact hsp.M
  · rw [r _ (by decide)]; exact hsp.step
  · rw [r _ (by decide)]; exact hsp.sig
  · rw [r _ (by decide)]; exact hsp.thr
  · rw [n _ (by decide)]; exact hsp.K
  · rw [n _ (by decide)]; exact hl.flag
  · exact fun h1 => (hl.e1 h1).tr (n _ (by decide)) (n _ (by decide))
  · exact fun h1 => (hl.e2 h1).tr (n _ (by decide)) (n _ (by decide))
  · exact fun h1 => (hl.e3 h1).tr (n _ (by decide)) (n _ (by decide))
  · rw [r _ (by decide)]; exact h.eps
  · rw [r _ (by decide)]; exact h.etaMW
  · rw [r _ (by decide)]; exact h.theta
  · rw [r _ (by decide)]; exact h.G
  · rw [r _ (by decide)]; exact h.R
  · rw [n _ (by decide)]; exact h.T
  · rw [n _ (by decide)]; exact h.K1
  · rw [n _ (by decide)]; exact h.Ns
  · rw [n _ (by decide)]; exact h.NsD
  · rw [n _ (by decide)]; exact h.maxit
  · have h1 := n nd (by decide); have h2 := n nZ (by decide)
    apply propext
    constructor
    · intro hb; exact ⟨h1 ▸ hb.d, h2 ▸ hb.z⟩
    · intro hb; exact ⟨h1.trans hb.d, h2.trans hb.z⟩
  · intro Q hq
    exact ⟨(n nd (by decide)).trans_le hq.d, (n nT (by decide)).trans_le hq.T,
      (n nNs (by decide)).trans_le hq.Ns, (n nNsD (by decide)).trans_le hq.NsD,
      (n nK1 (by decide)).trans_le hq.K1, (n nK2 (by decide)).trans_le hq.K2,
      (n nMaxit (by decide)).trans_le hq.maxit⟩

def stR : List (Fin NR) := [sLower, sUpper, sL0, sGap]
def stN : List (Fin NN) := [sN, sND, sInPh, sDone]

def stFix (c : Cmd) : Bool :=
  frR c stR && frN c stN && !(c.wA aCg) && !(c.wA aCc) && !(c.wA aBest) && !c.hasQuery &&
    !c.hasGauss

theorem StOK.tr {c : Cmd} {σ τ : HState d} {P : AP} {s : AState d} (hA : Agree c σ τ)
    (hf : stFix c = true) (h : StOK σ P s) : StOK τ P s := by
  simp only [stFix, Bool.and_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hf
  have r := fun x (hx : x ∈ stR) => hA.r x (frR_spec h1 hx)
  have n := fun x (hx : x ∈ stN) => hA.n x (frN_spec h2 hx)
  have hcg := hA.arr aCg h3
  have hcc := hA.arr aCc h4
  have hb := hA.arr aBest h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.npos, h.nle⟩
  · rw [n _ (by decide)]; exact h.n
  · rw [n _ (by decide)]; exact h.nd
  · intro i hi
    have := h.cuts i hi
    refine ⟨?_, ?_⟩
    · rw [← this.1]; funext k; simp [vecOf, hcg]
    · rw [← this.2, hcc]
  · rw [r _ (by decide)]; exact h.lower
  · rw [r _ (by decide)]; exact h.upper
  · rw [r _ (by decide)]; exact h.l0
  · rw [r _ (by decide)]; exact h.gap
  · rw [← h.best]; funext k; simp [vecOf, hb]
  · rw [n _ (by decide)]; exact h.inPh
  · rw [n _ (by decide)]; exact h.done
  · rw [hA.hist h6]; exact h.hist
  · intro hd; rw [hA.cursor h7]; exact h.cursor hd

theorem agree_updN (σ : HState d) (i : Fin NN) (v k : ℕ) (hk : σ.clock ≤ k) :
    Agree (.setN i (.const 0)) σ {σ with n := Function.update σ.n i v, clock := k} := by
  refine ⟨fun _ _ => rfl, fun j hj => ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, hk⟩
  have : j ≠ i := by intro h; subst h; simp [Cmd.wN] at hj
  simp [Function.update_of_ne this]

end NSI
end

section
open NondualStable.Optimization

namespace NSI

noncomputable def Qof (c : Consts) (d T : ℕ) (δ : ℝ) : ℕ :=
  d + T + (mkNat c d T δ).Ns + (mkNat c d T δ).Ns * d + (mkNat c d T δ).K1 + (mkNat c d T δ).K2 +
    (mkNat c d T δ).maxit

noncomputable def Xof (c : Consts) (d T : ℕ) (δ : ℝ) : ℕ := d + T + (mkNat c d T δ).LD + 1

theorem ceil_log_le (n : ℕ) (hn : 0 < n) : ⌈Real.log (n : ℝ)⌉₊ ≤ n := by
  apply Nat.ceil_le.mpr
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
  linarith

theorem LT_le (c : Consts) (d T : ℕ) (δ : ℝ) (hT : 1 ≤ T) : (mkNat c d T δ).LT ≤ 2 * T := by
  have : (mkNat c d T δ).LT = ⌈Real.log ((2 * T : ℕ) : ℝ)⌉₊ := by
    simp [mkNat]
  rw [this]; exact ceil_log_le _ (by omega)

theorem pow_le_pow_of_le' {X a b : ℕ} (hX : 1 ≤ X) (h : a ≤ b) : X ^ a ≤ X ^ b :=
  Nat.pow_le_pow_right hX h

theorem poly_core (X d T LD LT D0 kSG : ℕ) (hX : d + T + LD + 1 = X) (hLT : LT ≤ 2 * T) :
    d + T + 2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 2 ^ 20 * d * T ^ 2 * (T + LD + 2) * d +
      (128 * (T + 2) * T) ^ 2 +
      (16 * (T + 1) * (d + 1) * (LD + 1) * (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) * (D0 + 1)) ^ kSG +
      (T + 8 * LT + 10) + 1 ≤
    (2 ^ 23 + 40 + (2 ^ 26 * (D0 + 1)) ^ kSG) * X ^ (7 * kSG + 5) := by
  have hX1 : 1 ≤ X := by omega
  have hd : d ≤ X := by omega
  have hT : T ≤ X := by omega
  have hL : LD + 1 ≤ X := by omega
  have h2 : T + LD + 2 ≤ 2 * X := by omega
  have hT2 : T + 2 ≤ 2 * X := by omega
  have hT1 : T + 1 ≤ X := by omega
  have hd1 : d + 1 ≤ X := by omega
  have hNs : 2 ^ 20 * d * T ^ 2 * (T + LD + 2) ≤ 2 ^ 21 * X ^ 4 := by
    calc 2 ^ 20 * d * T ^ 2 * (T + LD + 2) ≤ 2 ^ 20 * X * X ^ 2 * (2 * X) := by gcongr
      _ = 2 ^ 21 * X ^ 4 := by ring
  have hNsd : 2 ^ 20 * d * T ^ 2 * (T + LD + 2) * d ≤ 2 ^ 21 * X ^ 5 := by
    calc 2 ^ 20 * d * T ^ 2 * (T + LD + 2) * d ≤ 2 ^ 21 * X ^ 4 * X := by gcongr
      _ = 2 ^ 21 * X ^ 5 := by ring
  have hK1 : (128 * (T + 2) * T) ^ 2 ≤ 2 ^ 16 * X ^ 4 := by
    calc (128 * (T + 2) * T) ^ 2 ≤ (128 * (2 * X) * X) ^ 2 := by gcongr
      _ = 2 ^ 16 * X ^ 4 := by ring
  have hX4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX1
  have hBIG : 16 * (T + 1) * (d + 1) * (LD + 1) * (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) * (D0 + 1) ≤
      2 ^ 26 * (D0 + 1) * X ^ 7 := by
    calc 16 * (T + 1) * (d + 1) * (LD + 1) * (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) * (D0 + 1) ≤
        16 * X * X * X * (2 ^ 21 * X ^ 4 + X ^ 4) * (D0 + 1) := by gcongr
      _ ≤ 16 * X * X * X * (2 ^ 22 * X ^ 4) * (D0 + 1) := by gcongr; omega
      _ = 2 ^ 26 * (D0 + 1) * X ^ 7 := by ring
  have hK2 : (16 * (T + 1) * (d + 1) * (LD + 1) * (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) * (D0 + 1)) ^ kSG
      ≤ (2 ^ 26 * (D0 + 1)) ^ kSG * X ^ (7 * kSG) := by
    calc _ ≤ (2 ^ 26 * (D0 + 1) * X ^ 7) ^ kSG := Nat.pow_le_pow_left hBIG _
      _ = (2 ^ 26 * (D0 + 1)) ^ kSG * X ^ (7 * kSG) := by rw [mul_pow, ← pow_mul]
  have hmax : T + 8 * LT + 10 ≤ 27 * X := by omega
  have e1 : X ≤ X ^ (7 * kSG + 5) := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ _ := pow_le_pow_of_le' hX1 (by omega)
  have e4 : X ^ 4 ≤ X ^ (7 * kSG + 5) := pow_le_pow_of_le' hX1 (by omega)
  have e5 : X ^ 5 ≤ X ^ (7 * kSG + 5) := pow_le_pow_of_le' hX1 (by omega)
  have e7 : X ^ (7 * kSG) ≤ X ^ (7 * kSG + 5) := pow_le_pow_of_le' hX1 (by omega)
  have e0 : 1 ≤ X ^ (7 * kSG + 5) := Nat.one_le_pow _ _ hX1
  set Y := X ^ (7 * kSG + 5)
  set B := (2 ^ 26 * (D0 + 1)) ^ kSG
  have : B * X ^ (7 * kSG) ≤ B * Y := Nat.mul_le_mul_left _ e7
  nlinarith

theorem Qof_poly (c : Consts) : ∃ A m : ℕ, ∀ (d T : ℕ) (δ : ℝ), 1 ≤ T →
    Qof c d T δ + 1 ≤ A * Xof c d T δ ^ m := by
  refine ⟨2 ^ 23 + 40 + (2 ^ 26 * (c.D0 + 1)) ^ c.kSG, 7 * c.kSG + 5, fun d T δ hT => ?_⟩
  have h := poly_core (Xof c d T δ) d T (mkNat c d T δ).LD (mkNat c d T δ).LT c.D0 c.kSG rfl
    (LT_le c d T δ hT)
  refine le_trans (le_of_eq ?_) h
  simp only [Qof, mkNat]

theorem Xof_le (c : Consts) (d T : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (Xof c d T δ : ℝ) ≤ 2 * ((d : ℝ) + 1 + T + Real.log (1 / δ)) := by
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hLD : ((mkNat c d T δ).LD : ℝ) < Real.log (1 / δ) + 1 := by
    simp only [mkNat]; exact Nat.ceil_lt_add_one hl
  simp only [Xof]; push_cast
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  linarith

end NSI
end

section
open NondualStable.Optimization

namespace NSI

variable {d : ℕ}

theorem mkAP_T (c : Consts) (d T : ℕ) (G R δ : ℝ) : (mkAP c d T G R δ).T = T := rfl
theorem mkAP_Ns (c : Consts) (d T : ℕ) (G R δ : ℝ) : (mkAP c d T G R δ).Ns = (mkNat c d T δ).Ns := rfl
theorem mkAP_K1 (c : Consts) (d T : ℕ) (G R δ : ℝ) : (mkAP c d T G R δ).K1 = (mkNat c d T δ).K1 := rfl
theorem mkAP_K2 (c : Consts) (d T : ℕ) (G R δ : ℝ) : (mkAP c d T G R δ).sp.K = (mkNat c d T δ).K2 := rfl
theorem mkAP_maxit (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).maxit = (mkNat c d T δ).maxit := rfl

theorem paramsC_fr (c : Consts) :
    (paramsC c).hasQuery = false ∧ (paramsC c).hasGauss = false ∧ (paramsC c).wQP = false ∧
    (paramsC c).wA aBest = false ∧ (paramsC c).wN nd = false ∧ (paramsC c).wN nZ = false := by
  obtain ⟨pr, qr, q2, D0, cE, kSG⟩ := c
  cases q2 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem den_setQP_lt (O : Oracle d) (ω : Tape) (σ : HState d) (i : Fin NN) (e : RE)
    (h : σ.n i < d) :
    (den O ω (.setQP i e) σ).qp = Function.update σ.qp (σ.n i) (e.eval σ) ∧
    (den O ω (.setQP i e) σ).clock = σ.clock + e.len + 3 := by
  simp [den, h]

section hinit
variable (T : ℕ) (G R ε δ : ℝ)
theorem hInit_rG : (hInit d T G R ε δ).r rG = G := rfl
theorem hInit_rR : (hInit d T G R ε δ).r rR = R := rfl
theorem hInit_rDelta : (hInit d T G R ε δ).r rDelta = δ := rfl
theorem hInit_nd : (hInit d T G R ε δ).n nd = d := rfl
theorem hInit_nT : (hInit d T G R ε δ).n nT = T := rfl
theorem hInit_nZ : (hInit d T G R ε δ).n nZ = 0 := rfl
theorem hInit_clock : (hInit d T G R ε δ).clock = 0 := rfl
end hinit

noncomputable def clockB (c : Consts) (Cpar kpar Ci ki Ca ka d T : ℕ) (δ : ℝ) : ℕ :=
  12 + 20 * d + Cpar * Xof c d T δ ^ kpar + Ci * (Qof c d T δ + 1) ^ ki +
    (mkNat c d T δ).maxit * (Ca * (Qof c d T δ + 1) ^ ka + 3)

theorem final_loop (O : Oracle d) (ω : Tape) (σ : HState d) (hd : σ.n nd = d) (hz : σ.n nZ = 0) :
    (∀ j : Fin d, (den O ω (.loop kF nd (.setQP kF (.mul (rv rR) (av aBest nZ kF)))) σ).qp j =
        σ.r rR * σ.arr aBest j) ∧
    (den O ω (.loop kF nd (.setQP kF (.mul (rv rR) (av aBest nZ kF)))) σ).history = σ.history ∧
    (den O ω (.loop kF nd (.setQP kF (.mul (rv rR) (av aBest nZ kF)))) σ).clock ≤
      σ.clock + 2 + 20 * d := by
  obtain ⟨τ, ⟨hI, hc⟩, -, hA, hden⟩ := loop_rule O ω kF nd
    (.setQP kF (.mul (rv rR) (av aBest nZ kF))) σ
    (fun j τ => (∀ m < j, τ.qp m = σ.r rR * σ.arr aBest m) ∧ τ.clock ≤ σ.clock + 1 + 20 * j)
    (by decide) ⟨fun m hm => absurd hm (Nat.not_lt_zero _), by simp [loopInit]⟩ (by
      intro j hj τ ⟨h1, h2⟩ hi hA
      have hr : τ.r rR = σ.r rR := hA.r rR (by decide)
      have ha : τ.arr aBest = σ.arr aBest := hA.arr aBest (by decide)
      have hz' : τ.n nZ = σ.n nZ := hA.n nZ (by decide)
      have hlt : ({τ with clock := τ.clock + 1} : HState d).n kF < d := by
        show τ.n kF < d; rw [hi]; rw [hd] at hj; exact hj
      obtain ⟨hq, hcl⟩ := den_setQP_lt O ω {τ with clock := τ.clock + 1} kF _ hlt
      refine ⟨fun m hm => ?_, ?_⟩
      · simp only [loopStep]
        rw [hq]
        show Function.update τ.qp (τ.n kF) _ m = _
        rw [hi]
        by_cases hmj : m = j
        · subst hmj
          rw [Function.update_self]
          simp only [RE.eval, eval_rv, eval_av, hr, ha, hz', hz, hi, zero_add]
        · rw [Function.update_of_ne hmj]; exact h1 m (by omega)
      · simp only [loopStep]; rw [hcl]
        simp only [RE.len, rv, av]; omega)
  rw [hden]
  refine ⟨fun j => hI j.val (by rw [hd]; exact j.isLt), ?_, ?_⟩
  · exact hA.hist (by decide)
  · show τ.clock + 1 ≤ _; rw [hd] at hc; omega

theorem main_sem (c : Consts) (Cpar kpar Ci ki Ca ka : ℕ)
    (hpar : ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (T : ℕ) (G R δ : ℝ),
      0 < d → 2 ≤ T → 0 < δ → δ < 1 →
      σ.n nd = d → σ.n nT = T → σ.n nZ = 0 → σ.r rG = G → σ.r rR = R → σ.r rDelta = δ →
      APok (den O ω (paramsC c) σ) (mkAP c d T G R δ) ∧
      (den O ω (paramsC c) σ).clock ≤ σ.clock + Cpar * (d + T + (mkNat c d T δ).LD + 1) ^ kpar)
    (hi : ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP) (Q : ℕ),
      Base σ → APok σ P → Qok σ Q → 1 ≤ P.T → σ.history = [] → σ.cursor = 0 →
      (∀ j, σ.qp j = 0) → vecOf σ aBest 0 = 0 →
      StOK (den O ω aInitC σ) P (aInit P O) ∧
      (den O ω aInitC σ).clock ≤ σ.clock + Ci * (Q + 1) ^ ki)
    (ha : ∀ {d : ℕ} (O : Oracle d) (ω : Tape) (σ : HState d) (P : AP) (s : AState d) (Q : ℕ),
      0 < d → Base σ → APok σ P → Qok σ Q → StOK σ P s →
      StOK (den O ω astepC σ) P (astep P O ω s) ∧
      (den O ω astepC σ).clock ≤ σ.clock + Ca * (Q + 1) ^ ka)
    (O : Oracle d) (ω : Tape) (T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) (hG : 0 < G)
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (den O ω (mainC c) (hInit d T G R 0 δ)).history = (aFinal c d T G R δ O ω).hist ∧
    (fun j : Fin d => (den O ω (mainC c) (hInit d T G R 0 δ)).qp j) =
      R • (aFinal c d T G R δ O ω).best ∧
    (den O ω (mainC c) (hInit d T G R 0 δ)).clock ≤ clockB c Cpar kpar Ci ki Ca ka d T δ := by
  set σ0 := hInit d T G R 0 δ with hσ0
  set P := mkAP c d T G R δ with hP
  set Q := Qof c d T δ with hQ
  have hGR : (RE.const 0).eval σ0 < (RE.mul (rv rG) (rv rR)).eval σ0 := by
    simp only [RE.eval, eval_rv, σ0, hInit_rG, hInit_rR]; positivity
  set σ0' : HState d := {σ0 with clock := σ0.clock + (RE.const 0).len + (RE.mul (rv rG) (rv rR)).len + 2}
  have hm : den O ω (mainC c) σ0 = den O ω (seqs [paramsC c, aInitC, .loop nIt nMaxit astepC,
      .loop kF nd (.setQP kF (.mul (rv rR) (av aBest nZ kF)))]) σ0' := by
    rw [mainC, den_ifR, if_pos hGR]
  rw [hm, den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_cons, den_seqs_nil]

  have h0d : σ0'.n nd = d := hInit_nd (d := d) T G R 0 δ
  have h0T : σ0'.n nT = T := hInit_nT (d := d) T G R 0 δ
  have h0z : σ0'.n nZ = 0 := hInit_nZ (d := d) T G R 0 δ
  obtain ⟨hAP1, hc1⟩ := hpar O ω σ0' T G R δ hd hT hδ hδ1 h0d h0T h0z
    (hInit_rG (d := d) T G R 0 δ) (hInit_rR (d := d) T G R 0 δ) (hInit_rDelta (d := d) T G R 0 δ)
  set σ1 := den O ω (paramsC c) σ0'
  have hA1 := agree_den O ω (paramsC c) σ0'
  obtain ⟨fq, fg, fqp, fb, fnd, fnz⟩ := paramsC_fr c
  have hB1 : Base σ1 := ⟨(hA1.n nd fnd).trans h0d, (hA1.n nZ fnz).trans h0z⟩
  have hQ1 : Qok σ1 Q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hB1.d]; simp only [Q, Qof]; omega
    · rw [hAP1.T, mkAP_T]; simp only [Q, Qof]; omega
    · rw [hAP1.Ns, mkAP_Ns]; simp only [Q, Qof]; omega
    · rw [hAP1.NsD, mkAP_Ns]; simp only [Q, Qof]; omega
    · rw [hAP1.K1, mkAP_K1]; simp only [Q, Qof]; omega
    · rw [hAP1.sp.K, mkAP_K2]; simp only [Q, Qof]; omega
    · rw [hAP1.maxit, mkAP_maxit]; simp only [Q, Qof]; omega

  obtain ⟨hS2, hc2⟩ := hi O ω σ1 P Q hB1 hAP1 hQ1 (by rw [mkAP_T]; omega)
    (by rw [hA1.hist fq]; rfl) (by rw [hA1.cursor fg]; rfl)
    (by intro j; rw [hA1.qp fqp]; rfl)
    (by funext k; show σ1.arr aBest (0 + k.val) = 0; rw [hA1.arr aBest fb]; rfl)
  set σ2 := den O ω aInitC σ1
  obtain ⟨hAP2, hB2e, hQ2f⟩ := APok.tr (agree_den O ω aInitC σ1) (by decide) hAP1
  have hQ2 := hQ2f Q hQ1
  have hB2 : Base σ2 := hB2e ▸ hB1

  set B := Ca * (Q + 1) ^ ka + 3
  obtain ⟨τ, ⟨hSτ, hAPτ, hBτ, hQτ, hcτ⟩, -, -, hden⟩ := loop_rule O ω nIt nMaxit astepC σ2
    (fun j τ => StOK τ P (aRun P O ω j) ∧ APok τ P ∧ Base τ ∧ Qok τ Q ∧
      τ.clock ≤ σ2.clock + 1 + j * B)
    (by decide) (by
      have hag := agree_updN σ2 nIt 0 (σ2.clock + 1) (by omega)
      obtain ⟨h1, h2, h3⟩ := APok.tr hag (by decide) hAP2
      exact ⟨StOK.tr hag (by decide) hS2, h1, h2 ▸ hB2, h3 Q hQ2, by simp [loopInit]⟩) (by
      intro j hj τ ⟨hS, hAP, hB, hQτ, hc⟩ _ _
      have hag0 := Agree.clockSet Cmd.skip τ (τ.clock + 1) (by omega)
      obtain ⟨k1, k2, k3⟩ := APok.tr hag0 (by decide) hAP
      have kS := StOK.tr hag0 (by decide) hS
      obtain ⟨hS', hc'⟩ := ha O ω {τ with clock := τ.clock + 1} P (aRun P O ω j) Q hd (k2 ▸ hB) k1
        (k3 Q hQτ) kS
      set τ' := den O ω astepC {τ with clock := τ.clock + 1}
      obtain ⟨h1, h2, h3⟩ := APok.tr (agree_den O ω astepC {τ with clock := τ.clock + 1})
        (by decide) k1
      have hag := agree_updN τ' nIt (τ'.n nIt + 1) (τ'.clock + 2) (by omega)
      obtain ⟨g1, g2, g3⟩ := APok.tr hag (by decide) h1
      refine ⟨?_, g1, g2 ▸ h2 ▸ k2 ▸ hB, g3 Q (h3 Q (k3 Q hQτ)), ?_⟩
      · have : aRun P O ω (j + 1) = astep P O ω (aRun P O ω j) := by
          simp only [aRun]; rw [Function.iterate_succ_apply']
        rw [this]; exact StOK.tr hag (by decide) hS'
      · show τ'.clock + 2 ≤ _
        have hc'' : τ'.clock ≤ τ.clock + 1 + Ca * (Q + 1) ^ ka := hc'
        have hBd : B = Ca * (Q + 1) ^ ka + 3 := rfl
        rw [add_mul, one_mul]
        omega)
  rw [hden]
  set σ3 : HState d := {τ with clock := τ.clock + 1}
  have hmx : σ2.n nMaxit = P.maxit := hAP2.maxit
  have hS3 : StOK σ3 P (aFinal c d T G R δ O ω) := by
    have : aFinal c d T G R δ O ω = aRun P O ω (σ2.n nMaxit) := by rw [hmx]; rfl
    rw [this]; exact StOK.tr (Agree.clockSet Cmd.skip τ _ (by omega)) (by decide) hSτ
  obtain ⟨hq4, hh4, hc4⟩ := final_loop O ω σ3 hBτ.d hBτ.z
  refine ⟨?_, ?_, ?_⟩
  · rw [hh4]; exact hS3.hist
  · funext j
    rw [hq4 j]
    have hb := congrFun hS3.best j
    simp only [vecOf_apply, zero_add] at hb
    rw [hb, show σ3.r rR = R from hAPτ.R]
    rfl
  · have hcl0 : σ0'.clock = 8 := by simp [σ0', σ0, hInit_clock, RE.len, rv]
    have e1 : σ3.clock ≤ σ2.clock + 2 + P.maxit * B := by
      show τ.clock + 1 ≤ _; rw [hmx] at hcτ; omega
    have e2 := hc2
    have e3 := hc1
    simp only [clockB, Xof]
    rw [mkAP_maxit] at e1
    rw [hcl0] at e3
    simp only [B, Q] at e1 e2
    omega

theorem main_sem0 (c : Consts) (O : Oracle d) (ω : Tape) (T : ℕ) (G R δ : ℝ) (hGR : G * R ≤ 0) :
    (den O ω (mainC c) (hInit d T G R 0 δ)).history = [] ∧
    (fun j : Fin d => (den O ω (mainC c) (hInit d T G R 0 δ)).qp j) = 0 ∧
    (den O ω (mainC c) (hInit d T G R 0 δ)).clock = 8 := by
  have h : ¬ ((RE.const 0).eval (hInit d T G R 0 δ) <
      (RE.mul (rv rG) (rv rR)).eval (hInit d T G R 0 δ)) := by
    simp only [RE.eval, eval_rv, hInit_rG, hInit_rR]; linarith
  rw [mainC, den_ifR, if_neg h]
  refine ⟨rfl, rfl, ?_⟩
  simp [hInit_clock, RE.len, rv]

end NSI
end

section
open NondualStable.Optimization

namespace NSI

theorem clock_poly_core (X Q mx d Cpar kpar Ci ki Ca ka A m : ℕ) (hX : 1 ≤ X) (hd : d ≤ X)
    (hmx : mx ≤ Q) (hQ : Q + 1 ≤ A * X ^ m) :
    12 + 20 * d + Cpar * X ^ kpar + Ci * (Q + 1) ^ ki + mx * (Ca * (Q + 1) ^ ka + 3) + 8 ≤
      (40 + Cpar + Ci * A ^ ki + (Ca + 3) * A ^ (ka + 1)) *
        X ^ (1 + kpar + m * ki + m * (ka + 1)) := by
  set M := 1 + kpar + m * ki + m * (ka + 1)
  have p1 : X ≤ X ^ M := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ M := Nat.pow_le_pow_right hX (by omega)
  have p2 : X ^ kpar ≤ X ^ M := Nat.pow_le_pow_right hX (by omega)
  have p3 : (Q + 1) ^ ki ≤ A ^ ki * X ^ M := by
    calc (Q + 1) ^ ki ≤ (A * X ^ m) ^ ki := Nat.pow_le_pow_left hQ _
      _ = A ^ ki * X ^ (m * ki) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ ki * X ^ M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by omega))
  have p4 : mx * (Ca * (Q + 1) ^ ka + 3) ≤ (Ca + 3) * A ^ (ka + 1) * X ^ M := by
    have h1 : 1 ≤ (Q + 1) ^ ka := Nat.one_le_pow _ _ (by omega)
    calc mx * (Ca * (Q + 1) ^ ka + 3) ≤ (Q + 1) * ((Ca + 3) * (Q + 1) ^ ka) := by
          apply Nat.mul_le_mul (by omega); nlinarith
      _ = (Ca + 3) * (Q + 1) ^ (ka + 1) := by ring
      _ ≤ (Ca + 3) * (A * X ^ m) ^ (ka + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ _)
      _ = (Ca + 3) * A ^ (ka + 1) * X ^ (m * (ka + 1)) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (Ca + 3) * A ^ (ka + 1) * X ^ M :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by omega))
  have p5 : Cpar * X ^ kpar ≤ Cpar * X ^ M := Nat.mul_le_mul_left _ p2
  have p6 : Ci * (Q + 1) ^ ki ≤ Ci * A ^ ki * X ^ M := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ p3
  nlinarith

theorem prog_spec (c : Consts) (hc : c.WF) :
    ∃ P : Program, ∃ Cp : ℝ, ∃ kp : ℕ, 0 < Cp ∧
    ∀ (d T : ℕ) (G R δ : ℝ), 0 < d → 2 ≤ T → 0 ≤ G → 0 ≤ R → 0 < δ → δ < 1 →
      ∃ fuel : ℕ, (fuel : ℝ) ≤ Cp * ((d : ℝ) + 1 + T + Real.log (1 / δ)) ^ kp ∧
      ∀ (O : Oracle d) (ω : Tape),
        (execute P T G R 0 δ O ω fuel).stopped = true ∧
        (execute P T G R 0 δ O ω fuel).fault = false ∧
        ((execute P T G R 0 δ O ω fuel).operations : ℝ) ≤
          Cp * ((d : ℝ) + 1 + T + Real.log (1 / δ)) ^ kp ∧
        (G * R = 0 → (execute P T G R 0 δ O ω fuel).history = [] ∧
          ∃ ell, (execute P T G R 0 δ O ω fuel).output = some (ell, 0)) ∧
        (0 < G → 0 < R →
          (execute P T G R 0 δ O ω fuel).history = (aFinal c d T G R δ O ω).hist ∧
          ∃ ell, (execute P T G R 0 δ O ω fuel).output =
            some (ell, R • (aFinal c d T G R δ O ω).best)) := by
  obtain ⟨Cpar, kpar, hpar⟩ := paramsC_spec_pf c hc
  obtain ⟨Ci, ki, hi⟩ := aInitC_spec_pf
  obtain ⟨Ca, ka, ha⟩ := astepC_spec_pf
  obtain ⟨A, m, hA⟩ := Qof_poly c
  set M := 1 + kpar + m * ki + m * (ka + 1)
  set K : ℕ := 40 + Cpar + Ci * A ^ ki + (Ca + 3) * A ^ (ka + 1)
  refine ⟨mkProgram (mainC c) sLower, 10 * K * 2 ^ (M + 1), M + 1, by positivity, ?_⟩
  intro d T G R δ hd hT hG hR hδ hδ1
  set X := Xof c d T δ
  set Y : ℝ := (d : ℝ) + 1 + T + Real.log (1 / δ)
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hY1 : 1 ≤ Y := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    simp only [Y]; linarith
  have hX1 : 1 ≤ X := by simp [X, Xof]
  have hdX : d ≤ X := by simp only [X, Xof]; omega
  have hXY : (X : ℝ) ≤ 2 * Y := Xof_le c d T δ hδ hδ1
  have hmxQ : (mkNat c d T δ).maxit ≤ Qof c d T δ := by simp only [Qof]; omega
  set CB := clockB c Cpar kpar Ci ki Ca ka d T δ
  have hCB : CB + 8 ≤ K * X ^ M := by
    have := clock_poly_core X (Qof c d T δ) (mkNat c d T δ).maxit d Cpar kpar Ci ki Ca ka A m hX1
      hdX hmxQ (hA d T δ (by omega))
    simpa [CB, clockB] using this

  have hXM : ((X : ℝ)) ^ M ≤ 2 ^ (M + 1) * Y ^ (M + 1) := by
    calc (X : ℝ) ^ M ≤ (2 * Y) ^ M := pow_le_pow_left₀ (Nat.cast_nonneg _) hXY M
      _ = 2 ^ M * Y ^ M := by rw [mul_pow]
      _ ≤ 2 ^ (M + 1) * Y ^ (M + 1) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ hY1 (by omega))
            (by positivity) (by positivity)
  have hXM1 : ((X : ℝ)) ^ (M + 1) ≤ 2 ^ (M + 1) * Y ^ (M + 1) := by
    calc (X : ℝ) ^ (M + 1) ≤ (2 * Y) ^ (M + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hXY _
      _ = 2 ^ (M + 1) * Y ^ (M + 1) := by rw [mul_pow]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  refine ⟨CB + 8, ?_, ?_⟩
  · have h1 : ((CB + 8 : ℕ) : ℝ) ≤ K * (X : ℝ) ^ M := by exact_mod_cast hCB
    calc ((CB + 8 : ℕ) : ℝ) ≤ K * (X : ℝ) ^ M := h1
      _ ≤ K * (2 ^ (M + 1) * Y ^ (M + 1)) := by gcongr
      _ ≤ 10 * K * 2 ^ (M + 1) * Y ^ (M + 1) := by
          have : (0 : ℝ) ≤ 2 ^ (M + 1) * Y ^ (M + 1) := by positivity
          nlinarith
  · intro O ω
    have hclk : (den O ω (mainC c) (hInit d T G R 0 δ)).clock ≤ CB := by
      by_cases hGR : G * R ≤ 0
      · rw [(main_sem0 c O ω T G R δ hGR).2.2]; simp only [CB, clockB]; omega
      · have hG' : 0 < G := lt_of_le_of_ne hG (by rintro rfl; simp at hGR)
        have hR' : 0 < R := lt_of_le_of_ne hR (by rintro rfl; simp at hGR)
        exact (main_sem c Cpar kpar Ci ki Ca ka hpar hi ha O ω T G R δ hd hT hG' hR' hδ hδ1).2.2
    obtain ⟨h1, h2, h3, h4, h5⟩ := run_main O ω (mainC c) (mainC_wf c) sLower T G R 0 δ (CB + 8)
      (by omega)
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · have hops : (execute (mkProgram (mainC c) sLower) T G R 0 δ O ω (CB + 8)).operations ≤
          10 * K * X ^ (M + 1) := by
        calc _ ≤ (2 * d + 8) * ((den O ω (mainC c) (hInit d T G R 0 δ)).clock + 8) := h5
          _ ≤ (10 * X) * (K * X ^ M) := Nat.mul_le_mul (by omega) (by omega)
          _ = 10 * K * X ^ (M + 1) := by ring
      have : ((execute (mkProgram (mainC c) sLower) T G R 0 δ O ω (CB + 8)).operations : ℝ) ≤
          10 * K * (X : ℝ) ^ (M + 1) := by exact_mod_cast hops
      calc _ ≤ 10 * K * (X : ℝ) ^ (M + 1) := this
        _ ≤ 10 * K * (2 ^ (M + 1) * Y ^ (M + 1)) := by gcongr
        _ = 10 * K * 2 ^ (M + 1) * Y ^ (M + 1) := by ring
    · intro hGR
      obtain ⟨e1, e2, -⟩ := main_sem0 c O ω T G R δ (le_of_eq hGR)
      refine ⟨by rw [h3, e1], _, by rw [h4, e2]⟩
    · intro hG' hR'
      obtain ⟨e1, e2, -⟩ := main_sem c Cpar kpar Ci ki Ca ka hpar hi ha O ω T G R δ hd hT hG' hR'
        hδ hδ1
      exact ⟨by rw [h3, e1], _, by rw [h4, e2]⟩

end NSI
end


