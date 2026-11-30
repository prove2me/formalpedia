-- Prove2me | Definitions.hex_cf.hex_85.Def_NSP_P5
-- name    : NSP_P5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:20:59.971152+00:00
-- url     : https://prove2.me/theorems/cf856ec1-36e8-5d2d-8e7a-ca21058edaf7
-- title:
--   NSP program unit 5: parameter computation
-- statement:
--   Support library for the Nondual Stable Movement mission (program side, unit 5). It verifies the high-level routine computing the algorithm parameters (rational exponents, radii, step sizes, sample counts, iteration bounds) from the input dimension, horizon and confidence, matching the abstract parameter map exactly with a polynomial operation bound.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_4e.hex_02.Def_NSP_P1

section
open NondualStable.Optimization

namespace NSI.PRPARAM

open NSI

variable {d : ℕ} (O : Oracle d) (ω : Tape)

theorem den_seqs_append (l1 l2 : List Cmd) (σ : HState d) :
    den O ω (seqs (l1 ++ l2)) σ = den O ω (seqs l2) (den O ω (seqs l1) σ) := by
  induction l1 generalizing σ with
  | nil => rfl
  | cons c cs ih => exact ih (den O ω c σ)

theorem stepN (i : Fin NN) (e : NE) (σ : HState d) : ∃ τ, den O ω (.setN i e) σ = τ ∧
    τ.n i = e.eval σ ∧ (∀ y, y ≠ i → τ.n y = σ.n y) ∧ (∀ y, τ.r y = σ.r y) ∧
    τ.clock = σ.clock + e.len + 1 :=
  ⟨_, rfl, by simp, fun y hy => by simp [Function.update_of_ne hy], fun _ => rfl, rfl⟩

theorem stepR (x : Fin NR) (e : RE) (σ : HState d) : ∃ τ, den O ω (.setR x e) σ = τ ∧
    τ.r x = e.eval σ ∧ (∀ y, y ≠ x → τ.r y = σ.r y) ∧ (∀ y, τ.n y = σ.n y) ∧
    τ.clock = σ.clock + e.len + 2 :=
  ⟨_, rfl, by simp, fun y hy => by simp [Function.update_of_ne hy], fun _ => rfl, rfl⟩

theorem stepCeil (i : Fin NN) (e : RE) (σ : HState d) : ∃ τ, den O ω (.ceilN i e) σ = τ ∧
    τ.n i = ⌈e.eval σ⌉₊ ∧ (∀ y, y ≠ i → τ.n y = σ.n y) ∧ (∀ y, τ.r y = σ.r y) ∧
    τ.clock = σ.clock + e.len + 3 + 4 * τ.n i := by
  refine ⟨_, rfl, ?_, fun y hy => ?_, fun _ => rfl, ?_⟩
  · show Function.update σ.n i _ i = _
    simp
  · show Function.update σ.n i _ y = _
    simp [Function.update_of_ne hy]
  · show σ.clock + e.len + 3 + 4 * ⌈e.eval σ⌉₊ = σ.clock + e.len + 3 + 4 * Function.update σ.n i _ i
    simp

theorem floor_of_ceil (x : ℝ) (hx : 0 ≤ x) :
    (if x < (⌈x⌉₊ : ℝ) then ⌈x⌉₊ - 1 else ⌈x⌉₊) = ⌊x⌋₊ := by
  have h1 : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
  have h2 : ⌈x⌉₊ < ⌊x⌋₊ + 1 + 1 := by
    have := Nat.ceil_lt_add_one hx
    have h3 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have : (⌈x⌉₊ : ℝ) < (⌊x⌋₊ + 1 + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  split_ifs with h
  · have : ⌊x⌋₊ ≠ ⌈x⌉₊ := by
      intro he
      have := Nat.floor_le hx
      rw [he] at this
      linarith
    omega
  · push Not at h
    have : ⌈x⌉₊ ≤ ⌊x⌋₊ := Nat.le_floor h
    omega

theorem stepFloor (i : Fin NN) (e : RE) (σ : HState d) (hx : 0 ≤ e.eval σ) :
    ∃ τ, den O ω (floorC i e) σ = τ ∧
    τ.n i = ⌊e.eval σ⌋₊ ∧ (∀ y, y ≠ i → τ.n y = σ.n y) ∧ (∀ y, y ≠ pX → τ.r y = σ.r y) ∧
    τ.clock ≤ σ.clock + e.len + 16 + 4 * ⌈e.eval σ⌉₊ := by
  refine ⟨_, rfl, ?_⟩
  have hden : den O ω (floorC i e) σ = (den O ω (seqs []) (den O ω (.ifR (rv pX) (.ofNat i)
    (.setN i (.sub (nv i) (.const 1))) .skip)
    (den O ω (.ceilN i (rv pX)) (den O ω (.setR pX e) σ)))) := rfl
  rw [hden, den_seqs_nil]
  obtain ⟨σ1, e1, v1, r1, n1, c1⟩ := stepR O ω pX e σ
  rw [e1]
  obtain ⟨σ2, e2, v2, n2, r2, c2⟩ := stepCeil O ω i (rv pX) σ1
  rw [e2]
  have hv : (rv pX).eval σ1 = e.eval σ := by simp [v1]
  rw [hv] at v2
  rw [den_ifR]
  have hev : (rv pX).eval σ2 = e.eval σ := by simp [r2, v1]
  have hen : (RE.ofNat i).eval σ2 = (⌈e.eval σ⌉₊ : ℝ) := by simp only [RE.eval, v2]
  rw [hev, hen]
  have key := floor_of_ceil (e.eval σ) hx
  have hlen : (rv pX).len = 2 := rfl
  by_cases h : e.eval σ < (⌈e.eval σ⌉₊ : ℝ)
  · rw [if_pos h]
    rw [if_pos h] at key
    obtain ⟨σ3, e3, v3, n3, r3, c3⟩ := stepN O ω i (.sub (nv i) (.const 1))
      {σ2 with clock := σ2.clock + (rv pX).len + (RE.ofNat i).len + 2}
    rw [e3]
    refine ⟨?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · rw [v3]; simp only [NE.eval, nv]; rw [v2, key]
    · rw [n3 y hy]; show σ2.n y = _; rw [n2 y hy, n1]
    · rw [r3]; show σ2.r y = _; rw [r2, r1 y hy]
    · rw [c3]; simp only [NE.len, nv, RE.len, hlen]; rw [c2, c1, v2, hlen]; omega
  · rw [if_neg h]
    rw [if_neg h] at key
    refine ⟨?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · show σ2.n i = _; rw [v2, key]
    · show σ2.n y = _; rw [n2 y hy, n1]
    · show σ2.r y = _; rw [r2, r1 y hy]
    · show σ2.clock + (rv pX).len + (RE.ofNat i).len + 2 ≤ _
      simp only [RE.len, hlen]; rw [c2, c1, v2, hlen]; omega

theorem stepMul (dst a b t : Fin NN) (hdt : dst ≠ t) (hat : a ≠ t) (had : a ≠ dst) (_hbt : b ≠ t)
    (hbd : b ≠ dst) (σ : HState d) :
    ∃ τ, den O ω (mulN dst a b t) σ = τ ∧
    τ.n dst = σ.n b * σ.n a ∧ (∀ y, y ≠ dst → y ≠ t → τ.n y = σ.n y) ∧ (∀ y, τ.r y = σ.r y) ∧
    τ.clock = σ.clock + 4 + 7 * σ.n b := by
  have hden : den O ω (mulN dst a b t) σ = den O ω (seqs [])
      (den O ω (.loop t b (.setN dst (.add (nv dst) (nv a)))) (den O ω (.setN dst (.const 0)) σ)) :=
    rfl
  have hA := agree_den O ω (mulN dst a b t) σ
  obtain ⟨σ1, e1, v1, n1, r1, c1⟩ := stepN O ω dst (.const 0) σ
  rw [den_seqs_nil, e1] at hden
  obtain ⟨τ, ⟨hI1, hI2⟩, -, -, hd⟩ := loop_rule O ω t b (.setN dst (.add (nv dst) (nv a))) σ1
    (fun j τ => τ.n dst = j * σ.n a ∧ τ.clock = σ1.clock + 1 + j * 7)
    (by simp [Cmd.wN, hdt]) (by
      refine ⟨?_, rfl⟩
      show Function.update σ1.n t 0 dst = _
      rw [Function.update_of_ne hdt, v1]; simp [NE.eval]) (by
      intro j hj τ ⟨h1, h2⟩ hi hAg
      have ha : τ.n a = σ.n a := by
        rw [hAg.n a (by simp [Cmd.wN, Ne.symm hat, Ne.symm had])]; exact n1 a had
      refine ⟨?_, ?_⟩
      · simp only [loopStep, den_setN_n]
        rw [Function.update_of_ne hdt, Function.update_self]
        simp only [NE.eval, nv]; rw [h1, ha]; ring
      · simp only [loopStep, den_setN_clock, NE.len, nv]; rw [h2]; ring)
  refine ⟨_, rfl, ?_, fun y hy1 hy2 => hA.n y ?_, fun y => hA.r y ?_, ?_⟩
  · rw [hden, hd]; show τ.n dst = _; rw [hI1, n1 b hbd]
  · simp [mulN, seqs, Cmd.wN, Ne.symm hy1, Ne.symm hy2]
  · simp [mulN, seqs, Cmd.wR]
  · rw [hden, hd]; show τ.clock + 1 = _; rw [hI2, c1, n1 b hbd]; simp only [NE.len]; ring

theorem stepPowLoop (σ : HState d) :
    ∃ τ, den O ω (.loop pk2 pT3 (seqs [mulN pT1 nK2 nBIG pk, .setN nK2 (nv pT1)])) σ = τ ∧
    τ.n nK2 = σ.n nK2 * σ.n nBIG ^ σ.n pT3 ∧
    (∀ y, y ≠ nK2 → y ≠ pT1 → y ≠ pk → y ≠ pk2 → τ.n y = σ.n y) ∧ (∀ y, τ.r y = σ.r y) ∧
    τ.clock = σ.clock + 2 + σ.n pT3 * (9 + 7 * σ.n nBIG) := by
  have hA := agree_den O ω (.loop pk2 pT3 (seqs [mulN pT1 nK2 nBIG pk, .setN nK2 (nv pT1)])) σ
  obtain ⟨τ, ⟨hI1, hI2⟩, -, -, hd⟩ := loop_rule O ω pk2 pT3
    (seqs [mulN pT1 nK2 nBIG pk, .setN nK2 (nv pT1)]) σ
    (fun j τ => τ.n nK2 = σ.n nK2 * σ.n nBIG ^ j ∧ τ.clock = σ.clock + 1 + j * (9 + 7 * σ.n nBIG))
    (by decide) (by
      refine ⟨?_, by simp [loopInit]⟩
      show Function.update σ.n pk2 0 nK2 = _
      rw [Function.update_of_ne (by decide)]; simp) (by
      intro j hj τ ⟨h1, h2⟩ hi hAg
      have hB : τ.n nBIG = σ.n nBIG := hAg.n nBIG (by decide)
      obtain ⟨τ2, e2, v2, n2, r2, c2⟩ := stepMul O ω pT1 nK2 nBIG pk (by decide) (by decide)
        (by decide) (by decide) (by decide) {τ with clock := τ.clock + 1}
      obtain ⟨τ3, e3, v3, n3, r3, c3⟩ := stepN O ω nK2 (nv pT1) τ2
      have hbody : den O ω (seqs [mulN pT1 nK2 nBIG pk, .setN nK2 (nv pT1)])
          {τ with clock := τ.clock + 1} = τ3 := by
        show den O ω (seqs []) (den O ω (.setN nK2 (nv pT1))
          (den O ω (mulN pT1 nK2 nBIG pk) {τ with clock := τ.clock + 1})) = τ3
        rw [e2, e3]; rfl
      simp only [loopStep, hbody]
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by decide), v3]
        simp only [NE.eval, nv]; rw [v2]
        show τ.n nBIG * τ.n nK2 = _
        rw [hB, h1]; ring
      · rw [c3, c2]; simp only [NE.len, nv]
        show τ.clock + 1 + 4 + 7 * τ.n nBIG + 1 + 1 + 2 = _
        rw [hB, h2]; ring)
  refine ⟨_, rfl, ?_, fun y hy1 hy2 hy3 hy4 => hA.n y ?_, fun y => hA.r y ?_, ?_⟩
  · rw [hd]; exact hI1
  · simp [mulN, seqs, Cmd.wN, Ne.symm hy1, Ne.symm hy2, Ne.symm hy3, Ne.symm hy4]
  · simp [mulN, seqs, Cmd.wR]
  · rw [hd]; show τ.clock + 1 = _; rw [hI2]; ring

theorem stepA1 (σ : HState d) (h0 : σ.n nA1 = 0) :
    ∃ τ, den O ω (.ifN (nv nNa) (nv nD) .skip (.ifN (nv nD) (nv nNa) .skip
      (.setN nA1 (.const 1)))) σ = τ ∧
    τ.n nA1 = (if (σ.n nNa == σ.n nD) = true then 1 else 0) ∧
    (∀ y, y ≠ nA1 → τ.n y = σ.n y) ∧ (∀ y, τ.r y = σ.r y) ∧ τ.clock ≤ σ.clock + 20 := by
  refine ⟨_, rfl, ?_⟩
  have hv : (if (σ.n nNa == σ.n nD) = true then 1 else 0) = (if σ.n nNa = σ.n nD then 1 else 0) := by
    simp
  rw [hv, den_ifN]
  simp only [NE.eval, nv]
  by_cases h1 : σ.n nNa < σ.n nD
  · simp only [h1, ↓reduceIte]
    refine ⟨?_, fun y _ => rfl, fun y => rfl, ?_⟩
    · show σ.n nA1 = _
      rw [h0, if_neg (by omega)]
    · show σ.clock + _ + _ + 2 ≤ _; simp only [NE.len]; omega
  · simp only [h1, ↓reduceIte]
    rw [den_ifN]
    simp only [NE.eval, nv]
    by_cases h2 : σ.n nD < σ.n nNa
    · simp only [h2, ↓reduceIte]
      refine ⟨?_, fun y _ => rfl, fun y => rfl, ?_⟩
      · show σ.n nA1 = _
        rw [h0, if_neg (by omega)]
      · show σ.clock + _ + _ + 2 + _ + _ + 2 ≤ _; simp only [NE.len]; omega
    · simp only [h2, ↓reduceIte]
      refine ⟨?_, fun y hy => ?_, fun y => rfl, ?_⟩
      · simp only [den_setN_n, Function.update_self, NE.eval]
        rw [if_pos (by omega)]
      · simp only [den_setN_n]; rw [Function.update_of_ne hy]
      · simp only [den_setN_clock, NE.len]
        omega

end NSI.PRPARAM
end

section
open NondualStable.Optimization

namespace NSI.PRPARAM

open NSI

variable {d : ℕ} (O : Oracle d) (ω : Tape)

def chA (c : Consts) : List Cmd :=
  [.setN nOne (.const 1), .setN nTwo (.const 2),
   .ceilN nL (.log (.add (.mul (.const 2) (.ofNat nd)) (.const 2))),
   .setN pT0 (.const c.D0), mulN pT1 pT0 nT pk, mulN nD pT1 nL pk,
   floorC nNa (.mul (.const c.pr) (.ofNat nD)),
   (if c.q2 then .setN nNb (.add (nv nD) (nv nD)) else floorC nNb (.mul (.const c.qr) (.ofNat nD))),
   .ceilN nLD (.log (.div (.const 1) (rv rDelta))),
   .ceilN nLT (.log (.mul (.const 2) (.ofNat nT)))]

theorem nb_false (c : Consts) (d T : ℕ) (δ : ℝ) (h : c.q2 = false) :
    (mkNat c d T δ).nb = ⌊c.qr * ((mkNat c d T δ).D : ℝ)⌋₊ := by
  show (if c.q2 then 2 * (mkNat c d T δ).D else ⌊c.qr * (mkNat c d T δ).D⌋₊) = _
  rw [if_neg (by simp [h])]

theorem nb_true (c : Consts) (d T : ℕ) (δ : ℝ) (h : c.q2 = true) :
    (mkNat c d T δ).nb = 2 * (mkNat c d T δ).D := by
  show (if c.q2 then 2 * (mkNat c d T δ).D else ⌊c.qr * (mkNat c d T δ).D⌋₊) = _
  rw [if_pos h]

theorem step_q2 (c : Consts) (hc : c.WF) (T : ℕ) (δ : ℝ) (σ : HState d)
    (hD : σ.n nD = (mkNat c d T δ).D) :
    ∃ τ, den O ω (if c.q2 then .setN nNb (.add (nv nD) (nv nD))
      else floorC nNb (.mul (.const c.qr) (.ofNat nD))) σ = τ ∧
    τ.n nNb = (mkNat c d T δ).nb ∧ (∀ y, y ≠ nNb → τ.n y = σ.n y) ∧
    (∀ y, y ≠ pX → τ.r y = σ.r y) ∧
    τ.clock ≤ σ.clock + 19 + 4 * ⌈c.qr * ((mkNat c d T δ).D : ℝ)⌉₊ := by
  cases hq : c.q2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hx : 0 ≤ (RE.mul (.const c.qr) (.ofNat nD)).eval σ := by
      simp only [RE.eval]; have := hc.qr1; positivity
    obtain ⟨τ, e, v, n, r, cl⟩ := stepFloor O ω nNb (.mul (.const c.qr) (.ofNat nD)) σ hx
    have he : (RE.mul (.const c.qr) (.ofNat nD)).eval σ = c.qr * ((mkNat c d T δ).D : ℝ) := by
      simp only [RE.eval, hD]
    refine ⟨τ, e, ?_, n, r, ?_⟩
    · rw [v, he, nb_false c d T δ hq]
    · rw [he] at cl; simp only [RE.len] at cl; omega
  · simp only [↓reduceIte]
    obtain ⟨τ, e, v, n, r, cl⟩ := stepN O ω nNb (.add (nv nD) (nv nD)) σ
    refine ⟨τ, e, ?_, n, fun y _ => r y, ?_⟩
    · rw [v, nb_true c d T δ hq]; simp only [NE.eval, nv, hD]; ring
    · rw [cl]; simp only [NE.len, nv]; omega

theorem chA_spec (c : Consts) (hc : c.WF) (σ : HState d) (T : ℕ) (δ : ℝ) (U : ℕ)
    (hT : 2 ≤ T) (hδ : 0 < δ) (h1 : σ.n nd = d) (h2 : σ.n nT = T) (h3 : σ.r rDelta = δ)
    (hU : 1024 + 16 * ((mkNat c d T δ).L + T + ⌈c.pr * ((mkNat c d T δ).D : ℝ)⌉₊ +
      ⌈c.qr * ((mkNat c d T δ).D : ℝ)⌉₊ + (mkNat c d T δ).LD + (mkNat c d T δ).LT) ≤ U) :
    (den O ω (seqs (chA c)) σ).n nOne = 1 ∧ (den O ω (seqs (chA c)) σ).n nTwo = 2 ∧
    (den O ω (seqs (chA c)) σ).n nL = (mkNat c d T δ).L ∧
    (den O ω (seqs (chA c)) σ).n nD = (mkNat c d T δ).D ∧
    (den O ω (seqs (chA c)) σ).n nNa = (mkNat c d T δ).na ∧
    (den O ω (seqs (chA c)) σ).n nNb = (mkNat c d T δ).nb ∧
    (den O ω (seqs (chA c)) σ).n nLD = (mkNat c d T δ).LD ∧
    (den O ω (seqs (chA c)) σ).n nLT = (mkNat c d T δ).LT ∧
    (den O ω (seqs (chA c)) σ).n nd = d ∧ (den O ω (seqs (chA c)) σ).n nT = T ∧
    (den O ω (seqs (chA c)) σ).r rG = σ.r rG ∧ (den O ω (seqs (chA c)) σ).r rR = σ.r rR ∧
    (den O ω (seqs (chA c)) σ).r rDelta = δ ∧
    (den O ω (seqs (chA c)) σ).clock ≤ σ.clock + U := by
  generalize hτ : den O ω (seqs (chA c)) σ = τ
  unfold chA at hτ
  rw [den_seqs_cons] at hτ
  obtain ⟨σ1, e1, v1, n1, r1, c1⟩ := stepN O ω nOne (.const 1) σ
  rw [e1, den_seqs_cons] at hτ
  obtain ⟨σ2, e2, v2, n2, r2, c2⟩ := stepN O ω nTwo (.const 2) σ1
  rw [e2, den_seqs_cons] at hτ
  obtain ⟨σ3, e3, v3, n3, r3, c3⟩ :=
    stepCeil O ω nL (.log (.add (.mul (.const 2) (.ofNat nd)) (.const 2))) σ2
  rw [e3, den_seqs_cons] at hτ
  obtain ⟨σ4, e4, v4, n4, r4, c4⟩ := stepN O ω pT0 (.const c.D0) σ3
  rw [e4, den_seqs_cons] at hτ
  obtain ⟨σ5, e5, v5, n5, r5, c5⟩ := stepMul O ω pT1 pT0 nT pk (by decide) (by decide) (by decide)
    (by decide) (by decide) σ4
  rw [e5, den_seqs_cons] at hτ
  obtain ⟨σ6, e6, v6, n6, r6, c6⟩ := stepMul O ω nD pT1 nL pk (by decide) (by decide) (by decide)
    (by decide) (by decide) σ5
  rw [e6, den_seqs_cons] at hτ

  have hd2 : σ2.n nd = d := by simp (disch := decide) only [n2, n1, h1]
  have hL : σ3.n nL = (mkNat c d T δ).L := by
    rw [v3]
    show _ = ⌈Real.log (2 * (d : ℝ) + 2)⌉₊
    simp only [RE.eval, hd2, logG]
    rw [if_pos (by positivity)]
  have hT5 : σ4.n nT = T := by simp (disch := decide) only [n4, n3, n2, n1, h2]
  have hD : σ6.n nD = (mkNat c d T δ).D := by
    rw [v6]
    simp (disch := decide) only [v5, n5, n4, v4, n3, n2, n1, h2, NE.eval]
    rw [hL]
    show _ = c.D0 * T * (mkNat c d T δ).L
    ring
  have hx7 : 0 ≤ (RE.mul (.const c.pr) (.ofNat nD)).eval σ6 := by
    simp only [RE.eval]; have := hc.pr1; positivity
  obtain ⟨σ7, e7, v7, n7, r7, c7⟩ := stepFloor O ω nNa (.mul (.const c.pr) (.ofNat nD)) σ6 hx7
  rw [e7, den_seqs_cons] at hτ
  have he7 : (RE.mul (.const c.pr) (.ofNat nD)).eval σ6 = c.pr * ((mkNat c d T δ).D : ℝ) := by
    simp only [RE.eval, hD]
  rw [he7] at v7 c7
  have hD7 : σ7.n nD = (mkNat c d T δ).D := by simp (disch := decide) only [n7, hD]
  obtain ⟨σ8, e8, v8, n8, r8, c8⟩ := step_q2 O ω c hc T δ σ7 hD7
  rw [e8, den_seqs_cons] at hτ
  obtain ⟨σ9, e9, v9, n9, r9, c9⟩ := stepCeil O ω nLD (.log (.div (.const 1) (rv rDelta))) σ8
  rw [e9, den_seqs_cons] at hτ
  obtain ⟨σ10, e10, v10, n10, r10, c10⟩ := stepCeil O ω nLT (.log (.mul (.const 2) (.ofNat nT))) σ9
  rw [e10, den_seqs_nil] at hτ
  subst hτ
  have hδ8 : σ8.r rDelta = δ := by
    simp (disch := decide) only [r8, r7, r6, r5, r4, r3, r2, r1, h3]
  have hLD : σ9.n nLD = (mkNat c d T δ).LD := by
    rw [v9]
    show _ = ⌈Real.log (1 / δ)⌉₊
    simp only [RE.eval, rv, hδ8, logG]
    rw [if_pos (by positivity)]
  have hT9 : σ9.n nT = T := by
    simp (disch := decide) only [n9, n8, n7, n6, n5, n4, n3, n2, n1, h2]
  have hLT : σ10.n nLT = (mkNat c d T δ).LT := by
    rw [v10]
    show _ = ⌈Real.log (2 * (T : ℝ))⌉₊
    simp only [RE.eval, hT9, logG]
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    rw [if_pos (by positivity)]
  have hna : σ7.n nNa = (mkNat c d T δ).na := v7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [n10, n9, n8, n7, n6, n5, n4, n3, n2, v1, NE.eval]
  · simp (disch := decide) only [n10, n9, n8, n7, n6, n5, n4, n3, v2, NE.eval]
  · simp (disch := decide) only [n10, n9, n8, n7, n6, n5, n4, hL]
  · simp (disch := decide) only [n10, n9, n8, hD7]
  · simp (disch := decide) only [n10, n9, n8, hna]
  · simp (disch := decide) only [n10, n9, v8]
  · simp (disch := decide) only [n10, hLD]
  · exact hLT
  · simp (disch := decide) only [n10, n9, n8, n7, n6, n5, n4, n3, hd2]
  · simp (disch := decide) only [n10, hT9]
  · simp (disch := decide) only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
  · simp (disch := decide) only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
  · simp (disch := decide) only [r10, r9, hδ8]
  · rw [hLT] at c10; rw [hLD] at c9; rw [hL] at c3
    have hT4 : σ4.n nT = T := hT5
    have hL5 : σ5.n nL = (mkNat c d T δ).L := by simp (disch := decide) only [n5, n4, hL]
    rw [hT4] at c5; rw [hL5] at c6
    simp only [RE.len, NE.len, rv] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
    omega

end NSI.PRPARAM
end

section
open NondualStable.Optimization

namespace NSI.PRPARAM

open NSI

variable {d : ℕ} (O : Oracle d) (ω : Tape)

def chB (c : Consts) : List Cmd :=
  [.setN pT0 (.const (2 ^ 20)), mulN pT1 pT0 nd pk, mulN pT2 pT1 nT pk, mulN pT1 pT2 nT pk,
   .setN pT0 (.add (.add (nv nT) (nv nLD)) (.const 2)), mulN nNs pT1 pT0 pk,
   .setN pT0 (.const 128), .setN pT3 (.add (nv nT) (.const 2)), mulN pT1 pT0 pT3 pk,
   mulN pT2 pT1 nT pk, mulN nK1 pT2 pT2 pk,
   .setN pT0 (.const 16), .setN pT3 (.add (nv nT) (.const 1)), mulN pT1 pT0 pT3 pk,
   .setN pT3 (.add (nv nd) (.const 1)), mulN pT2 pT1 pT3 pk,
   .setN pT3 (.add (nv nLD) (.const 1)), mulN pT1 pT2 pT3 pk,
   .setN pT3 (.add (nv nNs) (.const 1)), mulN pT2 pT1 pT3 pk,
   .setN pT3 (.const (c.D0 + 1)), mulN nBIG pT2 pT3 pk,
   .setN nK2 (.const 1), .setN pT3 (.const c.kSG),
   .loop pk2 pT3 (seqs [mulN pT1 nK2 nBIG pk, .setN nK2 (nv pT1)]),
   .setN nMaxit (.add (.add (.add (.add (.add (.add (.add (.add (.add (nv nT) (nv nLT)) (nv nLT))
     (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT)) (.const 10)),
   mulN nNsD nNs nd pk]

theorem chB_spec (c : Consts) (σ : HState d) (T : ℕ) (δ : ℝ) (U : ℕ)
    (h1 : σ.n nd = d) (h2 : σ.n nT = T) (h3 : σ.n nLD = (mkNat c d T δ).LD)
    (h4 : σ.n nLT = (mkNat c d T δ).LT)
    (hU : 1024 + 64 * (d + T + (mkNat c d T δ).LD + c.D0 + (mkNat c d T δ).Ns +
      128 * (T + 2) * T) + c.kSG * (9 + 7 * (mkNat c d T δ).BIG) ≤ U) :
    (den O ω (seqs (chB c)) σ).n nNs = (mkNat c d T δ).Ns ∧
    (den O ω (seqs (chB c)) σ).n nK1 = (mkNat c d T δ).K1 ∧
    (den O ω (seqs (chB c)) σ).n nK2 = (mkNat c d T δ).K2 ∧
    (den O ω (seqs (chB c)) σ).n nMaxit = (mkNat c d T δ).maxit ∧
    (den O ω (seqs (chB c)) σ).n nNsD = (mkNat c d T δ).Ns * d ∧
    (den O ω (seqs (chB c)) σ).clock ≤ σ.clock + U := by
  generalize hτ : den O ω (seqs (chB c)) σ = τ
  unfold chB at hτ
  rw [den_seqs_cons] at hτ
  obtain ⟨σ11, e11, v11, n11, -, c11⟩ := stepN O ω pT0 (.const (2 ^ 20)) σ
  rw [e11, den_seqs_cons] at hτ
  obtain ⟨σ12, e12, v12, n12, -, c12⟩ := stepMul O ω pT1 pT0 nd pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ11
  rw [e12, den_seqs_cons] at hτ
  obtain ⟨σ13, e13, v13, n13, -, c13⟩ := stepMul O ω pT2 pT1 nT pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ12
  rw [e13, den_seqs_cons] at hτ
  obtain ⟨σ14, e14, v14, n14, -, c14⟩ := stepMul O ω pT1 pT2 nT pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ13
  rw [e14, den_seqs_cons] at hτ
  obtain ⟨σ15, e15, v15, n15, -, c15⟩ :=
    stepN O ω pT0 (.add (.add (nv nT) (nv nLD)) (.const 2)) σ14
  rw [e15, den_seqs_cons] at hτ
  obtain ⟨σ16, e16, v16, n16, -, c16⟩ := stepMul O ω nNs pT1 pT0 pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ15
  rw [e16, den_seqs_cons] at hτ

  have hNs : σ16.n nNs = (mkNat c d T δ).Ns := by
    rw [v16]
    simp (disch := decide) only [v15, v14, v13, v12, v11, n15, n14, n13, n12, n11, h1, h2, h3,
      NE.eval, nv]
    show _ = 2 ^ 20 * d * T ^ 2 * (T + (mkNat c d T δ).LD + 2)
    ring
  obtain ⟨σ17, e17, v17, n17, -, c17⟩ := stepN O ω pT0 (.const 128) σ16
  rw [e17, den_seqs_cons] at hτ
  obtain ⟨σ18, e18, v18, n18, -, c18⟩ := stepN O ω pT3 (.add (nv nT) (.const 2)) σ17
  rw [e18, den_seqs_cons] at hτ
  obtain ⟨σ19, e19, v19, n19, -, c19⟩ := stepMul O ω pT1 pT0 pT3 pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ18
  rw [e19, den_seqs_cons] at hτ
  obtain ⟨σ20, e20, v20, n20, -, c20⟩ := stepMul O ω pT2 pT1 nT pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ19
  rw [e20, den_seqs_cons] at hτ
  have hT17 : σ17.n nT = T := by
    simp (disch := decide) only [n17, n16, n15, n14, n13, n12, n11, h2]
  have hP20 : σ20.n pT2 = 128 * (T + 2) * T := by
    rw [v20]
    simp (disch := decide) only [v19, v18, v17, n19, n18, hT17, NE.eval, nv]
    ring
  obtain ⟨σ21, e21, v21, n21, -, c21⟩ := stepMul O ω nK1 pT2 pT2 pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ20
  rw [e21, den_seqs_cons] at hτ
  have hK1 : σ21.n nK1 = (mkNat c d T δ).K1 := by
    rw [v21, hP20]; show _ = (128 * (T + 2) * T) ^ 2; ring
  obtain ⟨σ22, e22, v22, n22, -, c22⟩ := stepN O ω pT0 (.const 16) σ21
  rw [e22, den_seqs_cons] at hτ
  obtain ⟨σ23, e23, v23, n23, -, c23⟩ := stepN O ω pT3 (.add (nv nT) (.const 1)) σ22
  rw [e23, den_seqs_cons] at hτ
  obtain ⟨σ24, e24, v24, n24, -, c24⟩ := stepMul O ω pT1 pT0 pT3 pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ23
  rw [e24, den_seqs_cons] at hτ
  obtain ⟨σ25, e25, v25, n25, -, c25⟩ := stepN O ω pT3 (.add (nv nd) (.const 1)) σ24
  rw [e25, den_seqs_cons] at hτ
  obtain ⟨σ26, e26, v26, n26, -, c26⟩ := stepMul O ω pT2 pT1 pT3 pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ25
  rw [e26, den_seqs_cons] at hτ
  obtain ⟨σ27, e27, v27, n27, -, c27⟩ := stepN O ω pT3 (.add (nv nLD) (.const 1)) σ26
  rw [e27, den_seqs_cons] at hτ
  obtain ⟨σ28, e28, v28, n28, -, c28⟩ := stepMul O ω pT1 pT2 pT3 pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ27
  rw [e28, den_seqs_cons] at hτ
  obtain ⟨σ29, e29, v29, n29, -, c29⟩ := stepN O ω pT3 (.add (nv nNs) (.const 1)) σ28
  rw [e29, den_seqs_cons] at hτ
  obtain ⟨σ30, e30, v30, n30, -, c30⟩ := stepMul O ω pT2 pT1 pT3 pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ29
  rw [e30, den_seqs_cons] at hτ
  obtain ⟨σ31, e31, v31, n31, -, c31⟩ := stepN O ω pT3 (.const (c.D0 + 1)) σ30
  rw [e31, den_seqs_cons] at hτ
  obtain ⟨σ32, e32, v32, n32, -, c32⟩ := stepMul O ω nBIG pT2 pT3 pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ31
  rw [e32, den_seqs_cons] at hτ
  have hd21 : σ21.n nd = d := by
    simp (disch := decide) only [n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, h1]
  have hT21 : σ21.n nT = T := by
    simp (disch := decide) only [n21, n20, n19, n18, hT17]
  have hLD21 : σ21.n nLD = (mkNat c d T δ).LD := by
    simp (disch := decide) only [n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, h3]
  have hNs21 : σ21.n nNs = (mkNat c d T δ).Ns := by
    simp (disch := decide) only [n21, n20, n19, n18, n17, hNs]
  have hBIG : σ32.n nBIG = (mkNat c d T δ).BIG := by
    rw [v32]
    simp (disch := decide) only [v31, v30, v29, v28, v27, v26, v25, v24, v23, v22,
      n31, n30, n29, n28, n27, n26, n25, n24, n23, n22, hd21, hT21, hLD21, hNs21, NE.eval, nv]
    show _ = 16 * (T + 1) * (d + 1) * ((mkNat c d T δ).LD + 1) * ((mkNat c d T δ).Ns + 1) *
      (c.D0 + 1)
    ring
  obtain ⟨σ33, e33, v33, n33, -, c33⟩ := stepN O ω nK2 (.const 1) σ32
  rw [e33, den_seqs_cons] at hτ
  obtain ⟨σ34, e34, v34, n34, -, c34⟩ := stepN O ω pT3 (.const c.kSG) σ33
  rw [e34, den_seqs_cons] at hτ
  obtain ⟨σ35, e35, v35, n35, -, c35⟩ := stepPowLoop O ω σ34
  rw [e35, den_seqs_cons] at hτ
  have hBIG34 : σ34.n nBIG = (mkNat c d T δ).BIG := by
    simp (disch := decide) only [n34, n33, hBIG]
  have hk34 : σ34.n pT3 = c.kSG := by rw [v34]; rfl
  have hK2 : σ35.n nK2 = (mkNat c d T δ).K2 := by
    rw [v35, hBIG34, hk34]
    simp (disch := decide) only [n34, v33, NE.eval, one_mul]
    rfl
  obtain ⟨σ36, e36, v36, n36, -, c36⟩ := stepN O ω nMaxit (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (nv nT) (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT)) (nv nLT))
    (nv nLT)) (.const 10)) σ35
  rw [e36, den_seqs_cons] at hτ
  obtain ⟨σ37, e37, v37, n37, -, c37⟩ := stepMul O ω nNsD nNs nd pk (by decide) (by decide)
    (by decide) (by decide) (by decide) σ36
  rw [e37, den_seqs_nil] at hτ
  subst hτ
  have hT35 : σ35.n nT = T := by
    simp (disch := decide) only [n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24, n23,
      n22, hT21]
  have hLT35 : σ35.n nLT = (mkNat c d T δ).LT := by
    simp (disch := decide) only [n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24, n23,
      n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, h4]
  have hMax : σ36.n nMaxit = (mkNat c d T δ).maxit := by
    rw [v36]
    simp only [NE.eval, nv, hT35, hLT35]
    show _ = T + 8 * (mkNat c d T δ).LT + 10
    ring
  have hNs36 : σ36.n nNs = (mkNat c d T δ).Ns := by
    simp (disch := decide) only [n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24,
      n23, n22, hNs21]
  have hd36 : σ36.n nd = d := by
    simp (disch := decide) only [n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24,
      n23, n22, hd21]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [n37, hNs36]
  · simp (disch := decide) only [n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25,
      n24, n23, n22, hK1]
  · simp (disch := decide) only [n37, n36, hK2]
  · simp (disch := decide) only [n37, hMax]
  · rw [v37, hd36, hNs36, mul_comm]
  ·
    have hd11 : σ11.n nd = d := by simp (disch := decide) only [n11, h1]
    have hT12 : σ12.n nT = T := by simp (disch := decide) only [n12, n11, h2]
    have hT13 : σ13.n nT = T := by simp (disch := decide) only [n13, n12, n11, h2]
    have hP15 : σ15.n pT0 = T + (mkNat c d T δ).LD + 2 := by
      rw [v15]; simp (disch := decide) only [NE.eval, nv, n14, n13, n12, n11, h2, h3]
    have hP18 : σ18.n pT3 = T + 2 := by
      rw [v18]; simp only [NE.eval, nv, hT17]
    have hT19 : σ19.n nT = T := by simp (disch := decide) only [n19, n18, hT17]
    have hP23 : σ23.n pT3 = T + 1 := by
      rw [v23]; simp (disch := decide) only [NE.eval, nv, n22, hT21]
    have hP25 : σ25.n pT3 = d + 1 := by
      rw [v25]; simp (disch := decide) only [NE.eval, nv, n24, n23, n22, hd21]
    have hP27 : σ27.n pT3 = (mkNat c d T δ).LD + 1 := by
      rw [v27]; simp (disch := decide) only [NE.eval, nv, n26, n25, n24, n23, n22, hLD21]
    have hP29 : σ29.n pT3 = (mkNat c d T δ).Ns + 1 := by
      rw [v29]; simp (disch := decide) only [NE.eval, nv, n28, n27, n26, n25, n24, n23, n22, hNs21]
    have hP31 : σ31.n pT3 = c.D0 + 1 := by rw [v31]; rfl
    rw [hd11] at c12; rw [hT12] at c13; rw [hT13] at c14; rw [hP15] at c16; rw [hP18] at c19
    rw [hT19] at c20; rw [hP20] at c21; rw [hP23] at c24; rw [hP25] at c26; rw [hP27] at c28
    rw [hP29] at c30; rw [hP31] at c32; rw [hk34, hBIG34] at c35; rw [hd36] at c37
    simp only [NE.len, nv] at c11 c15 c17 c18 c22 c23 c25 c27 c29 c31 c33 c34 c36
    have hA : 7 * (128 * (T + 2) * T) ≤ 64 * (128 * (T + 2) * T) := by omega
    generalize 128 * (T + 2) * T = X at hU hA c21
    generalize c.kSG * (9 + 7 * (mkNat c d T δ).BIG) = Y at hU c35
    omega

end NSI.PRPARAM
end

section
open NondualStable.Optimization

namespace NSI.PRPARAM

open NSI

variable {d : ℕ} (O : Oracle d) (ω : Tape)

def chC : List Cmd :=
  [.setN nNaMD (.sub (nv nNa) (nv nD)), .setN nNbMD (.sub (nv nNb) (nv nD)),
   .setN nTDMnb (.sub (.add (nv nD) (nv nD)) (nv nNb)),
   .setN nLp1 (.add (nv nL) (.const 1)), .setN nLm1 (.sub (nv nL) (.const 1)),
   .setN nA1 (.const 0),
   .ifN (nv nNa) (nv nD) .skip (.ifN (nv nD) (nv nNa) .skip (.setN nA1 (.const 1)))]

theorem chC_spec (σ : HState d) (na D nb L : ℕ)
    (h1 : σ.n nNa = na) (h2 : σ.n nD = D) (h3 : σ.n nNb = nb) (h4 : σ.n nL = L) :
    (den O ω (seqs chC) σ).n nNaMD = na - D ∧ (den O ω (seqs chC) σ).n nNbMD = nb - D ∧
    (den O ω (seqs chC) σ).n nTDMnb = D + D - nb ∧ (den O ω (seqs chC) σ).n nLp1 = L + 1 ∧
    (den O ω (seqs chC) σ).n nLm1 = L - 1 ∧
    (den O ω (seqs chC) σ).n nA1 = (if (na == D) = true then 1 else 0) ∧
    (den O ω (seqs chC) σ).clock ≤ σ.clock + 1024 := by
  generalize hτ : den O ω (seqs chC) σ = τ
  unfold chC at hτ
  rw [den_seqs_cons] at hτ
  obtain ⟨σ1, e1, v1, n1, -, c1⟩ := stepN O ω nNaMD (.sub (nv nNa) (nv nD)) σ
  rw [e1, den_seqs_cons] at hτ
  obtain ⟨σ2, e2, v2, n2, -, c2⟩ := stepN O ω nNbMD (.sub (nv nNb) (nv nD)) σ1
  rw [e2, den_seqs_cons] at hτ
  obtain ⟨σ3, e3, v3, n3, -, c3⟩ := stepN O ω nTDMnb (.sub (.add (nv nD) (nv nD)) (nv nNb)) σ2
  rw [e3, den_seqs_cons] at hτ
  obtain ⟨σ4, e4, v4, n4, -, c4⟩ := stepN O ω nLp1 (.add (nv nL) (.const 1)) σ3
  rw [e4, den_seqs_cons] at hτ
  obtain ⟨σ5, e5, v5, n5, -, c5⟩ := stepN O ω nLm1 (.sub (nv nL) (.const 1)) σ4
  rw [e5, den_seqs_cons] at hτ
  obtain ⟨σ6, e6, v6, n6, -, c6⟩ := stepN O ω nA1 (.const 0) σ5
  rw [e6, den_seqs_cons] at hτ
  obtain ⟨σ7, e7, v7, n7, -, c7⟩ := stepA1 O ω σ6 v6
  rw [e7, den_seqs_nil] at hτ
  subst hτ
  have hna : σ6.n nNa = na := by simp (disch := decide) only [n6, n5, n4, n3, n2, n1, h1]
  have hD : σ6.n nD = D := by simp (disch := decide) only [n6, n5, n4, n3, n2, n1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [n7, n6, n5, n4, n3, n2, v1, NE.eval, nv, h1, h2]
  · simp (disch := decide) only [n7, n6, n5, n4, n3, v2, NE.eval, nv, n1, h2, h3]
  · simp (disch := decide) only [n7, n6, n5, n4, v3, NE.eval, nv, n2, n1, h2, h3]
  · simp (disch := decide) only [n7, n6, n5, v4, NE.eval, nv, n3, n2, n1, h4]
  · simp (disch := decide) only [n7, n6, v5, NE.eval, nv, n4, n3, n2, n1, h4]
  · rw [v7, hna, hD]
  · simp only [NE.len, nv] at c1 c2 c3 c4 c5 c6
    omega

end NSI.PRPARAM
end

section
open NondualStable.Optimization

namespace NSI.PRPARAM

open NSI

variable {d : ℕ} (O : Oracle d) (ω : Tape)

def chD (c : Consts) : List Cmd :=
  [.setR pThr (.div (.const 1) (powT nD nNa)),
   .setR pR1 (.div (.ofNat nT) (powT nD nNa)),
   .setR pRb (.div (powT nD nNb) (powT nD nNa)),
   .setR pMu (.div (.mul (rv pRb) (rv pRb)) (.mul (rv pR1) (rv pR1))),
   .setR pEta (.div (.mul (rv pRb) (rv pRb)) (.mul (rv pR1) (.pow (.ofNat nL) nOne nTwo))),
   .setR pPsi (.add (.const 1) (.mul (.pow (.ofNat nL) nOne nTwo)
     (.pow (.log (.mul (.const 2) (.ofNat nT))) nNbMD nNb))),
   .setR pEps (.mul (.mul (.const c.cE) (.mul (.mul (rv pThr) (powT nD nNb))
     (.div (.const 1) (powT nOne nTwo)))) (rv pPsi)),
   .setR pMtot (.mul (.mul (.ofNat nT) (.ofNat nNs)) (.ofNat nd)),
   .setR pTheta (.pow (.mul (.const 2) (.add (.log (.mul (.const 4) (rv pMtot)))
     (.log (.div (.const 1) (rv rDelta))))) nOne nTwo),
   .setR pSig (.div (.mul (rv pEps) (rv pRb)) (.const 64)),
   .setR pRho (.mul (.const 2) (rv pR1)),
   .setR pSqd (.pow (.ofNat nd) nOne nTwo),
   .setR pFr (.add (.mul (.ofNat nd) (.mul (rv pRho) (rv pRho)))
     (.mul (.mul (.mul (.const 2) (rv pTheta)) (rv pSqd)) (rv pRho))),
   .setR pM (.add (.div (rv pFr) (rv pSig)) (.const 1)),
   .setR pLPhi (.add (.add (.mul (.mul (.const 2) (.ofNat nd)) (rv pRho)) (.mul (rv pSqd) (rv pTheta)))
     (.mul (.mul (rv pM) (.add (.ofNat nT) (.const 4))) (.pow (.mul (.const 2) (.ofNat nd)) nOne nTwo))),
   .setR pStep (.div (.mul (.const 2) (rv pRho)) (.mul (rv pLPhi) (.pow (.ofNat nK2) nOne nTwo))),
   .setR pEtaMW (.div (.const 1) (.mul (.mul (.const 128) (.add (.ofNat nT) (.const 2))) (.ofNat nT)))]

theorem powG_of {x : ℝ} (hx : 0 ≤ x) (p q : ℕ) (hq : q ≠ 0) :
    powG x p q = x ^ ((p : ℝ) / q) := by
  unfold powG; rw [if_neg hq, max_eq_left hx]

theorem powG_half (x : ℝ) : powG x 1 2 = Real.sqrt x := by
  unfold powG
  rw [if_neg (by norm_num), Real.sqrt_eq_rpow]
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]; norm_num
  · push Not at hx
    rw [max_eq_right hx.le, Real.zero_rpow (by norm_num),
      Real.rpow_def_of_neg hx]
    have : Real.cos (1 / 2 * Real.pi) = 0 := by
      rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring]; exact Real.cos_pi_div_two
    rw [this, mul_zero]

theorem logG_of {x : ℝ} (hx : 0 < x) : logG x = Real.log x := by
  unfold logG; rw [if_pos hx]

section fields
variable (c : Consts) (d T : ℕ) (G R δ : ℝ)

theorem f_thr : (mkAP c d T G R δ).sp.thr =
    (T : ℝ) ^ (-(1 / (((mkNat c d T δ).na : ℝ) / (mkNat c d T δ).D))) := rfl
theorem f_R1 : (mkAP c d T G R δ).sp.R1 =
    (T : ℝ) ^ (1 - 1 / (((mkNat c d T δ).na : ℝ) / (mkNat c d T δ).D)) := rfl
theorem f_Rb : (mkAP c d T G R δ).sp.Rb =
    (T : ℝ) ^ (1 / (((mkNat c d T δ).nb : ℝ) / (mkNat c d T δ).D) -
      1 / (((mkNat c d T δ).na : ℝ) / (mkNat c d T δ).D)) := rfl
theorem f_mu : (mkAP c d T G R δ).sp.mu =
    (mkAP c d T G R δ).sp.Rb ^ 2 / (mkAP c d T G R δ).sp.R1 ^ 2 := rfl
theorem f_eta : (mkAP c d T G R δ).sp.eta =
    (mkAP c d T G R δ).sp.Rb ^ 2 /
      ((mkAP c d T G R δ).sp.R1 * Real.sqrt ((mkNat c d T δ).L : ℝ)) := rfl
theorem f_eps : (mkAP c d T G R δ).eps =
    c.cE * ((mkAP c d T G R δ).sp.thr *
      (T : ℝ) ^ (1 / (((mkNat c d T δ).nb : ℝ) / (mkNat c d T δ).D)) *
      (T : ℝ) ^ (-(1 / 2 : ℝ))) *
      (1 + Real.sqrt ((mkNat c d T δ).L : ℝ) * (Real.log (2 * (T : ℝ))) ^
        (1 - 1 / (((mkNat c d T δ).nb : ℝ) / (mkNat c d T δ).D))) := rfl
theorem f_theta : (mkAP c d T G R δ).theta =
    Real.sqrt (2 * (Real.log (4 * ((T : ℝ) * (mkNat c d T δ).Ns * d)) + Real.log (1 / δ))) := rfl
theorem f_sig : (mkAP c d T G R δ).sp.sig =
    (mkAP c d T G R δ).eps * (mkAP c d T G R δ).sp.Rb / 64 := rfl
theorem f_rho : (mkAP c d T G R δ).sp.rho = 2 * (mkAP c d T G R δ).sp.R1 := rfl
theorem f_M : (mkAP c d T G R δ).sp.M =
    ((d : ℝ) * (mkAP c d T G R δ).sp.rho ^ 2 +
      2 * (mkAP c d T G R δ).theta * Real.sqrt d * (mkAP c d T G R δ).sp.rho) /
      (mkAP c d T G R δ).sp.sig + 1 := rfl
theorem f_step : (mkAP c d T G R δ).sp.step =
    2 * (mkAP c d T G R δ).sp.rho /
      ((2 * (d : ℝ) * (mkAP c d T G R δ).sp.rho + Real.sqrt d * (mkAP c d T G R δ).theta +
        (mkAP c d T G R δ).sp.M * ((T : ℝ) + 4) * Real.sqrt (2 * (d : ℝ))) *
        Real.sqrt ((mkNat c d T δ).K2 : ℝ)) := rfl
theorem f_etaMW : (mkAP c d T G R δ).etaMW = 1 / (128 * ((T : ℝ) + 2) * T) := rfl

end fields

theorem chD_spec (c : Consts) (σ : HState d) (T : ℕ) (G R δ : ℝ)
    (hT : 2 ≤ T) (hδ : 0 < δ) (hd : 0 < d) (hNsP : 0 < (mkNat c d T δ).Ns)
    (hDp : 0 < (mkNat c d T δ).D) (hna : (mkNat c d T δ).D ≤ (mkNat c d T δ).na)
    (hnb : (mkNat c d T δ).D ≤ (mkNat c d T δ).nb)
    (h1 : σ.n nT = T) (h2 : σ.n nD = (mkNat c d T δ).D) (h3 : σ.n nNa = (mkNat c d T δ).na)
    (h4 : σ.n nNb = (mkNat c d T δ).nb) (h5 : σ.n nL = (mkNat c d T δ).L) (h6 : σ.n nOne = 1)
    (h7 : σ.n nTwo = 2) (h8 : σ.n nNbMD = (mkNat c d T δ).nb - (mkNat c d T δ).D)
    (h9 : σ.n nNs = (mkNat c d T δ).Ns) (h10 : σ.n nd = d) (h11 : σ.n nK2 = (mkNat c d T δ).K2)
    (h12 : σ.r rDelta = δ) :
    (den O ω (seqs (chD c)) σ).r pThr = (mkAP c d T G R δ).sp.thr ∧
    (den O ω (seqs (chD c)) σ).r pR1 = (mkAP c d T G R δ).sp.R1 ∧
    (den O ω (seqs (chD c)) σ).r pRb = (mkAP c d T G R δ).sp.Rb ∧
    (den O ω (seqs (chD c)) σ).r pMu = (mkAP c d T G R δ).sp.mu ∧
    (den O ω (seqs (chD c)) σ).r pEta = (mkAP c d T G R δ).sp.eta ∧
    (den O ω (seqs (chD c)) σ).r pEps = (mkAP c d T G R δ).eps ∧
    (den O ω (seqs (chD c)) σ).r pTheta = (mkAP c d T G R δ).theta ∧
    (den O ω (seqs (chD c)) σ).r pSig = (mkAP c d T G R δ).sp.sig ∧
    (den O ω (seqs (chD c)) σ).r pRho = (mkAP c d T G R δ).sp.rho ∧
    (den O ω (seqs (chD c)) σ).r pM = (mkAP c d T G R δ).sp.M ∧
    (den O ω (seqs (chD c)) σ).r pStep = (mkAP c d T G R δ).sp.step ∧
    (den O ω (seqs (chD c)) σ).r pEtaMW = (mkAP c d T G R δ).etaMW ∧
    (den O ω (seqs (chD c)) σ).clock ≤ σ.clock + 4096 := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hnaP : 0 < (mkNat c d T δ).na := by omega
  have hnbP : 0 < (mkNat c d T δ).nb := by omega
  have hpT : ∀ p q : ℕ, q ≠ 0 → powG (T : ℝ) p q = (T : ℝ) ^ ((p : ℝ) / q) :=
    fun p q hq => powG_of hT0.le p q hq
  generalize hτ : den O ω (seqs (chD c)) σ = τ
  unfold chD at hτ
  rw [den_seqs_cons] at hτ

  obtain ⟨σ1, e1, v1, r1, n1, c1⟩ := stepR O ω pThr (.div (.const 1) (powT nD nNa)) σ
  rw [e1, den_seqs_cons] at hτ
  have hThr : σ1.r pThr = (mkAP c d T G R δ).sp.thr := by
    rw [v1, f_thr]
    simp only [RE.eval, powT, h1, h2, h3]
    rw [hpT _ _ hnaP.ne', Real.rpow_neg hT0.le, one_div_div, one_div]

  obtain ⟨σ2, e2, v2, r2, n2, c2⟩ := stepR O ω pR1 (.div (.ofNat nT) (powT nD nNa)) σ1
  rw [e2, den_seqs_cons] at hτ
  have hR1 : σ2.r pR1 = (mkAP c d T G R δ).sp.R1 := by
    rw [v2, f_R1]
    simp only [RE.eval, powT, n1, h1, h2, h3]
    rw [hpT _ _ hnaP.ne', Real.rpow_sub hT0, Real.rpow_one, one_div_div]

  obtain ⟨σ3, e3, v3, r3, n3, c3⟩ := stepR O ω pRb (.div (powT nD nNb) (powT nD nNa)) σ2
  rw [e3, den_seqs_cons] at hτ
  have hRb : σ3.r pRb = (mkAP c d T G R δ).sp.Rb := by
    rw [v3, f_Rb]
    simp only [RE.eval, powT, n2, n1, h1, h2, h3, h4]
    rw [hpT _ _ hnaP.ne', hpT _ _ hnbP.ne', Real.rpow_sub hT0, one_div_div, one_div_div]

  obtain ⟨σ4, e4, v4, r4, n4, c4⟩ :=
    stepR O ω pMu (.div (.mul (rv pRb) (rv pRb)) (.mul (rv pR1) (rv pR1))) σ3
  rw [e4, den_seqs_cons] at hτ
  have hMu : σ4.r pMu = (mkAP c d T G R δ).sp.mu := by
    rw [v4, f_mu]
    simp (disch := decide) only [RE.eval, rv, r3, hRb, hR1]
    ring

  obtain ⟨σ5, e5, v5, r5, n5, c5⟩ :=
    stepR O ω pEta (.div (.mul (rv pRb) (rv pRb)) (.mul (rv pR1) (.pow (.ofNat nL) nOne nTwo))) σ4
  rw [e5, den_seqs_cons] at hτ
  have hEta : σ5.r pEta = (mkAP c d T G R δ).sp.eta := by
    rw [v5, f_eta]
    simp (disch := decide) only [RE.eval, rv, r4, r3, hRb, hR1, n4, n3, n2, n1, h5, h6, h7]
    rw [powG_half]
    ring

  obtain ⟨σ6, e6, v6, r6, n6, c6⟩ := stepR O ω pPsi (.add (.const 1) (.mul (.pow (.ofNat nL) nOne nTwo)
     (.pow (.log (.mul (.const 2) (.ofNat nT))) nNbMD nNb))) σ5
  rw [e6, den_seqs_cons] at hτ
  have hPsi : σ6.r pPsi = 1 + Real.sqrt ((mkNat c d T δ).L : ℝ) * (Real.log (2 * (T : ℝ))) ^
        (1 - 1 / (((mkNat c d T δ).nb : ℝ) / (mkNat c d T δ).D)) := by
    rw [v6]
    simp only [RE.eval, n5, n4, n3, n2, n1, h1, h4, h5, h6, h7, h8]
    rw [powG_half, logG_of (by positivity)]
    have hlog : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by linarith)
    rw [powG_of hlog _ _ hnbP.ne']
    congr 3
    rw [Nat.cast_sub hnb]
    have : (0 : ℝ) < (mkNat c d T δ).nb := by exact_mod_cast hnbP
    have : (0 : ℝ) < (mkNat c d T δ).D := by exact_mod_cast hDp
    field_simp

  obtain ⟨σ7, e7, v7, r7, n7, c7⟩ := stepR O ω pEps (.mul (.mul (.const c.cE)
    (.mul (.mul (rv pThr) (powT nD nNb)) (.div (.const 1) (powT nOne nTwo)))) (rv pPsi)) σ6
  rw [e7, den_seqs_cons] at hτ
  have hEps : σ7.r pEps = (mkAP c d T G R δ).eps := by
    rw [v7, f_eps]
    simp (disch := decide) only [RE.eval, rv, powT, r6, r5, r4, r3, r2, hThr, hPsi,
      n6, n5, n4, n3, n2, n1, h1, h2, h4, h6, h7]
    rw [hpT _ _ hnbP.ne', hpT _ _ (by norm_num), Real.rpow_neg hT0.le, one_div_div]
    simp only [Nat.cast_one, Nat.cast_ofNat, one_div]

  obtain ⟨σ8, e8, v8, r8, n8, c8⟩ :=
    stepR O ω pMtot (.mul (.mul (.ofNat nT) (.ofNat nNs)) (.ofNat nd)) σ7
  rw [e8, den_seqs_cons] at hτ
  have hMtot : σ8.r pMtot = (T : ℝ) * (mkNat c d T δ).Ns * d := by
    rw [v8]; simp only [RE.eval, n7, n6, n5, n4, n3, n2, n1, h1, h9, h10]

  obtain ⟨σ9, e9, v9, r9, n9, c9⟩ := stepR O ω pTheta (.pow (.mul (.const 2)
    (.add (.log (.mul (.const 4) (rv pMtot))) (.log (.div (.const 1) (rv rDelta))))) nOne nTwo) σ8
  rw [e9, den_seqs_cons] at hτ
  have hTh : σ9.r pTheta = (mkAP c d T G R δ).theta := by
    rw [v9, f_theta]
    simp (disch := decide) only [RE.eval, rv, r8, r7, r6, r5, r4, r3, r2, r1, hMtot, h12,
      n8, n7, n6, n5, n4, n3, n2, n1, h6, h7]
    rw [powG_half]
    have : (0 : ℝ) < (mkNat c d T δ).Ns := by exact_mod_cast hNsP
    have : (0 : ℝ) < d := by exact_mod_cast hd
    rw [logG_of (by positivity), logG_of (by positivity)]

  obtain ⟨σ10, e10, v10, r10, n10, c10⟩ :=
    stepR O ω pSig (.div (.mul (rv pEps) (rv pRb)) (.const 64)) σ9
  rw [e10, den_seqs_cons] at hτ
  have hSig : σ10.r pSig = (mkAP c d T G R δ).sp.sig := by
    rw [v10, f_sig]
    simp (disch := decide) only [RE.eval, rv, r9, r8, r7, r6, r5, r4, hEps, hRb]

  obtain ⟨σ11, e11, v11, r11, n11, c11⟩ := stepR O ω pRho (.mul (.const 2) (rv pR1)) σ10
  rw [e11, den_seqs_cons] at hτ
  have hRho : σ11.r pRho = (mkAP c d T G R δ).sp.rho := by
    rw [v11, f_rho]
    simp (disch := decide) only [RE.eval, rv, r10, r9, r8, r7, r6, r5, r4, r3, hR1]

  obtain ⟨σ12, e12, v12, r12, n12, c12⟩ := stepR O ω pSqd (.pow (.ofNat nd) nOne nTwo) σ11
  rw [e12, den_seqs_cons] at hτ
  have hSqd : σ12.r pSqd = Real.sqrt d := by
    rw [v12]
    simp only [RE.eval, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, h6, h7, h10]
    rw [powG_half]

  obtain ⟨σ13, e13, v13, r13, n13, c13⟩ := stepR O ω pFr (.add (.mul (.ofNat nd)
    (.mul (rv pRho) (rv pRho))) (.mul (.mul (.mul (.const 2) (rv pTheta)) (rv pSqd)) (rv pRho))) σ12
  rw [e13, den_seqs_cons] at hτ
  have hFr : σ13.r pFr = (d : ℝ) * (mkAP c d T G R δ).sp.rho ^ 2 +
      2 * (mkAP c d T G R δ).theta * Real.sqrt d * (mkAP c d T G R δ).sp.rho := by
    rw [v13]
    simp (disch := decide) only [RE.eval, rv, r12, r11, r10, hRho, hTh, hSqd,
      n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, h10]
    ring

  obtain ⟨σ14, e14, v14, r14, n14, c14⟩ :=
    stepR O ω pM (.add (.div (rv pFr) (rv pSig)) (.const 1)) σ13
  rw [e14, den_seqs_cons] at hτ
  have hM : σ14.r pM = (mkAP c d T G R δ).sp.M := by
    rw [v14, f_M]
    simp (disch := decide) only [RE.eval, rv, r13, r12, r11, hFr, hSig]

  obtain ⟨σ15, e15, v15, r15, n15, c15⟩ := stepR O ω pLPhi (.add (.add (.mul (.mul (.const 2)
    (.ofNat nd)) (rv pRho)) (.mul (rv pSqd) (rv pTheta))) (.mul (.mul (rv pM)
    (.add (.ofNat nT) (.const 4))) (.pow (.mul (.const 2) (.ofNat nd)) nOne nTwo))) σ14
  rw [e15, den_seqs_cons] at hτ
  have hLPhi : σ15.r pLPhi = 2 * (d : ℝ) * (mkAP c d T G R δ).sp.rho +
      Real.sqrt d * (mkAP c d T G R δ).theta +
      (mkAP c d T G R δ).sp.M * ((T : ℝ) + 4) * Real.sqrt (2 * (d : ℝ)) := by
    rw [v15]
    simp (disch := decide) only [RE.eval, rv, r14, r13, r12, r11, r10, hRho, hTh, hSqd, hM,
      n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, h1, h6, h7, h10]
    rw [powG_half]

  obtain ⟨σ16, e16, v16, r16, n16, c16⟩ := stepR O ω pStep (.div (.mul (.const 2) (rv pRho))
    (.mul (rv pLPhi) (.pow (.ofNat nK2) nOne nTwo))) σ15
  rw [e16, den_seqs_cons] at hτ
  have hStep : σ16.r pStep = (mkAP c d T G R δ).sp.step := by
    rw [v16, f_step]
    simp (disch := decide) only [RE.eval, rv, r15, r14, r13, r12, hRho, hLPhi,
      n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, h6, h7, h11]
    rw [powG_half]

  obtain ⟨σ17, e17, v17, r17, n17, c17⟩ := stepR O ω pEtaMW (.div (.const 1)
    (.mul (.mul (.const 128) (.add (.ofNat nT) (.const 2))) (.ofNat nT))) σ16
  rw [e17, den_seqs_nil] at hτ
  subst hτ
  have hEtaMW : σ17.r pEtaMW = (mkAP c d T G R δ).etaMW := by
    rw [v17, f_etaMW]
    simp only [RE.eval, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hEtaMW, ?_⟩
  · simp (disch := decide) only [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4,
      r3, r2, hThr]
  · simp (disch := decide) only [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4,
      r3, hR1]
  · simp (disch := decide) only [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4,
      hRb]
  · simp (disch := decide) only [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, hMu]
  · simp (disch := decide) only [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, hEta]
  · simp (disch := decide) only [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, hEps]
  · simp (disch := decide) only [r17, r16, r15, r14, r13, r12, r11, r10, hTh]
  · simp (disch := decide) only [r17, r16, r15, r14, r13, r12, r11, hSig]
  · simp (disch := decide) only [r17, r16, r15, r14, r13, r12, hRho]
  · simp (disch := decide) only [r17, r16, r15, hM]
  · simp (disch := decide) only [r17, hStep]
  · simp only [RE.len, rv, powT] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17
    omega

end NSI.PRPARAM
end

section
open NondualStable.Optimization

namespace NSI.PRPARAM

open NSI

theorem boundA (L T LD LT cp cq D D0 X kSG d : ℕ) (hd : 1 ≤ d) (hX : X = d + T + LD + 1)
    (hL : L ≤ 2 * d + 2) (hLT : LT ≤ 2 * T) (hcp : cp ≤ 2 * D) (hcq : cq ≤ 2 * D)
    (hD : D = D0 * T * L) :
    1024 + 16 * (L + T + cp + cq + LD + LT) ≤ 2 ^ 40 * (D0 + 1) * (kSG + 1) * X ^ 8 := by
  have hX1 : 1 ≤ X := by omega
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX8 : X ^ 2 ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hDb : D ≤ D0 * X * (2 * X) := by
    rw [hD]; apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
  have e1 : 1024 + 16 * (L + T + cp + cq + LD + LT) ≤ 1024 * X ^ 2 + 96 * X ^ 2 +
      128 * (D0 * X ^ 2) := by
    have : D0 * X * (2 * X) = 2 * (D0 * X ^ 2) := by ring
    have h1 : 1 ≤ X ^ 2 := by nlinarith
    omega
  have e2 : 1024 * X ^ 2 + 96 * X ^ 2 + 128 * (D0 * X ^ 2) ≤
      2 ^ 40 * (D0 * X ^ 8) + 2 ^ 40 * X ^ 8 := by
    have : D0 * X ^ 2 ≤ D0 * X ^ 8 := Nat.mul_le_mul_left _ hX8
    omega
  have e3 : 2 ^ 40 * (D0 * X ^ 8) + 2 ^ 40 * X ^ 8 ≤ 2 ^ 40 * (D0 + 1) * (kSG + 1) * X ^ 8 := by
    have : 2 ^ 40 * (D0 + 1) * (kSG + 1) * X ^ 8 =
        2 ^ 40 * (D0 * X ^ 8) + 2 ^ 40 * X ^ 8 + kSG * (2 ^ 40 * (D0 + 1) * X ^ 8) := by ring
    omega
  omega

theorem boundB (d T LD D0 kSG X : ℕ) (hd : 1 ≤ d) (hX : X = d + T + LD + 1) :
    1024 + 64 * (d + T + LD + D0 + 2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 128 * (T + 2) * T) +
      kSG * (9 + 7 * (16 * (T + 1) * (d + 1) * (LD + 1) * (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) *
        (D0 + 1))) ≤ 2 ^ 40 * (D0 + 1) * (kSG + 1) * X ^ 8 := by
  have hX1 : 1 ≤ X := by omega
  have hNs : 2 ^ 20 * d * T ^ 2 * (T + LD + 2) ≤ 2 ^ 20 * X ^ 4 := by
    calc 2 ^ 20 * d * T ^ 2 * (T + LD + 2) ≤ 2 ^ 20 * X * X ^ 2 * X := by
          gcongr <;> omega
      _ = 2 ^ 20 * X ^ 4 := by ring
  have hK : 128 * (T + 2) * T ≤ 128 * X ^ 2 := by
    calc 128 * (T + 2) * T ≤ 128 * X * X := by gcongr <;> omega
      _ = 128 * X ^ 2 := by ring
  have hX4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX1
  have hBIG : 16 * (T + 1) * (d + 1) * (LD + 1) * (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) *
      (D0 + 1) ≤ 2 ^ 25 * ((D0 + 1) * X ^ 7) := by
    calc 16 * (T + 1) * (d + 1) * (LD + 1) * (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) * (D0 + 1)
        ≤ 16 * X * X * X * (2 ^ 21 * X ^ 4) * (D0 + 1) := by gcongr <;> omega
      _ = 2 ^ 25 * ((D0 + 1) * X ^ 7) := by ring
  have p1 : X ≤ X ^ 8 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p2 : X ^ 2 ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p4 : X ^ 4 ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p7 : X ^ 7 ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p0 : 1 ≤ X ^ 8 := Nat.one_le_pow _ _ hX1
  have q1 : D0 ≤ D0 * X ^ 8 := Nat.le_mul_of_pos_right _ p0
  have q2 : kSG * (16 * (T + 1) * (d + 1) * (LD + 1) * (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) *
      (D0 + 1)) ≤ 2 ^ 25 * (kSG * (D0 * X ^ 8)) + 2 ^ 25 * (kSG * X ^ 8) := by
    calc _ ≤ kSG * (2 ^ 25 * ((D0 + 1) * X ^ 7)) := Nat.mul_le_mul_left _ hBIG
      _ ≤ kSG * (2 ^ 25 * ((D0 + 1) * X ^ 8)) := by gcongr
      _ = _ := by ring
  have q3 : kSG ≤ kSG * X ^ 8 := Nat.le_mul_of_pos_right _ p0
  have e1 : kSG * (9 + 7 * (16 * (T + 1) * (d + 1) * (LD + 1) *
      (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) * (D0 + 1))) =
      9 * kSG + 7 * (kSG * (16 * (T + 1) * (d + 1) * (LD + 1) *
      (2 ^ 20 * d * T ^ 2 * (T + LD + 2) + 1) * (D0 + 1))) := by ring
  have e2 : 2 ^ 40 * (D0 + 1) * (kSG + 1) * X ^ 8 = 2 ^ 40 * (kSG * (D0 * X ^ 8)) +
      2 ^ 40 * (D0 * X ^ 8) + 2 ^ 40 * (kSG * X ^ 8) + 2 ^ 40 * X ^ 8 := by ring
  rw [e1, e2]
  omega

section facts
variable (c : Consts) (d T : ℕ) (δ : ℝ)

theorem D0_ge (hc : c.WF) : 2 ≤ c.D0 := by
  have h1 := hc.D0
  have h2 := hc.qr2
  have h3 : (0 : ℝ) ≤ c.D0 := Nat.cast_nonneg _
  have : (2 : ℝ) ≤ c.D0 := by nlinarith
  exact_mod_cast this

theorem L_ge_one : 1 ≤ (mkNat c d T δ).L := by
  show 1 ≤ ⌈Real.log (2 * (d : ℝ) + 2)⌉₊
  rw [Nat.one_le_ceil_iff]
  apply Real.log_pos
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

theorem L_le : (mkNat c d T δ).L ≤ 2 * d + 2 := by
  show ⌈Real.log (2 * (d : ℝ) + 2)⌉₊ ≤ _
  rw [Nat.ceil_le]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * d + 2 by linarith)
  push_cast; linarith

theorem LT_le (hT : 2 ≤ T) : (mkNat c d T δ).LT ≤ 2 * T := by
  show ⌈Real.log (2 * (T : ℝ))⌉₊ ≤ _
  rw [Nat.ceil_le]
  have : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * T by linarith)
  push_cast; linarith

theorem D_eq : (mkNat c d T δ).D = c.D0 * T * (mkNat c d T δ).L := rfl

theorem D_pos (hc : c.WF) (hT : 2 ≤ T) : 0 < (mkNat c d T δ).D := by
  rw [D_eq]
  have := D0_ge c hc
  have := L_ge_one c d T δ
  positivity

theorem na_eq : (mkNat c d T δ).na = ⌊c.pr * ((mkNat c d T δ).D : ℝ)⌋₊ := rfl

theorem na_ge (hc : c.WF) : (mkNat c d T δ).D ≤ (mkNat c d T δ).na := by
  rw [na_eq]
  apply Nat.le_floor
  have := hc.pr1
  have : (0 : ℝ) ≤ (mkNat c d T δ).D := Nat.cast_nonneg _
  nlinarith

theorem nb_ge (hc : c.WF) : (mkNat c d T δ).D ≤ (mkNat c d T δ).nb := by
  show _ ≤ (if c.q2 then 2 * (mkNat c d T δ).D else ⌊c.qr * (mkNat c d T δ).D⌋₊)
  split_ifs
  · omega
  · apply Nat.le_floor
    have := hc.qr1
    have : (0 : ℝ) ≤ (mkNat c d T δ).D := Nat.cast_nonneg _
    nlinarith

theorem nb_le (hc : c.WF) : (mkNat c d T δ).nb ≤ 2 * (mkNat c d T δ).D := by
  show (if c.q2 then 2 * (mkNat c d T δ).D else ⌊c.qr * (mkNat c d T δ).D⌋₊) ≤ _
  split_ifs
  · exact le_rfl
  · have h0 : (0 : ℝ) ≤ (mkNat c d T δ).D := Nat.cast_nonneg _
    have h1 : 0 ≤ c.qr * (mkNat c d T δ).D := by have := hc.qr1; positivity
    have h2 := Nat.floor_le h1
    have h3 := hc.qr2
    have : ((⌊c.qr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ) ≤ ((2 * (mkNat c d T δ).D : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast this

theorem ceil_pr_le (hc : c.WF) : ⌈c.pr * ((mkNat c d T δ).D : ℝ)⌉₊ ≤ 2 * (mkNat c d T δ).D := by
  rw [Nat.ceil_le]
  have h0 : (0 : ℝ) ≤ (mkNat c d T δ).D := Nat.cast_nonneg _
  have := hc.prq; have := hc.qr2
  push_cast; nlinarith

theorem ceil_qr_le (hc : c.WF) : ⌈c.qr * ((mkNat c d T δ).D : ℝ)⌉₊ ≤ 2 * (mkNat c d T δ).D := by
  rw [Nat.ceil_le]
  have h0 : (0 : ℝ) ≤ (mkNat c d T δ).D := Nat.cast_nonneg _
  have := hc.qr2
  push_cast; nlinarith

theorem Ns_pos (hd : 0 < d) (hT : 2 ≤ T) : 0 < (mkNat c d T δ).Ns := by
  show 0 < 2 ^ 20 * d * T ^ 2 * (T + (mkNat c d T δ).LD + 2)
  have : 0 < T := by omega
  positivity

end facts

end NSI.PRPARAM
end

section
open NondualStable.Optimization

namespace NSI.PRPARAM

open NSI

theorem paramsC_eq (c : Consts) : paramsC c = seqs (chA c ++ (chB c ++ (chC ++ chD c))) := rfl

section fields
variable (c : Consts) (d T : ℕ) (G R δ : ℝ)
theorem sp_a : (mkAP c d T G R δ).sp.a = ((mkNat c d T δ).na : ℝ) / (mkNat c d T δ).D := rfl
theorem sp_b : (mkAP c d T G R δ).sp.b = ((mkNat c d T δ).nb : ℝ) / (mkNat c d T δ).D := rfl
theorem sp_s : (mkAP c d T G R δ).sp.s = 1 + 1 / ((mkNat c d T δ).L : ℝ) := rfl
end fields

theorem wN_chD (c : Consts) (y : Fin NN) : (seqs (chD c)).wN y = false := by
  simp [chD, seqs, Cmd.wN]

end NSI.PRPARAM

namespace NSI

theorem paramsC_spec_pf (c : Consts) (hc : c.WF) : ∃ C k : ℕ, ∀ {d : ℕ} (O : Oracle d) (ω : Tape)
    (σ : HState d) (T : ℕ) (G R δ : ℝ), 0 < d → 2 ≤ T → 0 < δ → δ < 1 →
    σ.n nd = d → σ.n nT = T → σ.n nZ = 0 → σ.r rG = G → σ.r rR = R → σ.r rDelta = δ →
    APok (den O ω (paramsC c) σ) (mkAP c d T G R δ) ∧
    (den O ω (paramsC c) σ).clock ≤
      σ.clock + C * (d + T + (mkNat c d T δ).LD + 1) ^ k := by
  refine ⟨4 * (2 ^ 40 * (c.D0 + 1) * (c.kSG + 1)), 8, ?_⟩
  intro d O ω σ T G R δ hd hT hδ _ h1 h2 _ h4 h5 h6
  set X := d + T + (mkNat c d T δ).LD + 1 with hX
  set U := 2 ^ 40 * (c.D0 + 1) * (c.kSG + 1) * X ^ 8 with hU
  have hUA := PRPARAM.boundA (mkNat c d T δ).L T (mkNat c d T δ).LD (mkNat c d T δ).LT
    ⌈c.pr * ((mkNat c d T δ).D : ℝ)⌉₊ ⌈c.qr * ((mkNat c d T δ).D : ℝ)⌉₊ (mkNat c d T δ).D c.D0 X
    c.kSG d hd hX (PRPARAM.L_le c d T δ) (PRPARAM.LT_le c d T δ hT) (PRPARAM.ceil_pr_le c d T δ hc)
    (PRPARAM.ceil_qr_le c d T δ hc) (PRPARAM.D_eq c d T δ)
  have hUB := PRPARAM.boundB d T (mkNat c d T δ).LD c.D0 c.kSG X hd hX
  have hDp := PRPARAM.D_pos c d T δ hc hT
  have hna := PRPARAM.na_ge c d T δ hc
  have hnb := PRPARAM.nb_ge c d T δ hc
  have hnb2 := PRPARAM.nb_le c d T δ hc
  have hL1 := PRPARAM.L_ge_one c d T δ
  have hNsP := PRPARAM.Ns_pos c d T δ hd hT
  rw [PRPARAM.paramsC_eq, PRPARAM.den_seqs_append, PRPARAM.den_seqs_append,
    PRPARAM.den_seqs_append]

  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ :=
    PRPARAM.chA_spec O ω c hc σ T δ U hT hδ h1 h2 h6 hUA
  generalize den O ω (seqs (PRPARAM.chA c)) σ = σA at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 ⊢

  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := PRPARAM.chB_spec O ω c σA T δ U a9 a10 a7 a8 hUB
  have fB : ∀ y, (seqs (PRPARAM.chB c)).wN y = false →
      (den O ω (seqs (PRPARAM.chB c)) σA).n y = σA.n y := fun y hy => den_n O ω hy σA
  have fBr : ∀ y, (seqs (PRPARAM.chB c)).wR y = false →
      (den O ω (seqs (PRPARAM.chB c)) σA).r y = σA.r y := fun y hy => den_r O ω hy σA
  have g1 := fB nOne (by rfl)
  have g2 := fB nTwo (by rfl)
  have g3 := fB nL (by rfl)
  have g4 := fB nD (by rfl)
  have g5 := fB nNa (by rfl)
  have g6 := fB nNb (by rfl)
  have g7 := fB nd (by rfl)
  have g8 := fB nT (by rfl)
  have g9 := fBr rG (by rfl)
  have g10 := fBr rR (by rfl)
  have g11 := fBr rDelta (by rfl)
  clear fB fBr
  generalize den O ω (seqs (PRPARAM.chB c)) σA = σB at b1 b2 b3 b4 b5 b6 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 ⊢

  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := PRPARAM.chC_spec O ω σB (mkNat c d T δ).na
    (mkNat c d T δ).D (mkNat c d T δ).nb (mkNat c d T δ).L (g5.trans a5) (g4.trans a4)
    (g6.trans a6) (g3.trans a3)
  have fC : ∀ y, (seqs PRPARAM.chC).wN y = false →
      (den O ω (seqs PRPARAM.chC) σB).n y = σB.n y := fun y hy => den_n O ω hy σB
  have fCr : ∀ y, (seqs PRPARAM.chC).wR y = false →
      (den O ω (seqs PRPARAM.chC) σB).r y = σB.r y := fun y hy => den_r O ω hy σB
  have m1 := fC nT (by rfl)
  have m2 := fC nD (by rfl)
  have m3 := fC nNa (by rfl)
  have m4 := fC nNb (by rfl)
  have m5 := fC nL (by rfl)
  have m6 := fC nOne (by rfl)
  have m7 := fC nTwo (by rfl)
  have m8 := fC nNs (by rfl)
  have m9 := fC nd (by rfl)
  have m10 := fC nK2 (by rfl)
  have m11 := fC nK1 (by rfl)
  have m12 := fC nMaxit (by rfl)
  have m13 := fC nNsD (by rfl)
  have m14 := fCr rG (by rfl)
  have m15 := fCr rR (by rfl)
  have m16 := fCr rDelta (by rfl)
  clear fC fCr
  generalize den O ω (seqs PRPARAM.chC) σB = σC at k1 k2 k3 k4 k5 k6 k7 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 ⊢

  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13⟩ :=
    PRPARAM.chD_spec O ω c σC T G R δ hT hδ hd hNsP hDp hna hnb
      (m1.trans (g8.trans a10)) (m2.trans (g4.trans a4)) (m3.trans (g5.trans a5))
      (m4.trans (g6.trans a6)) (m5.trans (g3.trans a3)) (m6.trans (g1.trans a1))
      (m7.trans (g2.trans a2)) k2 (m8.trans b1) (m9.trans (g7.trans a9)) (m10.trans b3)
      (m16.trans (g11.trans a13))
  have fD : ∀ y, (den O ω (seqs (PRPARAM.chD c)) σC).n y = σC.n y :=
    fun y => den_n O ω (PRPARAM.wN_chD c y) σC
  have fDG : (den O ω (seqs (PRPARAM.chD c)) σC).r rG = G := by
    rw [den_r O ω (c := seqs (PRPARAM.chD c)) (by rfl) σC, m14, g9, a11, h4]
  have fDR : (den O ω (seqs (PRPARAM.chD c)) σC).r rR = R := by
    rw [den_r O ω (c := seqs (PRPARAM.chD c)) (by rfl) σC, m15, g10, a12, h5]
  generalize den O ω (seqs (PRPARAM.chD c)) σC = σD at d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 fD fDG fDR ⊢

  have fNa : σD.n nNa = (mkNat c d T δ).na := by rw [fD, m3, g5, a5]
  have fD' : σD.n nD = (mkNat c d T δ).D := by rw [fD, m2, g4, a4]
  have fNb : σD.n nNb = (mkNat c d T δ).nb := by rw [fD, m4, g6, a6]
  have fL : σD.n nL = (mkNat c d T δ).L := by rw [fD, m5, g3, a3]
  have fOne : σD.n nOne = 1 := by rw [fD, m6, g1, a1]
  have fTwo : σD.n nTwo = 2 := by rw [fD, m7, g2, a2]
  have fNaMD : σD.n nNaMD = (mkNat c d T δ).na - (mkNat c d T δ).D := by rw [fD, k1]
  have fNbMD : σD.n nNbMD = (mkNat c d T δ).nb - (mkNat c d T δ).D := by rw [fD, k2]
  have fTDM : σD.n nTDMnb = (mkNat c d T δ).D + (mkNat c d T δ).D - (mkNat c d T δ).nb := by
    rw [fD, k3]
  have fLp1 : σD.n nLp1 = (mkNat c d T δ).L + 1 := by rw [fD, k4]
  have fLm1 : σD.n nLm1 = (mkNat c d T δ).L - 1 := by rw [fD, k5]
  have hDr : (0 : ℝ) < (mkNat c d T δ).D := by exact_mod_cast hDp
  have hnar : (0 : ℝ) < (mkNat c d T δ).na := by exact_mod_cast (show 0 < (mkNat c d T δ).na by omega)
  have hnbr : (0 : ℝ) < (mkNat c d T δ).nb := by exact_mod_cast (show 0 < (mkNat c d T δ).nb by omega)
  have hLr : (0 : ℝ) < (mkNat c d T δ).L := by exact_mod_cast (show 0 < (mkNat c d T δ).L by omega)
  refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, d2, d3, d4, d5, d9, d10, d11, d8, d1, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, d6, d12, d7, fDG, fDR, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩

  · rw [fD']; exact hDp
  · rw [fNa, fD', PRPARAM.sp_a]

  · rw [fNa]; omega
  · rw [fNa, fD', PRPARAM.sp_a, one_div_div]

  · rw [fD']; exact hDp
  · rw [fNaMD, fD', PRPARAM.sp_a, Nat.cast_sub hna, sub_div, div_self hDr.ne']

  · rw [fD']; exact hDp
  · rw [fNb, fD', PRPARAM.sp_b]

  · rw [fNb]; omega
  · rw [fNb, fD', PRPARAM.sp_b, one_div_div]

  · rw [fD']; exact hDp
  · rw [fNbMD, fD', PRPARAM.sp_b, Nat.cast_sub hnb, sub_div, div_self hDr.ne']

  · rw [fD']; exact hDp
  · rw [fTDM, fD', PRPARAM.sp_b, Nat.cast_sub (by omega), Nat.cast_add, sub_div, add_div,
      div_self hDr.ne']
    ring

  · rw [fL]; omega
  · rw [fLp1, fL, PRPARAM.sp_s, Nat.cast_add, Nat.cast_one, add_div, div_self hLr.ne', add_comm]

  · rw [fLp1]; omega
  · rw [fLp1, fL, PRPARAM.sp_s, Nat.cast_add, Nat.cast_one]
    field_simp

  · rw [fL]; omega
  · rw [fOne, fL, PRPARAM.sp_s, Nat.cast_one]; ring

  · rw [fL]; omega
  · rw [fLm1, fL, PRPARAM.sp_s, Nat.cast_sub hL1, Nat.cast_one, sub_div, div_self hLr.ne']
    ring

  · rw [fOne]; omega
  · rw [fOne]; norm_num

  · rw [fTwo]; omega
  · rw [fOne, fTwo]; norm_num

  · rw [fD, m10, b3]; rfl

  · rw [fD, k6]; rfl
  · intro h
    have hne : (mkNat c d T δ).na ≠ (mkNat c d T δ).D := by
      have : ((mkNat c d T δ).na == (mkNat c d T δ).D) = false := h
      simpa using this
    refine ⟨by rw [fNaMD]; omega, ?_⟩
    rw [fD', fNaMD, Nat.cast_sub hna]; rfl
  · intro h
    have hne : (mkNat c d T δ).na ≠ (mkNat c d T δ).D := by
      have : ((mkNat c d T δ).na == (mkNat c d T δ).D) = false := h
      simpa using this
    have hr : ((mkNat c d T δ).na : ℝ) - (mkNat c d T δ).D ≠ 0 := by
      have : ((mkNat c d T δ).D : ℝ) < (mkNat c d T δ).na := by
        exact_mod_cast (show (mkNat c d T δ).D < (mkNat c d T δ).na by omega)
      linarith
    refine ⟨by rw [fNaMD]; omega, ?_⟩
    rw [fNa, fNaMD, Nat.cast_sub hna]
    show _ = ((mkNat c d T δ).D : ℝ) / (((mkNat c d T δ).na : ℝ) - (mkNat c d T δ).D) + 1
    rw [div_add_one hr]; congr 1; ring
  · intro h
    have hne : (mkNat c d T δ).na ≠ (mkNat c d T δ).D := by
      have : ((mkNat c d T δ).na == (mkNat c d T δ).D) = false := h
      simpa using this
    have hr : ((mkNat c d T δ).na : ℝ) - (mkNat c d T δ).D ≠ 0 := by
      have : ((mkNat c d T δ).D : ℝ) < (mkNat c d T δ).na := by
        exact_mod_cast (show (mkNat c d T δ).D < (mkNat c d T δ).na by omega)
      linarith
    refine ⟨by rw [fNa]; omega, ?_⟩
    rw [fNa, fNaMD, Nat.cast_sub hna]
    show _ = 1 / (((mkNat c d T δ).D : ℝ) / (((mkNat c d T δ).na : ℝ) - (mkNat c d T δ).D) + 1)
    rw [div_add_one hr, one_div_div]; congr 1; ring

  · rw [fD, m1, g8, a10]; rfl
  · rw [fD, m11, b2]; rfl
  · rw [fD, m8, b1]; rfl
  · rw [fD, m13, b5]; rfl
  · rw [fD, m12, b4]; rfl

  · have hX1 : 1 ≤ X := by omega
    have hP : 1 ≤ X ^ 8 := Nat.one_le_pow _ _ hX1
    have hU1 : 5120 ≤ U := by
      have : 2 ^ 40 * 1 * 1 * 1 ≤ U :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) hP
      omega
    have : 4 * (2 ^ 40 * (c.D0 + 1) * (c.kSG + 1)) * X ^ 8 = 4 * U := by rw [hU]; ring
    rw [this]
    omega

end NSI
end


