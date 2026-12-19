-- Prove2me | solution 1 for NegAdPosition.CoLocate.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T17:02:21.88083+00:00
-- url     : https://prove2.me/submissions/46adeec1-6fae-41c3-8ea6-47f350920fa1

import Mathlib
import Definitions.hex_c6.hex_d6.Def_NegAdPosition_CoLocate_Model

open NegAdPosition.CoLocate

namespace P2Neg

def mk (a b c d : Bool) : Types :=
  ⟨fun i => match i with | .inc => a | .ent => b, fun i => match i with | .inc => c | .ent => d⟩

def eqv : Bool × Bool × Bool × Bool ≃ Types where
  toFun x := mk x.1 x.2.1 x.2.2.1 x.2.2.2
  invFun θ := (θ.P .inc, θ.P .ent, θ.N .inc, θ.N .ent)
  left_inv x := rfl
  right_inv θ := by
    cases θ with
    | mk P N =>
      simp only [mk, Types.mk.injEq]
      constructor <;> funext i <;> cases i <;> rfl

lemma sumT (g : Types → ℝ) : ∑ θ, g θ =
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, g (mk a b c d) := by
  rw [← Fintype.sum_equiv eqv (fun x => g (eqv x)) g (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  rfl

lemma pp_pos {σ r : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (r0 : 0 ≤ r) (r1 : r < 1) (a b : Bool) :
    0 < pairPmf σ r a b := by
  have hs : 0 < 1 - σ := by linarith
  have hr : 0 < 1 - r := by linarith
  cases a <;> cases b <;> simp only [pairPmf]
  · nlinarith [mul_nonneg (mul_nonneg r0 h0.le) hs.le, sq_pos_of_pos hs]
  · exact mul_pos (mul_pos h0 hs) hr
  · exact mul_pos (mul_pos h0 hs) hr
  · nlinarith [mul_nonneg (mul_nonneg r0 h0.le) hs.le, sq_pos_of_pos h0]

lemma post (P : Params) (s : AdStrategy) (x : Loc) (a1 a2 : Ad) (i : Firm) (e M : ℝ)
    (hM : outcomeMass P s x a1 a2 = M) (hM0 : M ≠ 0)
    (hN : ∑ θ, (if s .inc x θ = a1 ∧ s .ent x θ = a2 then prior P x θ else 0) * attr P θ i = e * M) :
    expAttr P (bayes P s x a1 a2) i = e := by
  unfold expAttr bayes
  rw [hM]
  have : ∀ θ, (if s .inc x θ = a1 ∧ s .ent x θ = a2 then prior P x θ else 0) / M * attr P θ i
      = ((if s .inc x θ = a1 ∧ s .ent x θ = a2 then prior P x θ else 0) * attr P θ i) / M := by
    intro θ; ring
  simp only [this, ← Finset.sum_div, hN]
  field_simp


lemma Γ_eq (P : Params) (h : P.γlo < P.γhi) (t : ℝ) (h1 : P.γlo ≤ t) (h2 : t ≤ P.γhi) :
    Γ P t = (t - P.γlo) / (P.γhi - P.γlo) := by
  have hW : 0 < P.γhi - P.γlo := by linarith
  unfold Γ
  have a : 0 ≤ (t - P.γlo) / (P.γhi - P.γlo) := div_nonneg (by linarith) hW.le
  have b : (t - P.γlo) / (P.γhi - P.γlo) ≤ 1 := by rw [div_le_one hW]; linarith
  rw [min_eq_right b, max_eq_right a]

noncomputable def shE (e : Firm → ℝ) : ℝ :=
  if e .inc < e .ent then 1 else if e .ent < e .inc then 0 else 1 / 2

lemma demL (P : Params) (e : Firm → ℝ) :
    demand P .L e .ent = shE e * ((1 - Γ P (-(max (e .inc) (e .ent)))) +
      (1 - Γ P (-(max (e .inc - P.δ) (e .ent - P.δ))))) := by
  unfold demand locDemand shE
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, if_true, sub_zero, reduceCtorEq, if_false]
  split_ifs <;> first | (exfalso; linarith) | ring

lemma eL_pos_pos_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .pos .pos) .inc = P.Pi - P.σB * P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ true true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (pp_pos hsP0 hsP1 hr0.le hr1 true true).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_pos_pos_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .pos .pos) .ent = P.Pi - P.σB * P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ true true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (pp_pos hsP0 hsP1 hr0.le hr1 true true).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_pos_neg_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .pos .neg) .inc = P.Pi - P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ true false * P.σB)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 true false) hsB0).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_pos_neg_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .pos .neg) .ent = -(P.σB + P.ρ * (1 - P.σB)) * P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ true false * P.σB)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 true false) hsB0).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_pos_none_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .pos .none) .inc = P.Pi := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ true false * (1 - P.σB))
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 true false) (by linarith)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_pos_none_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .pos .none) .ent = -(P.σB * (1 - P.ρ)) * P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ true false * (1 - P.σB))
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 true false) (by linarith)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_neg_pos_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .neg .pos) .inc = -(P.σB + P.ρ * (1 - P.σB)) * P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false true * P.σB)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false true) hsB0).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_neg_pos_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .neg .pos) .ent = P.Pi - P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false true * P.σB)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false true) hsB0).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_none_pos_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .none .pos) .inc = -(P.σB * (1 - P.ρ)) * P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false true * (1 - P.σB))
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false true) (by linarith)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_none_pos_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .none .pos) .ent = P.Pi := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false true * (1 - P.σB))
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false true) (by linarith)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_neg_neg_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .neg .neg) .inc = -P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false false * pairPmf P.σB P.ρ true true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false false) (pp_pos hsB0 hsB1 hr0.le hr1 true true)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_neg_neg_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .neg .neg) .ent = -P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false false * pairPmf P.σB P.ρ true true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false false) (pp_pos hsB0 hsB1 hr0.le hr1 true true)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_neg_none_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .neg .none) .inc = 0 := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false false * pairPmf P.σB P.ρ false true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false false) (pp_pos hsB0 hsB1 hr0.le hr1 false true)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_neg_none_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .neg .none) .ent = -P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false false * pairPmf P.σB P.ρ false true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false false) (pp_pos hsB0 hsB1 hr0.le hr1 false true)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_none_neg_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .none .neg) .inc = -P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false false * pairPmf P.σB P.ρ true false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false false) (pp_pos hsB0 hsB1 hr0.le hr1 true false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_none_neg_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .none .neg) .ent = 0 := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false false * pairPmf P.σB P.ρ true false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false false) (pp_pos hsB0 hsB1 hr0.le hr1 true false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_none_none_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .none .none) .inc = 0 := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false false * pairPmf P.σB P.ρ false false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false false) (pp_pos hsB0 hsB1 hr0.le hr1 false false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eL_none_none_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .L .none .none) .ent = 0 := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP P.ρ false false * pairPmf P.σB P.ρ false false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 hr0.le hr1 false false) (pp_pos hsB0 hsB1 hr0.le hr1 false false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring


lemma odL_pos_pos (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (hc : P.A1c) :
    outcomeDemand P (bayes P copnAd) .L .pos .pos .ent = (1/2 : ℝ) * ((1 - (-(P.Pi - P.σB * P.β) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-((P.Pi - P.σB * P.β) - P.δ) - P.γlo) / (P.γhi - P.γlo))) := by
  have e1 := eL_pos_pos_inc P hS
  have e2 := eL_pos_pos_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand
  rw [demL]
  simp only [shE, e1, e2]
  rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), max_self, max_self]
  rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]),
    Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb])]

lemma odL_pos_neg (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (hc : P.A1c) :
    outcomeDemand P (bayes P copnAd) .L .pos .neg .ent = (0 : ℝ) * ((1 - (-(P.Pi - P.β) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-((P.Pi - P.β) - P.δ) - P.γlo) / (P.γhi - P.γlo))) := by
  have e1 := eL_pos_neg_inc P hS
  have e2 := eL_pos_neg_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand
  rw [demL]
  simp only [shE, e1, e2]
  have c : -(P.σB + P.ρ * (1 - P.σB)) * P.β < P.Pi - P.β := by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]
  rw [if_neg (not_lt.2 c.le), if_pos c]
  ring

lemma odL_pos_none (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (hc : P.A1c) :
    outcomeDemand P (bayes P copnAd) .L .pos .none .ent = (0 : ℝ) * ((1 - (-(P.Pi) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-((P.Pi) - P.δ) - P.γlo) / (P.γhi - P.γlo))) := by
  have e1 := eL_pos_none_inc P hS
  have e2 := eL_pos_none_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand
  rw [demL]
  simp only [shE, e1, e2]
  have c : -(P.σB * (1 - P.ρ)) * P.β < P.Pi := by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]
  rw [if_neg (not_lt.2 c.le), if_pos c]
  ring

lemma odL_neg_pos (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (hc : P.A1c) :
    outcomeDemand P (bayes P copnAd) .L .neg .pos .ent = (1 : ℝ) * ((1 - (-(P.Pi - P.β) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-((P.Pi - P.β) - P.δ) - P.γlo) / (P.γhi - P.γlo))) := by
  have e1 := eL_neg_pos_inc P hS
  have e2 := eL_neg_pos_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand
  rw [demL]
  simp only [shE, e1, e2]
  have c : -(P.σB + P.ρ * (1 - P.σB)) * P.β < P.Pi - P.β := by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]
  rw [if_pos c, max_eq_right c.le, max_eq_right (by linarith)]
  rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]),
    Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb])]

lemma odL_none_pos (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (hc : P.A1c) :
    outcomeDemand P (bayes P copnAd) .L .none .pos .ent = (1 : ℝ) * ((1 - (-(P.Pi) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-((P.Pi) - P.δ) - P.γlo) / (P.γhi - P.γlo))) := by
  have e1 := eL_none_pos_inc P hS
  have e2 := eL_none_pos_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand
  rw [demL]
  simp only [shE, e1, e2]
  have c : -(P.σB * (1 - P.ρ)) * P.β < P.Pi := by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]
  rw [if_pos c, max_eq_right c.le, max_eq_right (by linarith)]
  rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]),
    Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb])]

lemma odL_neg_neg (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (hc : P.A1c) :
    outcomeDemand P (bayes P copnAd) .L .neg .neg .ent = (1/2 : ℝ) * ((1 - (-(-P.β) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-((-P.β) - P.δ) - P.γlo) / (P.γhi - P.γlo))) := by
  have e1 := eL_neg_neg_inc P hS
  have e2 := eL_neg_neg_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand
  rw [demL]
  simp only [shE, e1, e2]
  rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), max_self, max_self]
  rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]),
    Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb])]

lemma odL_neg_none (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (hc : P.A1c) :
    outcomeDemand P (bayes P copnAd) .L .neg .none .ent = (0 : ℝ) * ((1 - (-(0) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-((0) - P.δ) - P.γlo) / (P.γhi - P.γlo))) := by
  have e1 := eL_neg_none_inc P hS
  have e2 := eL_neg_none_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand
  rw [demL]
  simp only [shE, e1, e2]
  have c : -P.β < 0 := by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]
  rw [if_neg (not_lt.2 c.le), if_pos c]
  ring

lemma odL_none_neg (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (hc : P.A1c) :
    outcomeDemand P (bayes P copnAd) .L .none .neg .ent = (1 : ℝ) * ((1 - (-(0) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-((0) - P.δ) - P.γlo) / (P.γhi - P.γlo))) := by
  have e1 := eL_none_neg_inc P hS
  have e2 := eL_none_neg_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand
  rw [demL]
  simp only [shE, e1, e2]
  have c : -P.β < 0 := by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]
  rw [if_pos c, max_eq_right c.le, max_eq_right (by linarith)]
  rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]),
    Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb])]

lemma odL_none_none (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (hc : P.A1c) :
    outcomeDemand P (bayes P copnAd) .L .none .none .ent = (1/2 : ℝ) * ((1 - (-(0) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-((0) - P.δ) - P.γlo) / (P.γhi - P.γlo))) := by
  have e1 := eL_none_none_inc P hS
  have e2 := eL_none_none_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand
  rw [demL]
  simp only [shE, e1, e2]
  rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), max_self, max_self]
  rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]),
    Γ_eq P hg _ (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb]) (by nlinarith [(show (1 - P.ρ) * (1 - P.σB) * P.β < P.Pi from hc), hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos (mul_pos hsB0 (sub_pos.2 hr1)) hb, mul_pos hr0 hb, mul_pos (mul_pos hr0 (sub_pos.2 hsB1)) hb])]


lemma eR_neg_neg_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .neg .neg) .inc = P.σP * P.Pi - P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σB 0 true true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (pp_pos hsB0 hsB1 le_rfl zero_lt_one true true).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_neg_neg_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .neg .neg) .ent = P.σP * P.Pi - P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σB 0 true true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (pp_pos hsB0 hsB1 le_rfl zero_lt_one true true).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_pos_neg_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .pos .neg) .inc = P.Pi - P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (P.σP * pairPmf P.σB 0 true false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos hsP0 (pp_pos hsB0 hsB1 le_rfl zero_lt_one true false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_pos_neg_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .pos .neg) .ent = P.σP * P.Pi := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (P.σP * pairPmf P.σB 0 true false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos hsP0 (pp_pos hsB0 hsB1 le_rfl zero_lt_one true false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_neg_pos_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .neg .pos) .inc = P.σP * P.Pi := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (P.σP * pairPmf P.σB 0 false true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos hsP0 (pp_pos hsB0 hsB1 le_rfl zero_lt_one false true)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_neg_pos_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .neg .pos) .ent = P.Pi - P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (P.σP * pairPmf P.σB 0 false true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos hsP0 (pp_pos hsB0 hsB1 le_rfl zero_lt_one false true)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_pos_pos_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .pos .pos) .inc = P.Pi := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 true true * pairPmf P.σB 0 false false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one true true) (pp_pos hsB0 hsB1 le_rfl zero_lt_one false false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_pos_pos_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .pos .pos) .ent = P.Pi := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 true true * pairPmf P.σB 0 false false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one true true) (pp_pos hsB0 hsB1 le_rfl zero_lt_one false false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_pos_none_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .pos .none) .inc = P.Pi := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 true false * (1 - P.σB))
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one true false) (by linarith)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_pos_none_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .pos .none) .ent = -(P.σB * P.β) := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 true false * (1 - P.σB))
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one true false) (by linarith)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_none_pos_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .none .pos) .inc = -(P.σB * P.β) := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 false true * (1 - P.σB))
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one false true) (by linarith)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_none_pos_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .none .pos) .ent = P.Pi := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 false true * (1 - P.σB))
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one false true) (by linarith)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_none_neg_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .none .neg) .inc = -P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 false false * pairPmf P.σB 0 true false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one false false) (pp_pos hsB0 hsB1 le_rfl zero_lt_one true false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_none_neg_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .none .neg) .ent = 0 := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 false false * pairPmf P.σB 0 true false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one false false) (pp_pos hsB0 hsB1 le_rfl zero_lt_one true false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_neg_none_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .neg .none) .inc = 0 := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 false false * pairPmf P.σB 0 false true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one false false) (pp_pos hsB0 hsB1 le_rfl zero_lt_one false true)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_neg_none_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .neg .none) .ent = -P.β := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 false false * pairPmf P.σB 0 false true)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one false false) (pp_pos hsB0 hsB1 le_rfl zero_lt_one false true)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_none_none_inc (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .none .none) .inc = 0 := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 false false * pairPmf P.σB 0 false false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one false false) (pp_pos hsB0 hsB1 le_rfl zero_lt_one false false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring

lemma eR_none_none_ent (P : Params) (hS : P.Standing) :
    expAttr P (bayes P copnAd .R .none .none) .ent = 0 := by
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  apply post _ _ _ _ _ _ _ (pairPmf P.σP 0 false false * pairPmf P.σB 0 false false)
  · simp [outcomeMass, sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf] <;> ring
  · exact (mul_pos (pp_pos hsP0 hsP1 le_rfl zero_lt_one false false) (pp_pos hsB0 hsB1 le_rfl zero_lt_one false false)).ne'
  · simp [sumT, copnAd, mk, Firm.other, prior, corrAt, pairPmf, attr] <;> ring


lemma odR_neg_neg (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (ha : P.A1a)
    (hδ : P.δ < P.Pi + P.σB * P.β) :
    outcomeDemand P (bayes P copnAd) .R .neg .neg .ent = (1 - (-(P.σP * P.Pi - P.β) - P.γlo) / (P.γhi - P.γlo)) := by
  have e1 := eR_neg_neg_inc P hS
  have e2 := eR_neg_neg_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand demand locDemand
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, max_def] <;>
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  (repeat rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb]) (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])]) <;>
  ring

lemma odR_pos_neg (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (ha : P.A1a)
    (hδ : P.δ < P.Pi + P.σB * P.β) :
    outcomeDemand P (bayes P copnAd) .R .pos .neg .ent = (1 - (-(P.σP * P.Pi - P.δ) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-(P.σP * P.Pi) - P.γlo) / (P.γhi - P.γlo)) := by
  have e1 := eR_pos_neg_inc P hS
  have e2 := eR_pos_neg_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand demand locDemand
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, max_def] <;>
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  (repeat rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb]) (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])]) <;>
  ring

lemma odR_neg_pos (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (ha : P.A1a)
    (hδ : P.δ < P.Pi + P.σB * P.β) :
    outcomeDemand P (bayes P copnAd) .R .neg .pos .ent = 0 := by
  have e1 := eR_neg_pos_inc P hS
  have e2 := eR_neg_pos_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand demand locDemand
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, max_def] <;>
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  (repeat rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb]) (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])]) <;>
  ring

lemma odR_pos_pos (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (ha : P.A1a)
    (hδ : P.δ < P.Pi + P.σB * P.β) :
    outcomeDemand P (bayes P copnAd) .R .pos .pos .ent = (1 - (-(P.Pi) - P.γlo) / (P.γhi - P.γlo)) := by
  have e1 := eR_pos_pos_inc P hS
  have e2 := eR_pos_pos_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand demand locDemand
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, max_def] <;>
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  (repeat rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb]) (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])]) <;>
  ring

lemma odR_pos_none (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (ha : P.A1a)
    (hδ : P.δ < P.Pi + P.σB * P.β) :
    outcomeDemand P (bayes P copnAd) .R .pos .none .ent = 0 := by
  have e1 := eR_pos_none_inc P hS
  have e2 := eR_pos_none_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand demand locDemand
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, max_def] <;>
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  (repeat rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb]) (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])]) <;>
  ring

lemma odR_none_pos (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (ha : P.A1a)
    (hδ : P.δ < P.Pi + P.σB * P.β) :
    outcomeDemand P (bayes P copnAd) .R .none .pos .ent = (1 - (-(P.Pi - P.δ) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-(P.Pi) - P.γlo) / (P.γhi - P.γlo)) := by
  have e1 := eR_none_pos_inc P hS
  have e2 := eR_none_pos_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand demand locDemand
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, max_def] <;>
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  (repeat rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb]) (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])]) <;>
  ring

lemma odR_none_neg (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (ha : P.A1a)
    (hδ : P.δ < P.Pi + P.σB * P.β) :
    outcomeDemand P (bayes P copnAd) .R .none .neg .ent = (1 - (-(-P.δ) - P.γlo) / (P.γhi - P.γlo)) + (1 - (-(0) - P.γlo) / (P.γhi - P.γlo)) := by
  have e1 := eR_none_neg_inc P hS
  have e2 := eR_none_neg_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand demand locDemand
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, max_def] <;>
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  (repeat rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb]) (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])]) <;>
  ring

lemma odR_neg_none (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (ha : P.A1a)
    (hδ : P.δ < P.Pi + P.σB * P.β) :
    outcomeDemand P (bayes P copnAd) .R .neg .none .ent = 0 := by
  have e1 := eR_neg_none_inc P hS
  have e2 := eR_neg_none_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand demand locDemand
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, max_def] <;>
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  (repeat rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb]) (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])]) <;>
  ring

lemma odR_none_none (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (ha : P.A1a)
    (hδ : P.δ < P.Pi + P.σB * P.β) :
    outcomeDemand P (bayes P copnAd) .R .none .none .ent = (1 - (-(0) - P.γlo) / (P.γhi - P.γlo)) := by
  have e1 := eR_none_none_inc P hS
  have e2 := eR_none_none_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  unfold outcomeDemand demand locDemand
  simp only [NegAdPosition.CoLocate.dist, position, Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, max_def] <;>
  split_ifs <;> (try (exfalso; nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])) <;>
  (repeat rw [Γ_eq P hg _ (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb]) (by nlinarith [(show (1 - P.σP) * P.Pi + P.δ < P.β from ha), hδ, hA1.1, hA1.2, heq, mul_pos hsB0 hb, mul_pos hsP0 hPi, mul_pos (sub_pos.2 hsP1) hPi, mul_pos (sub_pos.2 hsB1) hb])]) <;>
  ring



open P2Neg

lemma dIp (P : Params) (hS : P.Standing) :
    copnDemand P .R .inc .pos .none = (1 - Γ P (-P.Pi)) + (if -(P.σB * P.β) < P.Pi - P.δ then 1 - Γ P (-(P.Pi - P.δ)) else 0) := by
  have e1 := eR_pos_none_inc P hS
  have e2 := eR_pos_none_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  have hsb := mul_pos hsB0 hb
  simp only [copnDemand, outcomeOf, outcomeDemand, demand, locDemand, NegAdPosition.CoLocate.dist, position,
    Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> first | (exfalso; linarith) | (simp only [max_def]; split_ifs <;> first | (exfalso; linarith) | ring_nf)

lemma dIn (P : Params) (hS : P.Standing) :
    copnDemand P .R .inc .neg .none = (1 - Γ P (-0)) + (if -P.β < -P.δ then 1 - Γ P (-(-P.δ)) else 0) := by
  have e1 := eR_neg_none_inc P hS
  have e2 := eR_neg_none_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  have hsb := mul_pos hsB0 hb
  simp only [copnDemand, outcomeOf, outcomeDemand, demand, locDemand, NegAdPosition.CoLocate.dist, position,
    Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> first | (exfalso; linarith) | (simp only [max_def]; split_ifs <;> first | (exfalso; linarith) | ring_nf)

lemma dEp (P : Params) (hS : P.Standing) :
    copnDemand P .R .ent .pos .none = (if -(P.σB * P.β) < P.Pi - P.δ then 1 - Γ P (-(P.Pi - P.δ)) else 0) + (1 - Γ P (-P.Pi)) := by
  have e1 := eR_none_pos_inc P hS
  have e2 := eR_none_pos_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  have hsb := mul_pos hsB0 hb
  simp only [copnDemand, outcomeOf, outcomeDemand, demand, locDemand, NegAdPosition.CoLocate.dist, position,
    Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> first | (exfalso; linarith) | (simp only [max_def]; split_ifs <;> first | (exfalso; linarith) | ring_nf)

lemma dEn (P : Params) (hS : P.Standing) :
    copnDemand P .R .ent .neg .none = (if -P.β < -P.δ then 1 - Γ P (-(-P.δ)) else 0) + (1 - Γ P (-0)) := by
  have e1 := eR_none_neg_inc P hS
  have e2 := eR_none_neg_ent P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  have hsb := mul_pos hsB0 hb
  simp only [copnDemand, outcomeOf, outcomeDemand, demand, locDemand, NegAdPosition.CoLocate.dist, position,
    Firm.other, e1, e2, reduceCtorEq, if_true, if_false, sub_zero]
  split_ifs <;> first | (exfalso; linarith) | (simp only [max_def]; split_ifs <;> first | (exfalso; linarith) | ring_nf)

end P2Neg

open P2Neg

theorem solution (P : Params) (hS : P.Standing) (hA1 : P.Assumption1) (i : Firm) :
    (copnDemand P .R i .pos .none < copnDemand P .R i .neg .none ↔
        (P.δ < P.β ∧ P.Pi + P.σB * P.β ≤ P.δ)) ∧
      (¬ (P.δ < P.β ∧ P.Pi + P.σB * P.β ≤ P.δ) →
        copnDemand P .R i .neg .none < copnDemand P .R i .pos .none) := by
  have D1 := dIp P hS
  have D2 := dIn P hS
  have D3 := dEp P hS
  have D4 := dEn P hS
  obtain ⟨hd, hPi, hb, hsP0, hsP1, hsB0, hsB1, hr0, hr1, hg, heq⟩ := hS
  obtain ⟨hl, hh⟩ := hA1
  have hW : 0 < P.γhi - P.γlo := by linarith
  set X := (P.γhi - P.γlo)⁻¹ with hXdef
  have hX : 0 < X := inv_pos.2 hW
  have hWW : P.γhi * X - P.γlo * X = 1 := by
    rw [← sub_mul]; exact mul_inv_cancel₀ hW.ne'
  have hsb := mul_pos hsB0 hb
  have hhb : P.δ + P.β < P.γhi := by nlinarith
  have g1 : Γ P (-P.Pi) = -(P.Pi * X) - P.γlo * X := by
    rw [Γ_eq P hg _ (by linarith) (by linarith), div_eq_mul_inv]; ring
  have g2 : Γ P (-0) = - (P.γlo * X) := by
    rw [Γ_eq P hg _ (by linarith) (by linarith), div_eq_mul_inv]; ring
  have g3 : Γ P (-(P.Pi - P.δ)) = P.δ * X - P.Pi * X - P.γlo * X := by
    rw [Γ_eq P hg _ (by linarith) (by linarith), div_eq_mul_inv]; ring
  have g4 : Γ P (-(-P.δ)) = P.δ * X - P.γlo * X := by
    rw [Γ_eq P hg _ (by linarith) (by linarith), div_eq_mul_inv]; ring
  have k4 : P.δ * X + P.β * X < P.γhi * X := by
    have := mul_lt_mul_of_pos_right hhb hX; linarith [add_mul P.δ P.β X]
  have k5 : 0 < P.σB * P.β * X := mul_pos hsb hX
  have k1 : 0 < P.Pi * X := mul_pos hPi hX
  have k3 : 0 < P.β * X := mul_pos hb hX
  cases i
  · rw [D1, D2, g1, g2, g3, g4]
    split_ifs with c1 c2
    · refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => ?_⟩
      · exfalso; linarith
      · exfalso; linarith [h.2]
      · linarith
    · refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => ?_⟩
      · exfalso; linarith
      · exfalso; linarith [h.2]
      · linarith
    · have F1 : P.δ * X < P.β * X := mul_lt_mul_of_pos_right (by linarith) hX
      have F2 : P.Pi * X + P.σB * P.β * X ≤ P.δ * X := by
        have := mul_le_mul_of_nonneg_right (show P.Pi + P.σB * P.β ≤ P.δ by linarith) hX.le
        linarith [add_mul P.Pi (P.σB * P.β) X]
      refine ⟨⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => by linarith⟩, fun h => ?_⟩
      exfalso; exact h ⟨by linarith, by linarith⟩
    · refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => ?_⟩
      · exfalso; linarith
      · exfalso; linarith [h.1]
      · linarith
  · rw [D3, D4, g1, g2, g3, g4]
    split_ifs with c1 c2
    · refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => ?_⟩
      · exfalso; linarith
      · exfalso; linarith [h.2]
      · linarith
    · refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => ?_⟩
      · exfalso; linarith
      · exfalso; linarith [h.2]
      · linarith
    · have F1 : P.δ * X < P.β * X := mul_lt_mul_of_pos_right (by linarith) hX
      have F2 : P.Pi * X + P.σB * P.β * X ≤ P.δ * X := by
        have := mul_le_mul_of_nonneg_right (show P.Pi + P.σB * P.β ≤ P.δ by linarith) hX.le
        linarith [add_mul P.Pi (P.σB * P.β) X]
      refine ⟨⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => by linarith⟩, fun h => ?_⟩
      exfalso; exact h ⟨by linarith, by linarith⟩
    · refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => ?_⟩
      · exfalso; linarith
      · exfalso; linarith [h.1]
      · linarith
