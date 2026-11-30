-- Prove2me | solution 1 for YieldPostpone.Pricing.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-10-23T05:17:03.010809+00:00
-- url     : https://prove2.me/submissions/2a6adc08-62bf-4ce0-9923-2c2e0addb3f9

import Mathlib
import Definitions.hex_cc.hex_f3.Def_YieldPostpone_Pricing_Setting
import Definitions.hex_89.hex_ae.Def_YieldPostpone_Interplay_Setting
import Theorems.hex_2b.hex_05.Thm_YieldPostpone_Interplay_lemma_1

namespace YP5B
open YieldPostpone

def tP (P : Pricing.Params) : Interplay.Params := ⟨P.a, P.b, P.α, P.θ⟩

def tS : Pricing.Scenario → Interplay.Scenario
  | .OA => .OA
  | .OR => .OR
  | .DA => .DA
  | .DR => .DR

def tσ (σ : Pricing.Profile) : Interplay.Profile := ⟨σ.w, σ.Q, σ.q, σ.p, σ.pr⟩

/-- Back-translation of an Interplay profile; under pay-by-order the production map is
replaced by the identity order `Q w q = q` everywhere. -/
def bσ (k : Pricing.Scenario) (τ : Interplay.Profile) : Pricing.Profile :=
  if k.byDelivery then ⟨τ.w, τ.Q, τ.q, τ.p, τ.pr⟩ else ⟨τ.w, fun _ q => q, τ.q, τ.p, τ.pr⟩

lemma spe_to (P : Pricing.Params) (c : ℝ) (k : Pricing.Scenario) (σ : Pricing.Profile)
    (h : Pricing.IsSPE P c k σ) : Interplay.IsSPE (tP P) c (tS k) (tσ σ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases k
  · exact ⟨fun w q _ _ => ⟨fun hd => absurd hd (by decide), fun _ => h1 rfl w q⟩,
      fun hr => absurd hr (by decide), h4, h5, h6⟩
  · exact ⟨fun w q _ _ => ⟨fun hd => absurd hd (by decide), fun _ => h1 rfl w q⟩,
      h3, h4, h5, h6⟩
  · exact ⟨fun w q hw hq => ⟨fun _ => h2 rfl w q hw hq, fun hd => absurd hd (by decide)⟩,
      fun hr => absurd hr (by decide), h4, h5, h6⟩
  · exact ⟨fun w q hw hq => ⟨fun _ => h2 rfl w q hw hq, fun hd => absurd hd (by decide)⟩,
      h3, h4, h5, h6⟩

lemma spe_from (P : Pricing.Params) (c : ℝ) (k : Pricing.Scenario) (τ : Interplay.Profile)
    (h : Interplay.IsSPE (tP P) c (tS k) τ) : Pricing.IsSPE P c k (bσ k τ) := by
  obtain ⟨h1, h3, h4, h5, h6⟩ := h
  cases k
  · -- OA
    have hQ : ∀ w q, Interplay.wAdm (tP P) c .OA w → 0 ≤ q → τ.Q w q = q :=
      fun w q hw hq => (h1 w q hw hq).2 rfl
    have hR : ∀ w q' p', Interplay.wAdm (tP P) c .OA w → 0 ≤ q' →
        Pricing.retailerProfit P .OA (bσ .OA τ) w q' p' =
          Interplay.retailerProfit (tP P) .OA τ w q' p' := by
      intro w q' p' hw hq
      simp only [Pricing.retailerProfit, Interplay.retailerProfit, bσ, hQ w q' hw hq]
      rfl
    refine ⟨fun _ w q => rfl, fun hd => absurd hd (by decide),
      fun hr => absurd hr (by decide), ?_, h5, ?_⟩
    · intro w hw
      obtain ⟨a1, a2, a3⟩ := h4 w hw
      refine ⟨a1, a2, fun q' p' hq hp => ?_⟩
      exact ((hR w q' p' hw hq).trans_le (a3 q' p' hq hp)).trans_eq
        (hR w (τ.q w) (τ.p w) hw a1).symm
    · intro w' hw'
      have e1 : Pricing.supplierValue P c .OA (bσ .OA τ) w' =
          Interplay.supplierValue (tP P) c .OA τ w' := by
        simp only [Pricing.supplierValue, Interplay.supplierValue, bσ,
          hQ w' _ hw' (h4 w' hw').1]
        rfl
      have e2 : Pricing.supplierValue P c .OA (bσ .OA τ) (bσ .OA τ).w =
          Interplay.supplierValue (tP P) c .OA τ τ.w := by
        simp only [Pricing.supplierValue, Interplay.supplierValue, bσ,
          hQ τ.w _ h5 (h4 τ.w h5).1]
        rfl
      rw [e1, e2]; exact h6 w' hw'
  · -- OR
    have hQ : ∀ w q, Interplay.wAdm (tP P) c .OR w → 0 ≤ q → τ.Q w q = q :=
      fun w q hw hq => (h1 w q hw hq).2 rfl
    have hR : ∀ w q' p', Interplay.wAdm (tP P) c .OR w → 0 ≤ q' →
        Pricing.retailerProfit P .OR (bσ .OR τ) w q' p' =
          Interplay.retailerProfit (tP P) .OR τ w q' p' := by
      intro w q' p' hw hq
      simp only [Pricing.retailerProfit, Interplay.retailerProfit, bσ, hQ w q' hw hq]
      rfl
    refine ⟨fun _ w q => rfl, fun hd => absurd hd (by decide),
      h3, ?_, h5, ?_⟩
    · intro w hw
      obtain ⟨a1, a2, a3⟩ := h4 w hw
      refine ⟨a1, a2, fun q' p' hq hp => ?_⟩
      exact ((hR w q' p' hw hq).trans_le (a3 q' p' hq hp)).trans_eq
        (hR w (τ.q w) (τ.p w) hw a1).symm
    · intro w' hw'
      have e1 : Pricing.supplierValue P c .OR (bσ .OR τ) w' =
          Interplay.supplierValue (tP P) c .OR τ w' := by
        simp only [Pricing.supplierValue, Interplay.supplierValue, bσ,
          hQ w' _ hw' (h4 w' hw').1]
        rfl
      have e2 : Pricing.supplierValue P c .OR (bσ .OR τ) (bσ .OR τ).w =
          Interplay.supplierValue (tP P) c .OR τ τ.w := by
        simp only [Pricing.supplierValue, Interplay.supplierValue, bσ,
          hQ τ.w _ h5 (h4 τ.w h5).1]
        rfl
      rw [e1, e2]; exact h6 w' hw'
  · exact ⟨fun hd => absurd hd (by decide), fun _ w q hw hq => (h1 w q hw hq).1 rfl,
      fun hr => absurd hr (by decide), h4, h5, h6⟩
  · exact ⟨fun hd => absurd hd (by decide), fun _ w q hw hq => (h1 w q hw hq).1 rfl,
      h3, h4, h5, h6⟩

lemma piR_eq (P : Pricing.Params) (c : ℝ) (k : Pricing.Scenario) (σ : Pricing.Profile) :
    Pricing.piR P k σ = Interplay.piR (tP P) c (tS k) (tσ σ) := by
  cases k <;> rfl

lemma piS_eq (P : Pricing.Params) (c : ℝ) (k : Pricing.Scenario) (σ : Pricing.Profile) :
    Pricing.piS P c k σ = Interplay.piS (tP P) c (tS k) (tσ σ) := by
  cases k <;> rfl

lemma CS_eq (P : Pricing.Params) (c : ℝ) (k : Pricing.Scenario) (σ : Pricing.Profile) :
    Pricing.CS P k σ = Interplay.CS (tP P) c (tS k) (tσ σ) := by
  cases k <;> rfl

lemma outcome_eq (P : Pricing.Params) (c : ℝ) (k : Pricing.Scenario) (σ : Pricing.Profile) :
    Pricing.outcome P c k σ = (Interplay.piR (tP P) c (tS k) (tσ σ),
      Interplay.piS (tP P) c (tS k) (tσ σ), Interplay.CS (tP P) c (tS k) (tσ σ)) := by
  simp only [Pricing.outcome, piR_eq P c, piS_eq P c, CS_eq P c]

lemma cOA2_eq (P : Pricing.Params) : Pricing.cOA2 P = Interplay.cOA2 (tP P) := by
  simp only [Pricing.cOA2, Interplay.cOA2, Pricing.what, Interplay.what, Pricing.μ,
    Interplay.μ, tP]

end YP5B

open YieldPostpone.Pricing

theorem solution (P : Params) (hP : P.Valid) :
    cOA1 P < cOA2 P ∧ cOA2 P < P.a * μ P / P.b ∧
    ∀ c : ℝ, 0 < c → c < P.a * μ P / P.b →
      (∃ σ : Profile, IsSPE P c .OA σ) ∧
      ∀ σ : Profile, IsSPE P c .OA σ →
        (c < max 0 (cOA1 P) →
          outcome P c .OA σ =
            ((P.a * P.α - P.b * c) ^ 2 / (16 * P.b * P.α ^ 2),
             (P.a * P.α - P.b * c) ^ 2 / (8 * P.b * P.α ^ 2),
             (P.a * P.α - P.b * c) ^ 2 / (32 * P.b * P.α ^ 2))) ∧
        (max 0 (cOA1 P) < c → c < max 0 (cOA2 P) →
          outcome P c .OA σ =
            ((P.a * P.α - P.b * what P) ^ 2 / (4 * P.b * P.α ^ 2),
             (P.a * P.α - P.b * what P) * (what P - c) / (2 * P.α ^ 2),
             (P.a * P.α - P.b * what P) ^ 2 / (8 * P.b * P.α ^ 2))) ∧
        (max 0 (cOA2 P) < c →
          outcome P c .OA σ =
            ((P.a * μ P - P.b * c) ^ 2 / (16 * P.b * μ P),
             (P.a * μ P - P.b * c) ^ 2 / (8 * P.b * μ P),
             (P.a * μ P - P.b * c) ^ 2 * (P.α * (2 - P.α) * (1 - P.θ) + P.θ) /
               (32 * P.b * μ P ^ 2))) := by
  obtain ⟨H0, H1, H⟩ := YieldPostpone.Interplay.lemma_1 (YP5B.tP P) hP
  rw [YP5B.cOA2_eq P]
  refine ⟨H0, H1, fun c hc hc' => ?_⟩
  have H := H c hc hc'
  refine ⟨?_, fun σ hσ => ?_⟩
  · obtain ⟨τ, hτ⟩ := H.1
    exact ⟨YP5B.bσ .OA τ, YP5B.spe_from P c .OA τ hτ⟩
  · obtain ⟨h1, h2, h3⟩ := H.2 (YP5B.tσ σ) (YP5B.spe_to P c .OA σ hσ)
    rw [YP5B.outcome_eq P c]
    simp only [Prod.mk.injEq]
    exact ⟨h1, h2, h3⟩
