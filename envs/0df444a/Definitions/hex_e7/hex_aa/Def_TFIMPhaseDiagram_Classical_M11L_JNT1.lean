-- Prove2me | Definitions.hex_e7.hex_aa.Def_TFIMPhaseDiagram_Classical_M11L_JNT1
-- name    : TFIMPhaseDiagram_Classical_M11L_JNT1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:23:59.921574+00:00
-- url     : https://prove2.me/theorems/e7aa82d0-82e8-4d99-8bb7-c63e8d637a06
-- title:
--   Theorem 11 program verification, module JNT1
-- statement:
--   Library module `JNT1` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Mathlib

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
noncomputable section

/-! Generic: functions of an i.i.d. sequence reading disjoint windows are independent. -/

namespace TFIMPhaseDiagram.Classical.JNT

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

lemma win_sep {τ : ℕ → ℕ} {T : ℕ} (hτ : ∀ c, τ c + T ≤ τ (c + 1)) :
    ∀ c d, c < d → τ c + T ≤ τ d := by
  intro c d hcd
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hcd with h | h
    · have := ih h; have := hτ d; omega
    · subst h; exact hτ c

lemma win_inj {N T : ℕ} {τ : ℕ → ℕ} (hτ : ∀ c, τ c + T ≤ τ (c + 1)) :
    Function.Injective (fun p : Fin N × Fin T => τ p.1 + p.2) := by
  rintro ⟨c, s⟩ ⟨d, s'⟩ h
  simp only at h
  have hs := s.isLt; have hs' := s'.isLt
  rcases lt_trichotomy (c : ℕ) d with hcd | hcd | hcd
  · have := win_sep hτ _ _ hcd; omega
  · have hc : c = d := Fin.ext hcd
    subst hc
    have : (s : ℕ) = s' := by omega
    rw [Fin.ext this]
  · have := win_sep hτ _ _ hcd; omega

lemma block_indep (N T : ℕ) (τ : ℕ → ℕ) (hτ : ∀ c, τ c + T ≤ τ (c + 1)) :
    iIndepFun (fun (c : Fin N) (ω : ℕ → X) => fun s : Fin T => ω (τ c + s))
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  have hm : ∀ c : Fin N, Measurable (fun (ω : ℕ → X) => fun s : Fin T => ω (τ c + s)) :=
    fun c => measurable_pi_lambda _ (fun s => measurable_pi_apply _)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have hL : (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun ω (c : Fin N) => fun s : Fin T => ω (τ c + s)) =
      ((Measure.infinitePi (fun _ : ℕ => μ)).map
        (fun ω (p : Fin N × Fin T) => ω (τ p.1 + p.2))).map (MeasurableEquiv.curry (Fin N) (Fin T) X) := by
    rw [Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
    rfl
  rw [hL, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) (win_inj hτ)]
  rw [Measure.infinitePi_map_curry (fun (_ : Fin N) (_ : Fin T) => μ)]
  congr 1
  funext c
  exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) (f := fun s : Fin T => τ c + s)
    (fun a b h => Fin.ext (by simpa using h))).symm

/-- joint law of window functions -/
lemma joint_of_windows {N T : ℕ} (τ : ℕ → ℕ) (hτ : ∀ c, τ c + T ≤ τ (c + 1)) (x0 : X)
    {β : Fin N → Type} [∀ c, MeasurableSpace (β c)] (f : ∀ c, (ℕ → X) → β c) (hf : ∀ c, Measurable (f c))
    (hw : ∀ (c : Fin N) (ω ω' : ℕ → X), (∀ s, τ c ≤ s → s < τ c + T → ω s = ω' s) → f c ω = f c ω') :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω (c : Fin N) => f c ω) =
      Measure.pi (fun c => (Measure.infinitePi (fun _ : ℕ => μ)).map (f c)) := by
  classical
  let fill : Fin N → (Fin T → X) → (ℕ → X) := fun c y s =>
    if h : τ c ≤ s ∧ s < τ c + T then y ⟨s - τ c, by omega⟩ else x0
  have hfill : ∀ c, Measurable (fill c) := by
    intro c
    refine measurable_pi_lambda _ (fun s => ?_)
    by_cases h : τ c ≤ s ∧ s < τ c + T
    · simp only [fill, h, and_self, dite_true]; exact measurable_pi_apply _
    · simp only [fill, h, dite_false]; exact measurable_const
  have hI := (block_indep μ N T τ hτ).comp (fun c => f c ∘ fill c) (fun c => (hf c).comp (hfill c))
  have heq : (fun c => (f c ∘ fill c) ∘ (fun (ω : ℕ → X) => fun s : Fin T => ω (τ c + s))) = f := by
    funext c ω
    simp only [Function.comp]
    apply hw
    intro s h1 h2
    simp only [fill, h1, h2, and_self, dite_true]
    congr 1; omega
  rw [heq] at hI
  exact hI.map_fun_eq_pi_map (fun c => (hf c).aemeasurable)

end TFIMPhaseDiagram.Classical.JNT


