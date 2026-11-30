-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:40:30.610199+00:00
-- url     : https://prove2.me/submissions/45363085-b501-4345-982e-05cc2da22165

import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Definitions.hex_fe.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_SmoothClassInFiniteOrder
import Theorems.hex_8e.hex_a7.Thm_PI_ComplexConjugateDerivative_good_comp
import Theorems.hex_a2.hex_f7.Thm_PI_ComplexConjugateDerivative_good_sum
import Theorems.hex_61.hex_d3.Thm_PI_ComplexConjugateDerivative_ss_ev
import Theorems.hex_96.hex_5c.Thm_PI_ComplexConjugateDerivative_D_letter
import Theorems.hex_86.hex_6d.Thm_PI_ComplexConjugateDerivative_ss_D


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PI.ComplexConjugateDerivative
theorem _root_.solution {N : ℕ} (e : Fin N → B.Mat k r) (c : Fin N → B.Mat k r → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ i, B.inLie k r (e i)) (hc : ∀ X, B.inLie k r X → X = ∑ i, c i X • e i) :
    ∀ (ks : List Bool) (xs : List (B.Mat k r)), xs.length = ks.length →
      (∀ X ∈ xs, B.inLie k r X ∧ ∀ i, |c i X| ≤ K) →
      ∀ (Φ : (B.Mat k r → E) → (B.Mat k r → E)), Good Φ → ∀ f, SS k r f → ∀ g ∈ B.GV k r,
        ‖Φ (ev ks xs f) g‖ ≤ K ^ xs.length * bsum e ks (fun β => ‖Φ (ev ks β f) g‖) := by
  intro ks
  induction ks with
  | nil =>
    intro xs hlen _ Φ _ f _ g _
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this
    simp [ev, bsum]
  | cons b ks ih =>
    intro xs hlen hxs Φ hΦ f hf g hg
    cases xs with
    | nil => simp at hlen
    | cons X xs =>
      have hlen' : xs.length = ks.length := by simpa using hlen
      have hX := hxs X List.mem_cons_self
      have hxs' : ∀ Y ∈ xs, B.inLie k r Y ∧ ∀ i, |c i Y| ≤ K :=
        fun Y hY => hxs Y (List.mem_cons_of_mem _ hY)
      have hh : SS k r (ev ks xs f) := ss_ev ks xs (fun Y hY => (hxs' Y hY).1) hf
      have hexp : ∀ g' ∈ B.GV k r,
          D b X (ev ks xs f) g' = (∑ i, c i X • D b (e i) (ev ks xs f)) g' := by
        intro g' hg'
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply]
        exact D_letter hh hg' he hX.1 (hc X hX.1)
      have step1 : Φ (ev (b :: ks) (X :: xs) f) g = ∑ i, c i X • Φ (D b (e i) (ev ks xs f)) g := by
        show Φ (D b X (ev ks xs f)) g = _
        rw [hΦ.1 _ _ hexp g hg]
        exact good_sum hΦ _ _ (fun i => ss_D hh (he i)) hg
      rw [step1]
      calc ‖∑ i, c i X • Φ (D b (e i) (ev ks xs f)) g‖
          ≤ ∑ i, ‖c i X • Φ (D b (e i) (ev ks xs f)) g‖ := norm_sum_le _ _
        _ ≤ ∑ i, K * (K ^ xs.length * bsum e ks (fun β => ‖Φ (D b (e i) (ev ks β f)) g‖)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hX.2 i)
            (ih xs hlen' hxs' (fun f' => Φ (D b (e i) f')) (good_comp hΦ (he i)) f hf g hg)
            (norm_nonneg _) hK
        _ = K ^ (X :: xs).length * bsum e (b :: ks) (fun β => ‖Φ (ev (b :: ks) β f) g‖) := by
          rw [List.length_cons]
          simp only [bsum, ev]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
end PI.ComplexConjugateDerivative
