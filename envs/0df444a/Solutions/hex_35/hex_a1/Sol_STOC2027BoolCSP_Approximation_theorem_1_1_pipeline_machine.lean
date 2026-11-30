-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.theorem_1_1_pipeline_machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:23:07.307221+00:00
-- url     : https://prove2.me/submissions/7d3d829c-bb54-440a-b917-4b4aa9d5b59f

import Theorems.hex_99.hex_38.Thm_HypergraphUnreliability_FPRAS_coin_bridge
import Theorems.hex_24.hex_27.Thm_STOC2027BoolCSP_Approximation_Raw_pipeline_polytime

open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw

namespace STOC2027BoolCSP.Approximation.PMSketch

/-- The Turing machine of a coin machine of the coin bridge, viewed as a coin machine here. -/
def toCoin (M : HypergraphUnreliability.FPRAS.CoinMachine) : CoinMachine where
  tm := M.tm
  finiteAlphabet := M.finiteAlphabet
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  kCoin := M.kCoin
  coin_ne_input := M.coin_ne_input
  coin_ne_output := M.coin_ne_output
  coinAlphabet := M.coinAlphabet

lemma toCoin_haltsWithin (M : HypergraphUnreliability.FPRAS.CoinMachine)
    {input tape out : List Bool} {T : ℕ} (h : M.RunsWithin input tape T out) :
    (toCoin M).HaltsWithin input tape T out := by
  obtain ⟨s, c, hs, hcfg, hl, hout, _⟩ := h
  exact ⟨s, c, hs, hcfg, hl, hout⟩

lemma haltsWithin_mono {M : CoinMachine} {input tape out : List Bool} {T T' : ℕ}
    (h : M.HaltsWithin input tape T out) (hT : T ≤ T') : M.HaltsWithin input tape T' out := by
  obtain ⟨s, c, hs, h1, h2, h3⟩ := h
  exact ⟨s, c, hs.trans hT, h1, h2, h3⟩

lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end STOC2027BoolCSP.Approximation.PMSketch

open STOC2027BoolCSP.Approximation.PMSketch in
theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (Q : Polynomial ℕ),
      ∀ (I : Instance) (ε : ℚ), I.IsMaxkCSP k → 0 < ε →
        ∀ s : Fin ((randPoly k).eval (1 + (requestCode I ε).length + precBits ε)) → Bool,
          Mach.HaltsWithin (requestCode I ε) (List.ofFn s)
            (Q.eval (1 + (requestCode I ε).length + precBits ε))
            (pipelineOut k (fun C τ => SDPSolver.sdpSolve C τ) (scoreFactor k)
              Sampler.sampleOut I ε (List.ofFn s)) := by
  obtain ⟨B, F, h1, h3, hBF⟩ := pipeline_polytime k hk
  obtain ⟨M, p, hM⟩ := HypergraphUnreliability.FPRAS.coin_bridge B F h1 h3
  refine ⟨toCoin M, p.comp (Polynomial.X + randPoly k), fun I ε hI hε s => ?_⟩
  obtain ⟨hB, hF⟩ := hBF I ε hI hε
  have hlen : (List.ofFn s).length = B (requestCode I ε) := by rw [List.length_ofFn, hB]
  have hrun := hM (requestCode I ε) (List.ofFn s) hlen.ge
  rw [List.take_of_length_le hlen.le, hF _ hlen] at hrun
  refine haltsWithin_mono (toCoin_haltsWithin M hrun) ?_
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, hB]
  exact eval_mono p (by omega)
