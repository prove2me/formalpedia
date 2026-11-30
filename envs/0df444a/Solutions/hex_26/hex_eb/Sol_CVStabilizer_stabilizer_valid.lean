-- Prove2me | solution 1 for CVStabilizer.stabilizer_valid
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:33:03.911801+00:00
-- url     : https://prove2.me/submissions/72df2625-1f1d-448b-a542-7a19856b1d4c

import Definitions.hex_d7.hex_7e.Def_CVStabilizer_Weyl
open CVStabilizer

private theorem swapForm {n : ℕ} (a b : PhaseSpace n) : omega n a b = -omega n b a := by
  simp only [omega_apply, ← Finset.sum_neg_distrib, neg_sub]

private theorem productLaw {n : ℕ} (v w : PhaseSpace n) :
    weyl v ∘ weyl w =
      (fun ψ => Complex.exp (((Real.pi * omega n v w / 2 : ℝ) : ℂ) * Complex.I) • ψ)
        ∘ weyl (v + w) := by
  funext ψ t
  simp only [weyl, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    add_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 2
  simp only [omega_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp_rw [mul_comm (w.2 _) (v.1 _)]
  ring
private theorem weylZero (n : ℕ) : weyl (0 : PhaseSpace n) = id := by
  funext ψ t
  simp [weyl]

private theorem omegaSelf {n : ℕ} (w : PhaseSpace n) : omega n w w = 0 := by simp [omega_apply]

private theorem inverseLaw {n : ℕ} (w : PhaseSpace n) : weyl w ∘ weyl (-w) = id := by
  rw [productLaw, map_neg, omegaSelf, neg_zero, add_neg_cancel, weylZero]
  simp
  rfl

private theorem phaseKernel {n : ℕ} (v : PhaseSpace n) (c : ℂ)
    (hc : ∀ (ψ : (Fin n → ℝ) → ℂ) t, c * weyl v ψ t = ψ t) : v = 0 ∧ c = 1 := by
  classical
  have hp : v.1 = 0 := by
    by_contra h
    have htest := hc (fun t => if t = 0 then 1 else 0) 0
    simp [weyl, h] at htest
  have phase : c = 1 := by simpa [weyl, hp] using hc (fun _ => 1) 0
  refine ⟨Prod.ext hp ?_, phase⟩
  funext j
  change v.2 j = 0
  by_contra hj
  have ht := hc (fun _ => 1) (Pi.single j (v.2 j)⁻¹)
  simp [phase, weyl, hp, Pi.single_apply, mul_ite, hj, Complex.exp_pi_mul_I] at ht
  norm_num at ht

private theorem faithful {n : ℕ} : Function.Injective (weyl (n := n)) := by
  intro v w h
  have hi : weyl v ∘ weyl (-w) = id := by rw [h, inverseLaw]
  rw [productLaw] at hi
  have test := phaseKernel (v + -w) _ (fun ψ t => congrFun (congrFun hi ψ) t)
  exact sub_eq_zero.mp test.1

private theorem spanIso {n k : ℕ} (u : Fin k → PhaseSpace n)
    (hiso : ∀ i j, omega n (u i) (u j) = 0) :
    let W := Submodule.span ℝ (Set.range u)
    W ≤ (omega n).orthogonal W := by
  intro W
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨j, rfl⟩ := hv; exact hiso j i
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, zero_add]
  | smul r v _ h => simp only [map_smul, LinearMap.smul_apply, h, smul_zero]

theorem solution (n k : ℕ) (u : Fin k → PhaseSpace n)
    (hiso : ∀ i j, omega n (u i) (u j) = 0) :
    let W : Submodule ℝ (PhaseSpace n) := Submodule.span ℝ (Set.range u)
    (∀ w ∈ W, ∀ w' ∈ W, weyl w ∘ weyl w' = weyl (w + w')) ∧
    (∀ w ∈ W, ∀ w' ∈ W, weyl w ∘ weyl w' = weyl w' ∘ weyl w) ∧
    weyl (0 : PhaseSpace n) = id ∧
    Function.Injective (weyl (n := n)) ∧
    (∀ v : PhaseSpace n, weyl v ≠ fun ψ => -ψ) := by
  intro W
  have prod (w : PhaseSpace n) (hw : w ∈ W) (z : PhaseSpace n) (hz : z ∈ W) :
      weyl w ∘ weyl z = weyl (w + z) := by
    rw [productLaw, spanIso u hiso hz w hw]
    simp [Function.comp_def]
  refine ⟨prod, fun w hw z hz => ?_, weylZero n, faithful, ?_⟩
  · rw [prod w hw z hz, prod z hz w hw, add_comm]
  · intro v h
    have hker := phaseKernel v (-1) (fun ψ t => by simp [h])
    norm_num at hker
