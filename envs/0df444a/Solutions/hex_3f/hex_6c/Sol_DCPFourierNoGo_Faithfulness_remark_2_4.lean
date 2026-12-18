-- Prove2me | solution 1 for DCPFourierNoGo.Faithfulness.remark_2_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:55:29.881639+00:00
-- url     : https://prove2.me/submissions/4c11acd9-aeb4-4561-85f6-4782aaf53142

import Mathlib
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM
import Definitions.hex_cf.hex_fb.Def_DCPFourierNoGo_Advantage
import Definitions.hex_36.hex_b5.Def_DCPFourierNoGo_SimonStep3
import Definitions.hex_a6.hex_f7.Def_DCPFourierNoGo_Faithfulness_MultiRun
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_79.hex_cc.Thm_DCPFourierNoGo_corollary_2_2

open scoped ENNReal

/-! ## Simon's Step-3 states are density operators (as in the proof of Corollary 2.2) -/

section DensitySection

open DCPFourierNoGo
open ShadowTomography.QuantumLB
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C22

lemma phase_mul_self (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : phase n d h * phase n d h = 1 := by
  unfold phase
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma star_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : star (phase n d h) = phase n d h := by
  unfold phase
  simp [star_pow]

lemma norm_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : ‖phase n d h‖ = 1 := by
  unfold phase
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The closed-form vector `ψ_{y,z}`. -/
noncomputable def psi {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) : InSpace ι K n → ℂ :=
  fun p => if p.1 = (digestVec H y, z) ∧ p.2.2 = f0 n y p.2.1 ∧ f1 n y p.2.1 = z then
    phase n d (f0 n y p.2.1) else 0

lemma block_eq {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    (∑ b : ι → Bool, ∑ b' : ι → Bool,
      if f1 n y b = z ∧ f1 n y b' = z then
        (phase n d (f0 n y b) * phase n d (f0 n y b')) •
          Matrix.single (((digestVec H y, z), (b, f0 n y b)) : InSpace ι K n)
            ((digestVec H y, z), (b', f0 n y b')) (1 : ℂ)
      else 0) = vecMulVec (psi H d y z) (star (psi H d y z)) := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single p.2.1]
  · rw [Matrix.sum_apply, Finset.sum_eq_single q.2.1]
    · rw [vecMulVec_apply]
      unfold psi
      simp only [Pi.star_apply]
      by_cases hp : p.1 = (digestVec H y, z) ∧ p.2.2 = f0 n y p.2.1 ∧ f1 n y p.2.1 = z
      · by_cases hq : q.1 = (digestVec H y, z) ∧ q.2.2 = f0 n y q.2.1 ∧ f1 n y q.2.1 = z
        · rw [if_pos hp, if_pos hq, if_pos ⟨hp.2.2, hq.2.2⟩, star_phase]
          have e1 : (((digestVec H y, z), (p.2.1, f0 n y p.2.1)) : InSpace ι K n) = p := by
            ext <;> simp [hp.1, hp.2.1]
          have e2 : (((digestVec H y, z), (q.2.1, f0 n y q.2.1)) : InSpace ι K n) = q := by
            ext <;> simp [hq.1, hq.2.1]
          rw [Matrix.smul_apply, e1, e2, Matrix.single_apply_same, smul_eq_mul, mul_one]
        · rw [if_neg hq]
          simp only [star_zero, mul_zero]
          split_ifs with h1
          · rw [Matrix.smul_apply, Matrix.single_apply]
            rw [if_neg]
            · simp
            · rintro ⟨-, h2⟩
              apply hq
              refine ⟨?_, ?_, h1.2⟩
              · rw [← h2]
              · rw [← h2]
          · rfl
      · rw [if_neg hp, zero_mul]
        split_ifs with h1
        · rw [Matrix.smul_apply, Matrix.single_apply]
          rw [if_neg]
          · simp
          · rintro ⟨h2, -⟩
            apply hp
            refine ⟨?_, ?_, h1.1⟩
            · rw [← h2]
            · rw [← h2]
        · rfl
    · intro b' _ hb'
      split_ifs with h1
      · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
        · simp
        · rintro ⟨-, h2⟩
          apply hb'
          rw [← h2]
      · rfl
    · simp
  · intro b _ hb
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero (fun b' _ => ?_)
    split_ifs with h1
    · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
      · simp
      · rintro ⟨h2, -⟩
        apply hb
        rw [← h2]
    · rfl
  · simp


lemma rho_eq {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n)) :
    rho H d = ((2 : ℂ) ^ Fintype.card ι * ((2 : ℂ) ^ n) ^ Fintype.card ι)⁻¹ •
      ∑ y : ι → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
        vecMulVec (psi H d y z) (star (psi H d y z)) := by
  unfold rho
  congr 1
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  exact block_eq H d y z

/-- Squared Euclidean norm of a vector. -/
noncomputable def nsq {E : Type} [Fintype E] (u : E → ℂ) : ℝ := ∑ p, ‖u p‖ ^ 2

lemma nsq_nonneg {E : Type} [Fintype E] (u : E → ℂ) : 0 ≤ nsq u :=
  Finset.sum_nonneg (fun p _ => by positivity)

/-- Norm of a vector supported on the basis states `((X), (b, g b))`, `P b`, with unimodular
coefficients. -/
lemma nsq_form {n K : ℕ} (X : (ι → Fin K) × ZMod (2 ^ (n - 1))) (g : (ι → Bool) → Bool)
    (P : (ι → Bool) → Prop) [DecidablePred P] (w : (ι → Bool) → ℂ) (hw : ∀ b, ‖w b‖ = 1) :
    nsq (fun p : InSpace ι K n => if p.1 = X ∧ p.2.2 = g p.2.1 ∧ P p.2.1 then w p.2.1 else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
  unfold nsq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single X]
  · rw [Fintype.sum_prod_type]
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single (g b)]
    · by_cases hP : P b
      · simp [hP, hw]
      · simp [hP]
    · intro h _ hh
      simp [hh]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero (fun q _ => ?_)
    simp [hx]
  · simp

lemma star_dot_self' {E : Type} [Fintype E] (u : E → ℂ) :
    star u ⬝ᵥ u = ((∑ p, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end C22

namespace C22

/-- The closed-form vector of the `(y, z)` block of a Step-3 state with summaries `g`. -/
noncomputable def psi3 {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    Step3Space r L s n → ℂ :=
  fun p => if p.1 = z ∧ p.2.2.1 = f0 n y p.2.1 ∧ p.2.2.2 = g y p.2.1 ∧ f1 n y p.2.1 = z then
    phase n d (f0 n y p.2.1) else 0

lemma block3_eq {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    (∑ b : Coord L s → Bool, ∑ b' : Coord L s → Bool,
      if f1 n y b = z ∧ f1 n y b' = z then
        (phase n d (f0 n y b) * phase n d (f0 n y b')) •
          Matrix.single ((z, (b, f0 n y b, g y b)) : Step3Space r L s n)
            (z, (b', f0 n y b', g y b')) (1 : ℂ)
      else 0) = vecMulVec (psi3 g d y z) (star (psi3 g d y z)) := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single p.2.1]
  · rw [Matrix.sum_apply, Finset.sum_eq_single q.2.1]
    · rw [vecMulVec_apply]
      unfold psi3
      simp only [Pi.star_apply]
      by_cases hp : p.1 = z ∧ p.2.2.1 = f0 n y p.2.1 ∧ p.2.2.2 = g y p.2.1 ∧ f1 n y p.2.1 = z
      · by_cases hq : q.1 = z ∧ q.2.2.1 = f0 n y q.2.1 ∧ q.2.2.2 = g y q.2.1 ∧ f1 n y q.2.1 = z
        · rw [if_pos hp, if_pos hq, if_pos ⟨hp.2.2.2, hq.2.2.2⟩, star_phase]
          have e1 : ((z, (p.2.1, f0 n y p.2.1, g y p.2.1)) : Step3Space r L s n) = p := by
            ext <;> simp [hp.1, hp.2.1, hp.2.2.1]
          have e2 : ((z, (q.2.1, f0 n y q.2.1, g y q.2.1)) : Step3Space r L s n) = q := by
            ext <;> simp [hq.1, hq.2.1, hq.2.2.1]
          rw [Matrix.smul_apply, e1, e2, Matrix.single_apply_same, smul_eq_mul, mul_one]
        · rw [if_neg hq]
          simp only [star_zero, mul_zero]
          split_ifs with h1
          · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
            · simp
            · rintro ⟨-, h2⟩
              apply hq
              refine ⟨?_, ?_, ?_, h1.2⟩ <;> rw [← h2]
          · rfl
      · rw [if_neg hp, zero_mul]
        split_ifs with h1
        · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
          · simp
          · rintro ⟨h2, -⟩
            apply hp
            refine ⟨?_, ?_, ?_, h1.1⟩ <;> rw [← h2]
        · rfl
    · intro b' _ hb'
      split_ifs with h1
      · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
        · simp
        · rintro ⟨-, h2⟩
          apply hb'
          rw [← h2]
      · rfl
    · simp
  · intro b _ hb
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero (fun b' _ => ?_)
    split_ifs with h1
    · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
      · simp
      · rintro ⟨h2, -⟩
        apply hb
        rw [← h2]
    · rfl
  · simp

lemma rho3Of_eq {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) :
    rho3Of g d = ((2 : ℂ) ^ (L * s) * ((2 : ℂ) ^ n) ^ (L * s))⁻¹ •
      ∑ y : Coord L s → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
        vecMulVec (psi3 g d y z) (star (psi3 g d y z)) := by
  unfold rho3Of
  congr 1
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  exact block3_eq g d y z

lemma nsq_psi3 {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    nsq (psi3 g d y z) =
      ((Finset.univ.filter (fun b : Coord L s → Bool => f1 n y b = z)).card : ℝ) := by
  unfold nsq psi3
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
  · rw [Fintype.sum_prod_type, ← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (f0 n y b)]
    · rw [Finset.sum_eq_single (g y b)]
      · by_cases hP : f1 n y b = z
        · simp [hP, norm_phase]
        · simp [hP]
      · intro x _ hx; simp [hx]
      · simp
    · intro h _ hh
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [hh]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero (fun q _ => ?_)
    simp [hx]
  · simp

lemma sum_nsq_psi3 {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) :
    ∑ z : ZMod (2 ^ (n - 1)), nsq (psi3 g d y z) = (2 : ℝ) ^ (L * s) := by
  simp_rw [nsq_psi3]
  have := Finset.card_eq_sum_card_fiberwise (f := f1 n y)
    (s := (Finset.univ : Finset (Coord L s → Bool))) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  have h2 : ((2 ^ (L * s) : ℕ) : ℝ) = ∑ z : ZMod (2 ^ (n - 1)),
      (((Finset.univ.filter (fun b : Coord L s → Bool => f1 n y b = z)).card : ℕ) : ℝ) := by
    rw [this]; push_cast; rfl
  push_cast at h2
  exact h2.symm


/-! ### Step-3 states are density operators -/

lemma rho3Of_density {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) : WildeQIT.IsDensityOperator (rho3Of g d) := by
  rw [rho3Of_eq]
  have hc : ((2 : ℂ) ^ (L * s) * ((2 : ℂ) ^ n) ^ (L * s))⁻¹ =
      ((((2 : ℝ) ^ (L * s) * ((2 : ℝ) ^ n) ^ (L * s))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc]
  constructor
  · apply Matrix.PosSemidef.smul
    · exact Matrix.posSemidef_sum _ (fun y _ =>
        Matrix.posSemidef_sum _ (fun z _ => posSemidef_vecMulVec_self_star _))
    · exact Complex.zero_le_real.mpr (by positivity)
  · rw [Matrix.trace_smul, Matrix.trace_sum]
    simp_rw [Matrix.trace_sum, trace_vecMulVec]
    have hz : ∀ (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))),
        psi3 g d y z ⬝ᵥ star (psi3 g d y z) = ((nsq (psi3 g d y z) : ℝ) : ℂ) := by
      intro y z
      rw [dotProduct_comm, star_dot_self']
      rfl
    simp_rw [hz]
    have hy : ∀ y : Coord L s → ZMod (2 ^ n),
        ∑ z : ZMod (2 ^ (n - 1)), ((nsq (psi3 g d y z) : ℝ) : ℂ) = ((2 : ℝ) ^ (L * s) : ℝ) := by
      intro y
      rw [← sum_nsq_psi3 g d y]
      push_cast; rfl
    simp_rw [hy]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp

end C22

end DensitySection

/-! ## Multi-run algorithms -/

open ShadowTomography.QuantumLB
open Matrix

namespace R24

open DCPFourierNoGo DCPFourierNoGo.Faithfulness

variable {U ι : Type} [Fintype U] [Fintype ι] [DecidableEq ι]

/-! ### One run -/

/-- Real probability that the run after the transcript `h` outputs `u`. -/
noncomputable def pr (A : MultiRunAlgorithm U ι) (ρ : Matrix ι ι ℂ) (h : List U) (u : U) : ℝ :=
  (A.cont h).prob ρ (fun v => v = u)

lemma prob_single (P : POVM U ι) (ρ : Matrix ι ι ℂ) (u : U) :
    P.prob ρ (fun v => v = u) = ((P.op u) * ρ).trace.re := by
  classical
  unfold POVM.prob
  rw [Finset.sum_eq_single u (fun v hv hvu => by simp at hv; exact absurd hv hvu)
    (fun hu => by simp at hu)]

lemma prob_eq_sum (P : POVM U ι) (ρ : Matrix ι ι ℂ) (E : U → Prop) [DecidablePred E] :
    P.prob ρ E = ∑ u ∈ Finset.univ.filter E, P.prob ρ (fun v => v = u) := by
  classical
  simp_rw [prob_single]
  unfold POVM.prob
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

open scoped MatrixOrder ComplexOrder in
lemma trace_mul_psd_nonneg (E ρ : Matrix ι ι ℂ) (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (E * ρ).trace.re := by
  set s := CFC.sqrt ρ with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hss : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have htr : (E * ρ).trace = (s * E * sᴴ).trace := by
    rw [← hss, hs.1.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hE.mul_mul_conjTranspose_same s).trace_nonneg
  rw [htr]
  exact (Complex.nonneg_iff.mp h2).1

lemma pr_nonneg (A : MultiRunAlgorithm U ι) {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ)
    (h : List U) (u : U) : 0 ≤ pr A ρ h u := by
  unfold pr
  rw [prob_single]
  exact trace_mul_psd_nonneg _ _ ((A.cont h).positive u) hρ.1

lemma sum_pr (A : MultiRunAlgorithm U ι) {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ)
    (h : List U) : ∑ u, pr A ρ h u = 1 := by
  unfold pr
  simp_rw [prob_single]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, (A.cont h).complete,
    Matrix.one_mul, hρ.2, Complex.one_re]

/-- One-sided total variation of a run is at most the advantage. -/
lemma posPart_sum_le (A : MultiRunAlgorithm U ι) (ρ σ : Matrix ι ι ℂ) (h : List U) :
    ∑ u, max (pr A ρ h u - pr A σ h u) 0 ≤ advantage (A.cont h) ρ σ := by
  classical
  set Φ : U → Bool := fun u => decide (pr A σ h u < pr A ρ h u) with hΦ
  have h1 : ∑ u, max (pr A ρ h u - pr A σ h u) 0 =
      (A.cont h).prob ρ (fun u => Φ u = true) - (A.cont h).prob σ (fun u => Φ u = true) := by
    rw [prob_eq_sum, prob_eq_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => Φ u = true)]
    have h2 : ∑ u ∈ Finset.univ.filter (fun u => ¬ Φ u = true), max (pr A ρ h u - pr A σ h u) 0 = 0 := by
      refine Finset.sum_eq_zero (fun u hu => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hΦ, decide_eq_true_eq, not_lt] at hu
      exact max_eq_right (by linarith)
    rw [h2, add_zero]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hΦ, decide_eq_true_eq] at hu
    rw [max_eq_left (by linarith)]
    rfl
  rw [h1]
  unfold advantage
  refine le_trans (le_abs_self _) ?_
  exact Finset.le_sup' (fun Φ : U → Bool => |(A.cont h).prob ρ (fun u => Φ u = true) -
    (A.cont h).prob σ (fun u => Φ u = true)|) (Finset.mem_univ Φ)


/-! ### Transcripts -/

/-- Real probability of a transcript. -/
noncomputable def Pr (A : MultiRunAlgorithm U ι) (ρ : Matrix ι ι ℂ) (h : List U) : ℝ :=
  ∏ i : Fin h.length, pr A ρ (h.take i) (h.get i)

lemma transcriptProb_eq (A : MultiRunAlgorithm U ι) {ρ : Matrix ι ι ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) (h : List U) :
    A.transcriptProb ρ h = ENNReal.ofReal (Pr A ρ h) := by
  unfold MultiRunAlgorithm.transcriptProb Pr MultiRunAlgorithm.runProb
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => pr_nonneg A hρ _ _)]
  rfl

lemma Pr_nonneg (A : MultiRunAlgorithm U ι) {ρ : Matrix ι ι ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) (h : List U) : 0 ≤ Pr A ρ h :=
  Finset.prod_nonneg (fun i _ => pr_nonneg A hρ _ _)

lemma Pr_nil (A : MultiRunAlgorithm U ι) (ρ : Matrix ι ι ℂ) : Pr A ρ [] = 1 := by
  simp [Pr]

lemma Pr_append (A : MultiRunAlgorithm U ι) (ρ : Matrix ι ι ℂ) (h : List U) (u : U) :
    Pr A ρ (h ++ [u]) = Pr A ρ h * pr A ρ h u := by
  unfold Pr
  have hlen : h.length + 1 = (h ++ [u]).length := by simp
  rw [← Fin.prod_congr' _ hlen, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Fin.coe_cast, Fin.coe_castSucc, List.get_eq_getElem]
    rw [List.take_append_of_le_length (by omega), List.getElem_append_left]
  · simp only [Fin.coe_cast, Fin.val_last, List.get_eq_getElem]
    rw [List.take_append_of_le_length (le_refl _), List.take_length]
    simp

/-! ### Running and halting -/

lemma running_nil (A : MultiRunAlgorithm U ι) : A.Running [] ↔ A.stop [] = none := by
  unfold MultiRunAlgorithm.Running
  simp

lemma running_append (A : MultiRunAlgorithm U ι) (h : List U) (u : U) :
    A.Running (h ++ [u]) ↔ A.Running h ∧ A.stop (h ++ [u]) = none := by
  unfold MultiRunAlgorithm.Running
  constructor
  · intro H
    refine ⟨fun j hj => ?_, ?_⟩
    · have := H j (by simp; omega)
      rwa [List.take_append_of_le_length hj] at this
    · have := H (h.length + 1) (by simp)
      rwa [List.take_of_length_le (by simp)] at this
  · rintro ⟨H1, H2⟩ j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j (h.length + 1) with hj' | hj'
    · rw [List.take_append_of_le_length (by omega)]; exact H1 j (by omega)
    · have : j = h.length + 1 := by omega
      subst this
      rw [List.take_of_length_le (by simp)]; exact H2

lemma halts_nil (A : MultiRunAlgorithm U ι) (b : Bool) :
    A.HaltsWith [] b ↔ A.stop [] = some b := by
  unfold MultiRunAlgorithm.HaltsWith
  simp

lemma halts_append (A : MultiRunAlgorithm U ι) (h : List U) (u : U) (b : Bool) :
    A.HaltsWith (h ++ [u]) b ↔ A.Running h ∧ A.stop (h ++ [u]) = some b := by
  unfold MultiRunAlgorithm.HaltsWith MultiRunAlgorithm.Running
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨fun j hj => ?_, H1⟩
    have := H2 j (by simp; omega)
    rwa [List.take_append_of_le_length hj] at this
  · rintro ⟨H1, H2⟩
    refine ⟨H2, fun j hj => ?_⟩
    simp only [List.length_append, List.length_singleton] at hj
    rw [List.take_append_of_le_length (by omega)]
    exact H1 j (by omega)

/-! ### Lists of a given length -/

variable [DecidableEq U]

/-- The transcripts of length `t`. -/
def lens : ℕ → Finset (List U)
  | 0 => {[]}
  | t + 1 => ((lens t) ×ˢ (Finset.univ : Finset U)).image (fun x => x.1 ++ [x.2])

lemma mem_lens (t : ℕ) (h : List U) : h ∈ lens t ↔ h.length = t := by
  induction t generalizing h with
  | zero => simp [lens]
  | succ t ih =>
    simp only [lens, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Prod.exists]
    constructor
    · rintro ⟨g, u, hg, rfl⟩
      rw [ih] at hg
      simp [hg]
    · intro hh
      have hne : h ≠ [] := by
        intro h0; rw [h0] at hh; simp at hh
      refine ⟨h.dropLast, h.getLast hne, ?_, List.dropLast_append_getLast hne⟩
      rw [ih, List.length_dropLast, hh]
      rfl

lemma sum_lens_succ {M : Type*} [AddCommMonoid M] (f : List U → M) (t : ℕ) :
    ∑ h ∈ lens (t + 1), f h = ∑ h ∈ lens t, ∑ u, f (h ++ [u]) := by
  simp only [lens]
  rw [Finset.sum_image, Finset.sum_product]
  rintro ⟨g, u⟩ _ ⟨g', u'⟩ _ heq
  simp only at heq
  obtain ⟨h1, h2⟩ := List.append_singleton_inj.mp heq
  rw [h1, h2]


/-! ### Running mass and halting mass -/

open Classical in
/-- Mass of the transcript `h` if the algorithm is still running after it. -/
noncomputable def run (A : MultiRunAlgorithm U ι) (ρ : Matrix ι ι ℂ) (h : List U) : ℝ :=
  if A.Running h then Pr A ρ h else 0

open Classical in
/-- Mass of the transcript `h` if the algorithm halts exactly after it with an output in `S`. -/
noncomputable def hv (A : MultiRunAlgorithm U ι) (S : Finset Bool) (ρ : Matrix ι ι ℂ)
    (h : List U) : ℝ :=
  ∑ b ∈ S, if A.HaltsWith h b then Pr A ρ h else 0

variable (A : MultiRunAlgorithm U ι) (S : Finset Bool)

lemma run_nonneg {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) (h : List U) :
    0 ≤ run A ρ h := by
  unfold run; split_ifs
  · exact Pr_nonneg A hρ h
  · exact le_rfl

lemma hv_nonneg {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) (h : List U) :
    0 ≤ hv A S ρ h := by
  unfold hv
  refine Finset.sum_nonneg (fun b _ => ?_)
  split_ifs
  · exact Pr_nonneg A hρ h
  · exact le_rfl

open Classical in
/-- Halting mass after one more run, when `stop (h ++ [u]) = some b₀`. -/
lemma hv_append_some (ρ : Matrix ι ι ℂ) (h : List U) (u : U) (b₀ : Bool)
    (hst : A.stop (h ++ [u]) = some b₀) :
    hv A S ρ (h ++ [u]) = if A.Running h ∧ b₀ ∈ S then Pr A ρ (h ++ [u]) else 0 := by
  classical
  unfold hv
  simp_rw [halts_append, hst, Option.some.injEq]
  by_cases hr : A.Running h
  · simp only [hr, true_and]
    rw [Finset.sum_ite_eq]
  · simp [hr]

lemma hv_append_none (ρ : Matrix ι ι ℂ) (h : List U) (u : U)
    (hst : A.stop (h ++ [u]) = none) : hv A S ρ (h ++ [u]) = 0 := by
  classical
  unfold hv
  refine Finset.sum_eq_zero (fun b _ => ?_)
  rw [if_neg]
  rw [halts_append, hst]
  simp

open Classical in
lemma run_append (ρ : Matrix ι ι ℂ) (h : List U) (u : U) :
    run A ρ (h ++ [u]) = if A.stop (h ++ [u]) = none then run A ρ h * pr A ρ h u else 0 := by
  classical
  unfold run
  rw [running_append, Pr_append]
  by_cases hr : A.Running h <;> by_cases hs : A.stop (h ++ [u]) = none <;> simp [hr, hs]

open Classical in
lemma run_nil (ρ : Matrix ι ι ℂ) : run A ρ [] = if A.Running [] then 1 else 0 := by
  unfold run; rw [Pr_nil]

lemma hv_nil (ρ σ : Matrix ι ι ℂ) : hv A S ρ [] = hv A S σ [] := by
  unfold hv; simp only [Pr_nil]

/-- (F1) One more run splits the running mass into running and halting mass. -/
lemma step_le {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) (h : List U) (u : U) :
    run A ρ (h ++ [u]) + hv A S ρ (h ++ [u]) ≤ run A ρ h * pr A ρ h u := by
  classical
  have hp := pr_nonneg A hρ h u
  have hr0 := run_nonneg A hρ h
  rw [run_append]
  rcases hst : A.stop (h ++ [u]) with _ | b₀
  · rw [hv_append_none A S ρ h u hst]; simp
  · rw [hv_append_some A S ρ h u b₀ hst]
    simp only [reduceCtorEq, if_false, zero_add]
    split_ifs with hc
    · rw [Pr_append]
      unfold run; rw [if_pos hc.1]
    · exact mul_nonneg hr0 hp

/-- (F2) The potential step. -/
lemma step_pot (ρ σ : Matrix ι ι ℂ) (h : List U) (u : U) :
    (hv A S ρ (h ++ [u]) - hv A S σ (h ++ [u])) + max (run A ρ (h ++ [u]) - run A σ (h ++ [u])) 0 ≤
      max (run A ρ h * pr A ρ h u - run A σ h * pr A σ h u) 0 := by
  classical
  rw [run_append, run_append]
  rcases hst : A.stop (h ++ [u]) with _ | b₀
  · rw [hv_append_none A S ρ h u hst, hv_append_none A S σ h u hst]; simp
  · rw [hv_append_some A S ρ h u b₀ hst, hv_append_some A S σ h u b₀ hst]
    simp only [reduceCtorEq, if_false, sub_self, max_self, add_zero]
    split_ifs with hc
    · rw [Pr_append, Pr_append]
      unfold run; rw [if_pos hc.1, if_pos hc.1]
      exact le_max_left _ _
    · simp


/-! ### Sums over transcripts of a given length -/

/-- Running mass at time `t`: `Pr[τ > t]`. -/
noncomputable def Rm (ρ : Matrix ι ι ℂ) (t : ℕ) : ℝ := ∑ h ∈ lens t, run A ρ h

lemma Rm_nonneg {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) (t : ℕ) : 0 ≤ Rm A ρ t :=
  Finset.sum_nonneg (fun h _ => run_nonneg A hρ h)

lemma Rm_succ_le {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) (t : ℕ) :
    Rm A ρ (t + 1) ≤ Rm A ρ t := by
  unfold Rm
  rw [sum_lens_succ]
  refine Finset.sum_le_sum (fun h _ => ?_)
  calc ∑ u, run A ρ (h ++ [u]) ≤ ∑ u, run A ρ h * pr A ρ h u := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        have := step_le A ∅ hρ h u
        have h0 := hv_nonneg A ∅ hρ (h ++ [u])
        linarith
    _ = run A ρ h := by rw [← Finset.mul_sum, sum_pr A hρ, mul_one]

lemma Rm_anti {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) {t t' : ℕ} (htt : t ≤ t') :
    Rm A ρ t' ≤ Rm A ρ t := by
  induction t' with
  | zero => rw [Nat.le_zero.mp htt]
  | succ t' ih =>
    rcases Nat.lt_or_ge t (t' + 1) with h | h
    · exact (Rm_succ_le A hρ t').trans (ih (by omega))
    · rw [show t = t' + 1 by omega]

lemma Rm_le_one {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) (t : ℕ) : Rm A ρ t ≤ 1 := by
  refine (Rm_anti A hρ (Nat.zero_le t)).trans ?_
  unfold Rm
  simp only [lens, Finset.sum_singleton]
  rw [run_nil]
  split_ifs <;> norm_num

lemma lens_disjoint (N : ℕ) : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint (lens (U := U)) := by
  intro t _ t' _ htt
  rw [Function.onFun, Finset.disjoint_left]
  intro h h1 h2
  rw [mem_lens] at h1 h2
  exact htt (h1.symm.trans h2)

/-- The hybrid potential: `Pr_ρ[τ ≤ T, out ∈ S] − Pr_σ[τ ≤ T, out ∈ S] + Σ (run_ρ − run_σ)⁺ ≤ Tε`. -/
lemma pot_le {ρ σ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ)
    (hσ : WildeQIT.IsDensityOperator σ) (ε : ℝ)
    (hε : ∀ h, ∑ u, max (pr A ρ h u - pr A σ h u) 0 ≤ ε) (T : ℕ) :
    (∑ t ∈ Finset.range (T + 1), ∑ h ∈ lens t, (hv A S ρ h - hv A S σ h)) +
      ∑ h ∈ lens T, max (run A ρ h - run A σ h) 0 ≤ T * ε := by
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg (fun u _ => le_max_right _ _)) (hε [])
  induction T with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, lens, hv_nil A S ρ σ, sub_self,
      Finset.sum_const_zero, zero_add, CharP.cast_eq_zero, zero_mul]
    rw [run_nil, run_nil]
    simp
  | succ T ih =>
    rw [Finset.sum_range_succ, sum_lens_succ, sum_lens_succ, add_assoc, ← Finset.sum_add_distrib]
    have hstep : ∀ h ∈ lens T,
        ∑ u, (hv A S ρ (h ++ [u]) - hv A S σ (h ++ [u])) +
          ∑ u, max (run A ρ (h ++ [u]) - run A σ (h ++ [u])) 0 ≤
        max (run A ρ h - run A σ h) 0 + run A σ h * ε := by
      intro h _
      rw [← Finset.sum_add_distrib]
      have ha := run_nonneg A hσ h
      calc ∑ u, ((hv A S ρ (h ++ [u]) - hv A S σ (h ++ [u])) +
              max (run A ρ (h ++ [u]) - run A σ (h ++ [u])) 0)
          ≤ ∑ u, max (run A ρ h * pr A ρ h u - run A σ h * pr A σ h u) 0 :=
            Finset.sum_le_sum (fun u _ => step_pot A S ρ σ h u)
        _ ≤ ∑ u, (max (run A ρ h - run A σ h) 0 * pr A ρ h u +
              run A σ h * max (pr A ρ h u - pr A σ h u) 0) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            have hx := pr_nonneg A hρ h u
            apply max_le
            · have e : run A ρ h * pr A ρ h u - run A σ h * pr A σ h u =
                  (run A ρ h - run A σ h) * pr A ρ h u +
                    run A σ h * (pr A ρ h u - pr A σ h u) := by ring
              rw [e]
              exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
                (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            · exact add_nonneg (mul_nonneg (le_max_right _ _) hx)
                (mul_nonneg ha (le_max_right _ _))
        _ = max (run A ρ h - run A σ h) 0 * ∑ u, pr A ρ h u +
              run A σ h * ∑ u, max (pr A ρ h u - pr A σ h u) 0 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ max (run A ρ h - run A σ h) 0 + run A σ h * ε := by
            rw [sum_pr A hρ, mul_one]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hε h) ha)
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib (s := lens T) (f := fun i => max (run A ρ i - run A σ i) 0)
      (g := fun i => run A σ i * ε), ← Finset.sum_mul] at hsum
    have hR := Rm_le_one A hσ T
    unfold Rm at hR
    push_cast
    nlinarith

/-- The halting mass after time `T` is at most the running mass at time `T`. -/
lemma tail_le {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) (T D : ℕ) :
    ∑ t ∈ Finset.Ico (T + 1) (T + 1 + D), ∑ h ∈ lens t, hv A S ρ h + Rm A ρ (T + D) ≤ Rm A ρ T := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [show T + 1 + (D + 1) = (T + 1 + D) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : T + 1 ≤ T + 1 + D)]
    have hstep : ∑ h ∈ lens (T + 1 + D), hv A S ρ h + Rm A ρ (T + (D + 1)) ≤ Rm A ρ (T + D) := by
      unfold Rm
      rw [show T + 1 + D = (T + D) + 1 by omega, show T + (D + 1) = (T + D) + 1 by omega,
        sum_lens_succ, sum_lens_succ, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun h _ => ?_)
      rw [← Finset.sum_add_distrib]
      calc ∑ u, (hv A S ρ (h ++ [u]) + run A ρ (h ++ [u]))
          ≤ ∑ u, run A ρ h * pr A ρ h u := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            have := step_le A S hρ h u
            linarith
        _ = run A ρ h := by rw [← Finset.mul_sum, sum_pr A hρ, mul_one]
    linarith

/-- Every finite partial sum of the halting mass is at most `Pr[τ ≤ T, out ∈ S] + Pr[τ > T]`. -/
lemma finset_le {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) (T : ℕ)
    (F : Finset (List U)) :
    ∑ h ∈ F, hv A S ρ h ≤ ∑ t ∈ Finset.range (T + 1), ∑ h ∈ lens t, hv A S ρ h + Rm A ρ T := by
  set D := F.sup List.length with hD
  have hsub : F ⊆ (Finset.range (T + 1 + D)).biUnion lens := by
    intro h hh
    rw [Finset.mem_biUnion]
    refine ⟨h.length, ?_, (mem_lens _ h).mpr rfl⟩
    have : h.length ≤ D := Finset.le_sup (f := List.length) hh
    rw [Finset.mem_range]; omega
  calc ∑ h ∈ F, hv A S ρ h ≤ ∑ h ∈ (Finset.range (T + 1 + D)).biUnion lens, hv A S ρ h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hv_nonneg A S hρ h)
    _ = ∑ t ∈ Finset.range (T + 1 + D), ∑ h ∈ lens t, hv A S ρ h :=
        Finset.sum_biUnion (lens_disjoint _)
    _ = ∑ t ∈ Finset.range (T + 1), ∑ h ∈ lens t, hv A S ρ h +
          ∑ t ∈ Finset.Ico (T + 1) (T + 1 + D), ∑ h ∈ lens t, hv A S ρ h :=
        (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    _ ≤ _ := by
        have := tail_le A S hρ T D
        have := Rm_nonneg A hρ (T + D)
        linarith

lemma runs_le {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) (T : ℕ) :
    (T : ℝ) * Rm A ρ T ≤ ∑ h ∈ (Finset.range T).biUnion lens, run A ρ h := by
  rw [Finset.sum_biUnion (lens_disjoint _)]
  calc (T : ℝ) * Rm A ρ T = ∑ t ∈ Finset.range T, Rm A ρ T := by simp
    _ ≤ ∑ t ∈ Finset.range T, Rm A ρ t :=
        Finset.sum_le_sum (fun t ht => Rm_anti A hρ (Finset.mem_range.mp ht).le)
    _ = _ := rfl


/-! ### Back to the `ℝ≥0∞`-valued quantities of the statement -/

lemma outputs_eq {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) :
    ∑ b ∈ S, A.outputProb ρ b = ∑' h, ENNReal.ofReal (hv A S ρ h) := by
  classical
  unfold MultiRunAlgorithm.outputProb
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1
  funext h
  unfold hv
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => by
    split_ifs
    · exact Pr_nonneg A hρ h
    · exact le_rfl)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [transcriptProb_eq A hρ]
  split_ifs <;> simp

lemma runs_eq {ρ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ) :
    A.expectedRuns ρ = ∑' h, ENNReal.ofReal (run A ρ h) := by
  classical
  unfold MultiRunAlgorithm.expectedRuns
  congr 1
  funext h
  unfold run
  rw [transcriptProb_eq A hρ]
  split_ifs <;> simp

/-- One direction of the eventual advantage, given a per-run bound and a bound on `E_ρ[τ]`. -/
lemma one_dir {ρ σ : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ)
    (hσ : WildeQIT.IsDensityOperator σ) (ε : ℝ)
    (hε : ∀ h, ∑ u, max (pr A ρ h u - pr A σ h u) 0 ≤ ε) (T : ℕ) (hT : 1 ≤ T) (M : ℝ)
    (hM : A.expectedRuns ρ < ENNReal.ofReal M) :
    (∑ b ∈ S, A.outputProb ρ b) - (∑ b ∈ S, A.outputProb σ b) ≤
      ENNReal.ofReal (T * ε + M / T) := by
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg (fun u _ => le_max_right _ _)) (hε [])
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set Oρ := ∑ t ∈ Finset.range (T + 1), ∑ h ∈ lens t, hv A S ρ h with hOρ
  set Oσ := ∑ t ∈ Finset.range (T + 1), ∑ h ∈ lens t, hv A S σ h with hOσ
  have hdiff : Oρ - Oσ ≤ T * ε := by
    have hpot := pot_le A S hρ hσ ε hε T
    have e : ∑ t ∈ Finset.range (T + 1), ∑ h ∈ lens t, (hv A S ρ h - hv A S σ h) = Oρ - Oσ := by
      rw [hOρ, hOσ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_sub_distrib]
    have hnn : 0 ≤ ∑ h ∈ lens T, max (run A ρ h - run A σ h) 0 :=
      Finset.sum_nonneg (fun _ _ => le_max_right _ _)
    linarith
  have hup : ∑ b ∈ S, A.outputProb ρ b ≤ ENNReal.ofReal (Oρ + Rm A ρ T) := by
    rw [outputs_eq A S hρ]
    apply ENNReal.summable.tsum_le_of_sum_le
    intro F
    rw [← ENNReal.ofReal_sum_of_nonneg (fun h _ => hv_nonneg A S hρ h)]
    exact ENNReal.ofReal_le_ofReal (finset_le A S hρ T F)
  have hlow : ENNReal.ofReal Oσ ≤ ∑ b ∈ S, A.outputProb σ b := by
    rw [outputs_eq A S hσ]
    have e : Oσ = ∑ h ∈ (Finset.range (T + 1)).biUnion lens, hv A S σ h :=
      (Finset.sum_biUnion (lens_disjoint _)).symm
    rw [e, ENNReal.ofReal_sum_of_nonneg (fun h _ => hv_nonneg A S hσ h)]
    exact ENNReal.sum_le_tsum _
  have hRm : Rm A ρ T ≤ M / T := by
    have h1 := runs_le A hρ T
    have h2 : ENNReal.ofReal (∑ h ∈ (Finset.range T).biUnion lens, run A ρ h) ≤
        A.expectedRuns ρ := by
      rw [runs_eq A hρ, ENNReal.ofReal_sum_of_nonneg (fun h _ => run_nonneg A hρ h)]
      exact ENNReal.sum_le_tsum _
    have h3 := h2.trans_lt hM
    have h4 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (Finset.sum_nonneg (fun h _ => run_nonneg A hρ h))).mp h3
    rw [le_div_iff₀ hTpos]
    linarith
  have hOσ0 : 0 ≤ Oσ := Finset.sum_nonneg (fun t _ => Finset.sum_nonneg
    (fun h _ => hv_nonneg A S hσ h))
  have hRm0 := Rm_nonneg A hρ T
  rw [tsub_le_iff_right]
  calc ∑ b ∈ S, A.outputProb ρ b ≤ ENNReal.ofReal (Oρ + Rm A ρ T) := hup
    _ ≤ ENNReal.ofReal ((T * ε + M / T) + Oσ) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (T * ε + M / T) + ENNReal.ofReal Oσ :=
        ENNReal.ofReal_add (by have := mul_nonneg hTpos.le hε0; linarith) hOσ0
    _ ≤ ENNReal.ofReal (T * ε + M / T) + ∑ b ∈ S, A.outputProb σ b := by gcongr

end R24

lemma advantage_symm {U ι : Type} [Fintype U] [Fintype ι] [DecidableEq ι] (P : POVM U ι)
    (ρ σ : Matrix ι ι ℂ) : DCPFourierNoGo.advantage P ρ σ = DCPFourierNoGo.advantage P σ ρ := by
  unfold DCPFourierNoGo.advantage
  congr 1
  funext Φ
  exact abs_sub_comm _ _

open DCPFourierNoGo DCPFourierNoGo.Faithfulness in
/-- **Remark 2.4 (Post-selection technicalities)** (arXiv:2609.40062v1, pp. 5-6). Under the
hypotheses of Corollary 2.2 (`n ≥ 1`, `N = 2^n`, `m = L·s` samples in `L` blocks of `s`
coordinates with `r`-bit summaries, `2^r ≤ n`, `2^s ≤ n^c`), let `d₀, d₁ ∈ Z_N` have
least-significant bits `0` and `1`. For every multi-run algorithm whose runs each act on a fresh
copy of Simon's Step-3 state `ρ^{(3)}_d` (retries and amplification, adaptively on the classical
transcript), either the expected number of runs on `d₀` or on `d₁` is at least `2^{n/9 − 1}`,
or the eventual distinguishing advantage between `d₀` and `d₁` is at most
`4 m n^{c+1} 2^{−n/9} + 2 · 2^{−n/9}` (= `poly(n) 2^{−n/9}`). -/
theorem solution (n L s r : ℕ) (c : ℝ) (hn : 1 ≤ n) (hr : 2 ^ r ≤ n)
    (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) (d₀ d₁ : ZMod (2 ^ n))
    (hd₀ : d₀.val % 2 = 0) (hd₁ : d₁.val % 2 = 1)
    {U : Type} [Fintype U] (A : MultiRunAlgorithm U (Step3Space r L s n)) :
    (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 9 - 1)) ≤ A.expectedRuns (rho3 r d₀) ∨
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 9 - 1)) ≤ A.expectedRuns (rho3 r d₁)) ∨
      A.eventualAdvantage (rho3 r d₀) (rho3 r d₁) ≤
        ENNReal.ofReal (4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (-(n : ℝ) / 9) +
          2 * (2 : ℝ) ^ (-(n : ℝ) / 9)) := by
  classical
  by_cases hE : ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 9 - 1)) ≤ A.expectedRuns (rho3 r d₀) ∨
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 9 - 1)) ≤ A.expectedRuns (rho3 r d₁)
  · exact Or.inl hE
  right
  push_neg at hE
  obtain ⟨h0, h1⟩ := hE
  set M : ℝ := (2 : ℝ) ^ ((n : ℝ) / 9 - 1) with hM
  set ε : ℝ := 4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (-(n : ℝ) / 3) with hε
  have hadv : ∀ P : POVM U (Step3Space r L s n), advantage P (rho3 r d₀) (rho3 r d₁) ≤ ε :=
    fun P => DCPFourierNoGo.corollary_2_2 n L s r c hn hr hs d₀ d₁ hd₀ hd₁ P
  have hden : ∀ d : ZMod (2 ^ n), WildeQIT.IsDensityOperator (rho3 r (L := L) (s := s) d) :=
    fun d => C22.rho3Of_density _ d
  set j : ℕ := ⌊(2 * (n : ℝ) / 9)⌋₊ with hj
  set T : ℕ := 2 ^ j with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hTreal : (T : ℝ) = (2 : ℝ) ^ (j : ℝ) := by
    rw [hT, Real.rpow_natCast]; push_cast; rfl
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hj1 : (j : ℝ) ≤ 2 * n / 9 := Nat.floor_le (by positivity)
  have hj2 : 2 * (n : ℝ) / 9 < j + 1 := Nat.lt_floor_add_one _
  have hkey : (T : ℝ) * ε + M / T ≤
      4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (-(n : ℝ) / 9) +
        2 * (2 : ℝ) ^ (-(n : ℝ) / 9) := by
    have hA : (T : ℝ) * ε ≤ 4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (-(n : ℝ) / 9) := by
      have hpow : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 3) ≤ (2 : ℝ) ^ (-(n : ℝ) / 9) := by
        rw [← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hc0 : 0 ≤ 4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) := by positivity
      rw [hTreal, hε]
      calc (2 : ℝ) ^ (j : ℝ) * (4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (-(n : ℝ) / 3))
          = (4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1)) *
              ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 3)) := by ring
        _ ≤ (4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1)) * (2 : ℝ) ^ (-(n : ℝ) / 9) :=
            mul_le_mul_of_nonneg_left hpow hc0
    have hB : M / T ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) / 9) := by
      rw [hTreal, hM, ← Real.rpow_sub (by norm_num)]
      have h3 : (2 : ℝ) ^ ((n : ℝ) / 9 - 1 - j) ≤ (2 : ℝ) ^ (-(n : ℝ) / 9) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 9) := by positivity
      linarith
    linarith
  unfold MultiRunAlgorithm.eventualAdvantage
  refine iSup_le (fun S => sup_le ?_ ?_)
  · refine (R24.one_dir A S (hden d₀) (hden d₁) ε
      (fun h => (R24.posPart_sum_le A _ _ h).trans (hadv _)) T hT1 M h0).trans ?_
    exact ENNReal.ofReal_le_ofReal hkey
  · refine (R24.one_dir A S (hden d₁) (hden d₀) ε
      (fun h => (R24.posPart_sum_le A _ _ h).trans
        ((advantage_symm _ _ _).le.trans (hadv _))) T hT1 M h1).trans ?_
    exact ENNReal.ofReal_le_ofReal hkey
