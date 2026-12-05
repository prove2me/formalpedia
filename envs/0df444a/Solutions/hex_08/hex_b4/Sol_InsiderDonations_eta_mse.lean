-- Prove2me | solution 1 for InsiderDonations.eta_mse
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:15:08.828228+00:00
-- url     : https://prove2.me/submissions/6b1ab685-ae35-41f4-a592-31cc257e8564

import Mathlib
import Definitions.hex_2f.hex_33.Def_InsiderDonations_Model

open MeasureTheory ProbabilityTheory

namespace InsiderDonations

variable {m n : ℕ}

instance lawV_prob (P : Params m n) : IsProbabilityMeasure (lawV P) := by
  unfold lawV; infer_instance

instance lawψ_prob (P : Params m n) : IsProbabilityMeasure (lawψ P) := by
  unfold lawψ; infer_instance

instance lawU_prob (P : Params m n) : IsProbabilityMeasure (lawU P) := by
  unfold lawU; infer_instance

instance noiseLaw_prob (P : Params m n) : IsProbabilityMeasure (noiseLaw P) := by
  unfold noiseLaw; infer_instance

instance law_prob (P : Params m n) : IsProbabilityMeasure (law P) := by
  unfold law; infer_instance

lemma lamStar_sq (P : Params m n) (hP : P.Standing) (hτo : 0 < P.τo) :
    lamStar P ^ 2 =
      (4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2) / (2 * P.N * P.σu * P.τo) ^ 2 := by
  obtain ⟨hm, -, -, -, hσv, hσu, hσψ, -, -, hcc, hto, hint⟩ := hP
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : 0 < P.N := by unfold Params.N; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hden : 0 < (m : ℝ) * P.N ^ 2 := by positivity
  have h : 0 ≤ 4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2 := by
    rw [lt_div_iff₀ hden] at hint; nlinarith
  unfold lamStar
  rw [div_pow, Real.sq_sqrt h]

lemma lamStar_pos (P : Params m n) (hP : P.Standing) (hτo : 0 < P.τo) : 0 < lamStar P := by
  obtain ⟨hm, -, -, -, hσv, hσu, hσψ, -, -, hcc, hto, hint⟩ := hP
  have hN : 0 < P.N := by unfold Params.N; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) * P.N ^ 2 := by positivity
  have h : 0 < 4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2 := by
    rw [lt_div_iff₀ hden] at hint; nlinarith
  unfold lamStar
  positivity

lemma price_err (P : Params m n) (hP : P.Standing) (hτo : 0 < P.τo) (ω : Outcome m) :
    price (eqProfile P) (orderFlow P (eqProfile P) ω) - ω.1 =
      (eta P - 1) * (ω.1 - P.vbar) +
        (-lamStar P * ω.2.1 + -(1 / (2 * P.τo)) * ∑ i, (ω.2.2 i - P.ψbar)) := by
  have hl := (lamStar_pos P hP hτo).ne'
  have hom : P.omega ≠ 0 := hP.2.2.2.2.2.2.2.1.ne'
  have hN : P.N ≠ 0 := by
    unfold Params.N; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; positivity
  have ht := hτo.ne'
  obtain ⟨v, u, ψ⟩ := ω
  have h1 : ∑ i, P.omega * donate (eqProfile P) i v (ψ i) =
      m * (P.omega * ((P.vbar * P.A / (P.N * lamStar P * P.omega * P.τo) + P.ψbar / (2 * lamStar P * P.omega * P.τo)) + (-(P.A / (P.N * lamStar P * P.omega * P.τo)) - ((1 - P.τc) / P.τo - 1) / (lamStar P * P.omega)) * v)) +
        P.omega * (1 / (2 * lamStar P * P.omega * P.τo)) * ∑ i, ψ i := by
    have : ∀ i, P.omega * donate (eqProfile P) i v (ψ i) =
        P.omega * ((P.vbar * P.A / (P.N * lamStar P * P.omega * P.τo) + P.ψbar / (2 * lamStar P * P.omega * P.τo)) + (-(P.A / (P.N * lamStar P * P.omega * P.τo)) - ((1 - P.τc) / P.τo - 1) / (lamStar P * P.omega)) * v) +
          P.omega * (1 / (2 * lamStar P * P.omega * P.τo)) * ψ i := fun i => by
      simp only [donate, eqProfile]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 : ∑ j, trade (eqProfile P) j v =
      n * ((P.vbar * P.A / (P.N * lamStar P * P.τo)) + (-(P.A / (P.N * lamStar P * P.τo))) * v) := by
    simp only [trade, eqProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h3 : ∑ i, (ψ i - P.ψbar) = (∑ i, ψ i) - m * P.ψbar := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp only [price, orderFlow, h1, h2, h3]
  simp only [eqProfile, eta, alphaStar]
  unfold Params.N Params.A Params.B at *
  field_simp
  ring

lemma memLp_gauss (μ : ℝ) (v : NNReal) (c : ℝ) :
    MemLp (fun x : ℝ => x - c) 2 (gaussianReal μ v) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const c)

lemma var_gauss (μ : ℝ) (σ c : ℝ) :
    Var[fun x : ℝ => x - c; gaussianReal μ (σ ^ 2).toNNReal] = σ ^ 2 := by
  rw [variance_sub_const (by fun_prop)]
  exact variance_id_gaussianReal.trans (Real.coe_toNNReal _ (sq_nonneg σ))

lemma mean_gauss (μ : ℝ) (v : NNReal) (c : ℝ) :
    ∫ x, (x - c) ∂(gaussianReal μ v) = μ - c := by
  rw [integral_sub (f := fun x => x) (g := fun _ => c) IsGaussian.integrable_id
    (integrable_const c), integral_id_gaussianReal]
  simp

/-- The error splits as `F v + (U u + Ψ ψ)` with independent centred parts. -/
lemma mse_eq (P : Params m n) (a b k : ℝ) :
    ∫ ω, (a * (ω.1 - P.vbar) + (b * ω.2.1 + k * ∑ i, (ω.2.2 i - P.ψbar))) ^ 2 ∂(law P) =
      a ^ 2 * P.σv ^ 2 + (b ^ 2 * P.σu ^ 2 + k ^ 2 * (m * P.σψ ^ 2)) := by
  set F : ℝ → ℝ := fun v => a * (v - P.vbar)
  set U : ℝ → ℝ := fun u => b * u
  set Ψ : (Fin m → ℝ) → ℝ := fun ψ => k * ∑ i, (ψ i - P.ψbar)
  set G : ℝ × (Fin m → ℝ) → ℝ := fun z => U z.1 + Ψ z.2
  set X : Outcome m → ℝ := fun ω => F ω.1 + G ω.2
  have hF : MemLp F 2 (lawV P) := (memLp_gauss _ _ _).const_mul a
  have hU : MemLp U 2 (lawU P) := (memLp_id_gaussianReal' 2 (by norm_num)).const_mul b
  have hS : ∀ i, MemLp (fun ψ : Fin m → ℝ => ψ i - P.ψbar) 2
      (Measure.pi fun _ : Fin m => lawψ P) := fun i =>
    (memLp_gauss P.ψbar _ P.ψbar).comp_measurePreserving (measurePreserving_eval _ i)
  have hΨ : MemLp Ψ 2 (Measure.pi fun _ : Fin m => lawψ P) :=
    (memLp_finsetSum Finset.univ fun i _ => hS i).const_mul k
  have hG : MemLp G 2 (noiseLaw P) := (hU.comp_fst _).add (hΨ.comp_snd _)
  have hX : MemLp X 2 (law P) := (hF.comp_fst _).add (hG.comp_snd _)
  -- variances
  have vF : Var[F; lawV P] = a ^ 2 * P.σv ^ 2 := by
    rw [show F = fun v => a * (v - P.vbar) from rfl, variance_const_mul]
    unfold lawV; rw [var_gauss]
  have vU : Var[U; lawU P] = b ^ 2 * P.σu ^ 2 := by
    rw [show U = fun u => b * id u from rfl, variance_const_mul]
    unfold lawU; rw [variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  have vΨ : Var[Ψ; Measure.pi fun _ : Fin m => lawψ P] = k ^ 2 * (m * P.σψ ^ 2) := by
    have h := variance_sum_pi (μ := fun _ : Fin m => lawψ P)
      (X := fun _ x => x - P.ψbar) (fun _ => by unfold lawψ; exact memLp_gauss _ _ _)
    have hΨ' : Ψ = fun ψ => k * (∑ i, fun ω : Fin m → ℝ => ω i - P.ψbar) ψ := by
      funext ψ; simp [Ψ, Finset.sum_apply]
    rw [hΨ', variance_const_mul, h]
    simp only [lawψ, var_gauss, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have vX : Var[X; law P] = a ^ 2 * P.σv ^ 2 + (b ^ 2 * P.σu ^ 2 + k ^ 2 * (m * P.σψ ^ 2)) := by
    unfold law
    rw [variance_add_prod hF hG]
    unfold noiseLaw
    rw [variance_add_prod hU hΨ, vF, vU, vΨ]
  -- means
  have mF : ∫ v, F v ∂(lawV P) = 0 := by
    simp only [F, integral_const_mul]; unfold lawV; rw [mean_gauss]; ring
  have mU : ∫ u, U u ∂(lawU P) = 0 := by
    show ∫ u, b * u ∂(lawU P) = 0
    rw [integral_const_mul]; unfold lawU; rw [integral_id_gaussianReal]; ring
  have mΨ : ∫ ψ, Ψ ψ ∂(Measure.pi fun _ : Fin m => lawψ P) = 0 := by
    simp only [Ψ, integral_const_mul]
    rw [integral_finsetSum _ fun i _ => (hS i).integrable one_le_two]
    have : ∀ i : Fin m, ∫ ψ, (ψ i - P.ψbar) ∂(Measure.pi fun _ : Fin m => lawψ P) = 0 := by
      intro i
      have hm := (measurePreserving_eval (fun _ : Fin m => lawψ P) i).map_eq
      have h := integral_map (μ := Measure.pi fun _ : Fin m => lawψ P)
        (measurable_pi_apply i).aemeasurable
        (f := fun x : ℝ => x - P.ψbar) (by rw [hm]; fun_prop)
      rw [hm] at h
      rw [← h]; unfold lawψ; rw [mean_gauss]; ring
    simp [this]
  have mG : ∫ z, G z ∂(noiseLaw P) = 0 := by
    unfold noiseLaw
    rw [integral_add ((hU.integrable one_le_two).comp_fst _) ((hΨ.integrable one_le_two).comp_snd _),
      integral_fun_fst (f := U), integral_fun_snd (f := Ψ), mU, mΨ]
    simp
  have mX : ∫ ω, X ω ∂(law P) = 0 := by
    unfold law
    rw [integral_add ((hF.integrable one_le_two).comp_fst _) ((hG.integrable one_le_two).comp_snd _),
      integral_fun_fst (f := F), integral_fun_snd (f := G), mF, mG]
    simp
  have key := variance_eq_sub hX
  rw [mX, vX] at key
  have e : (fun ω : Outcome m => (a * (ω.1 - P.vbar) + (b * ω.2.1 + k * ∑ i, (ω.2.2 i - P.ψbar))) ^ 2)
      = X ^ 2 := by funext ω; simp [X, F, G, U, Ψ]
  rw [e, key]; ring

end InsiderDonations

open InsiderDonations in
theorem solution {m n : ℕ} (P : InsiderDonations.Params m n) (hP : P.Standing) (hτo : 0 < P.τo) :
    InsiderDonations.eta P = 1 - (∫ ω, (InsiderDonations.price (InsiderDonations.eqProfile P)
      (InsiderDonations.orderFlow P (InsiderDonations.eqProfile P) ω) - ω.1) ^ 2
        ∂(InsiderDonations.law P)) / P.σv ^ 2 := by
  have e : (fun ω : Outcome m => (price (eqProfile P) (orderFlow P (eqProfile P) ω) - ω.1) ^ 2) =
      fun ω => ((eta P - 1) * (ω.1 - P.vbar) +
        (-lamStar P * ω.2.1 + -(1 / (2 * P.τo)) * ∑ i, (ω.2.2 i - P.ψbar))) ^ 2 := by
    funext ω; rw [price_err P hP hτo ω]
  rw [e, mse_eq, neg_sq, neg_sq, lamStar_sq P hP hτo]
  have hσv : P.σv ≠ 0 := hP.2.2.2.2.1.ne'
  have hσu : P.σu ≠ 0 := hP.2.2.2.2.2.1.ne'
  have hN : P.N ≠ 0 := by
    unfold Params.N; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; positivity
  have ht := hτo.ne'
  have hAB : P.A = P.N * P.τo - P.B := by unfold Params.A Params.B Params.N; ring
  unfold eta
  rw [hAB]
  field_simp
  ring
