-- Prove2me | solution 1 for GuhaEPnI.MinOutput.thermal_entropy
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T11:36:37.593682+00:00
-- url     : https://prove2.me/submissions/598816a7-a553-479b-9db9-3f6dfe798b4c

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_5c.hex_9e.Def_EntropyPhotonNumber
import Definitions.hex_20.hex_84.Def_GuhaEPnI_MinOutput_States
import Definitions.hex_e7.hex_b6.Def_OAI_Analysis_QuantumTrace_Basic
import Definitions.hex_44.hex_8d.Def_OAI_InformationTheory_PhotonNumber_SpectralLog
import Definitions.hex_15.hex_29.Def_OAI_InformationTheory_PhotonNumber_BeamTrace
import Definitions.hex_58.hex_64.Def_OAI_InformationTheory_PhotonNumber_Entropy

open OAI.EntropyPhotonNumber
open scoped ComplexConjugate

theorem entropyOperator_eq_complex_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hs : T.IsSymmetric) :
    OAI.QuantumTrace.entropyOperator T = cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T := by
  rw [OAI.QuantumTrace.entropyOperator, cfc_real_eq_complex Real.negMulLog hs.isSelfAdjoint]
  congr 1
  funext z
  simp [Real.negMulLog_def]

theorem entropy_eq_aux {n : ℕ} (ρ : State n) :
    entropy ρ = ∑' k, (inner ℂ (numberBasis n k)
      (OAI.QuantumTrace.entropyOperator ρ.op (numberBasis n k))).re := by
  rw [entropyOperator_eq_complex_aux ρ.positive.isSymmetric]
  simp only [entropy, entry, numberBasis_apply]

theorem cfc_apply_eigenvector_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hs : T.IsSymmetric)
    {x : E} {μ : ℂ} (he : T x = μ • x) (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ T)) : cfc f T x = f μ • x := by
  by_cases hx : x = 0
  · simp [hx]
  have hev : Module.End.HasEigenvalue T.toLinearMap μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩
  have hm : μ ∈ spectrum ℂ T := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact hev.mem_spectrum
  have hr := hs.conj_eigenvalue_eq_self hev
  have allf (g : C(spectrum ℂ T, ℂ)) :
      cfcHom hs.isSelfAdjoint.isStarNormal g x = g ⟨μ, hm⟩ • x := by
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      change cfcHom hs.isSelfAdjoint.isStarNormal (algebraMap ℂ C(spectrum ℂ T, ℂ) r) x = r • x
      rw [AlgHomClass.commutes]
      rfl
    | id => simpa only [cfcHom_id, ContinuousMap.restrict_apply, ContinuousMap.id_apply] using he
    | star_id =>
      rw [map_star, cfcHom_id, hs.isSelfAdjoint.star_eq]
      simpa [hr] using he
    | add g h hg hh => simp [map_add, hg, hh, add_smul]
    | mul g h hg hh =>
      simp only [map_mul, mul_apply_eq_comp, hh, map_smul, hg,
        ContinuousMap.mul_apply, mul_smul]
      exact smul_comm _ _ _
    | frequently g hg =>
      have hc : IsClosed {g : C(spectrum ℂ T, ℂ) |
          cfcHom hs.isSelfAdjoint.isStarNormal g x = g ⟨μ, hm⟩ • x} :=
        isClosed_eq ((cfcHom_continuous _).clm_apply continuous_const)
          ((continuous_eval_const _).smul continuous_const)
      exact hc.closure_eq.le hg.mem_closure
  rw [cfc_apply f T hs.isSelfAdjoint.isStarNormal hf]
  exact allf ⟨_, hf.domRestrict⟩

theorem entropyOperator_apply_eigenvector_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hs : T.IsSymmetric)
    {x : E} {p : ℝ} (he : T x = (p : ℂ) • x) :
    OAI.QuantumTrace.entropyOperator T x = (Real.negMulLog p : ℂ) • x := by
  rw [entropyOperator_eq_complex_aux hs]
  have hf : Continuous (fun z : ℂ => (Real.negMulLog z.re : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_negMulLog.comp Complex.continuous_re)
  have h := cfc_apply_eigenvector_aux hs he (fun z : ℂ => (Real.negMulLog z.re : ℂ)) hf.continuousOn
  simpa [Real.negMulLog_def] using h

theorem pure_entropy_aux (n : ℕ) (ρ : State n) (hρ : GuhaEPnI.MinOutput.IsPure ρ) :
    entropy ρ = 0 := by
  obtain ⟨ψ, hψnorm, hψ⟩ := hρ
  have hentry : ∀ k l, entry (InnerProductSpace.rankOne ℂ ψ ψ) k l = ψ k * conj (ψ l) := by
    intro k l
    have h1 : inner ℂ ψ (lp.single 2 l (1:ℂ)) = conj (ψ l) := by
      rw [← inner_conj_symm]; simp [lp.inner_single_left, RCLike.inner_apply]
    simp only [entry, InnerProductSpace.rankOne_apply, numberKet]
    simp [lp.inner_single_left, RCLike.inner_apply, h1, mul_comm]
  have hop : ρ.op = InnerProductSpace.rankOne ℂ ψ ψ := by
    apply OAI.EntropyPhotonNumber.entry_ext
    intro k l
    rw [hψ k l, hentry k l]
  set T : Fock n →L[ℂ] Fock n := InnerProductSpace.rankOne ℂ ψ ψ with hTdef
  have hTsym : T.IsSymmetric := by
    rw [hTdef]; exact (InnerProductSpace.isPositive_rankOne_self ψ).isSymmetric
  have hψψ : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψnorm]; simp
  have hTψ : T ψ = (1:ℂ) • ψ := by
    simp only [hTdef, InnerProductSpace.rankOne_apply, hψψ, one_smul]
  have hentψ : OAI.QuantumTrace.entropyOperator T ψ = 0 := by
    have h := entropyOperator_apply_eigenvector_aux hTsym (p := 1) (x := ψ) hTψ
    simp [Real.negMulLog] at h ⊢; exact h
  have hent0 : OAI.QuantumTrace.entropyOperator T = 0 := by
    ext x
    -- decompose x = c•ψ + (x - c•ψ), c = inner ψ x
    set c : ℂ := inner ℂ ψ x with hc
    set y : Fock n := x - c • ψ with hy
    have hx : x = c • ψ + y := by simp [hy]
    have hTy : T y = 0 := by
      have : inner ℂ ψ y = 0 := by
        rw [hy, inner_sub_right, inner_smul_right, hψψ, mul_one]
        simp [hc]
      simp [hTdef, InnerProductSpace.rankOne_apply, this]
    have henty : OAI.QuantumTrace.entropyOperator T y = 0 := by
      have h := entropyOperator_apply_eigenvector_aux hTsym (p := 0) (x := y) (by simp [hTy])
      simpa [Real.negMulLog] using h
    conv_lhs => rw [hx]
    rw [map_add, map_smul, hentψ, henty]
    simp
  rw [entropy_eq_aux]
  simp [hop, hent0]
-- thermalWeight formula = IsThermal weight for r>0
theorem thermalWeight_eq_aux {n : ℕ} {r : ℝ} (hr : 0 < r) (k : NumberIndex n) :
    OAI.QuantumTrace.thermalWeight n r k = ∏ j, r ^ (k j) / (r + 1) ^ (k j + 1) := by
  unfold OAI.QuantumTrace.thermalWeight
  apply Finset.prod_congr rfl
  intro j _
  have h1 : r + 1 ≠ 0 := by linarith
  have h2 : (r + 1 : ℝ) ^ (k j + 1) ≠ 0 := pow_ne_zero _ h1
  rw [eq_div_iff h2, pow_succ, div_pow]
  field_simp

-- entries of diagonalState
theorem diagonalState_entry_aux {n : ℕ} (p : NumberIndex n → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) (k l : NumberIndex n) :
    entry (diagonalState p hp hs).op k l = if k = l then (p k : ℂ) else 0 := by
  rw [entry, ← numberBasis_apply n k, ← numberBasis_apply n l, diagonalState_eigen, inner_smul_right,
    orthonormal_iff_ite.mp (numberBasis n).orthonormal k l]
  by_cases h : k = l
  · simp [h, eq_comm]
  · simp [h, Ne.symm h]


-- diagonalState entropy
theorem diagonalState_entropy_aux {n : ℕ} (p : NumberIndex n → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) :
    entropy (diagonalState p hp hs) = ∑' k, Real.negMulLog (p k) := by
  rw [entropy_eq_aux]
  congr 1
  funext k
  rw [entropyOperator_apply_eigenvector_aux (diagonalState p hp hs).positive.isSymmetric
    (diagonalState_eigen p hp hs k), inner_smul_right]
  have hn : ‖numberKet k‖ = 1 := by simp [numberKet]
  simp [hn]

theorem log_thermalWeight_aux (n : ℕ) {r : ℝ} (hr : 0 < r) (k : Fin n → ℕ) :
    -Real.log (OAI.QuantumTrace.thermalWeight n r k) =
      n * Real.log (r + 1) + (∑ j, (k j : ℝ)) * Real.log ((r + 1) / r) := by
  have hr1 : 0 < r + 1 := by linarith
  rw [OAI.QuantumTrace.thermalWeight, Real.log_prod (fun _ _ => by positivity)]
  simp only [Real.log_mul (inv_ne_zero hr1.ne') (pow_ne_zero _ (div_ne_zero hr.ne' hr1.ne')),
    Real.log_inv, Real.log_pow, Real.log_div hr.ne' hr1.ne',
    Real.log_div hr1.ne' hr.ne', Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul]
  ring

theorem tsum_thermal_crossEntropy_aux {n : ℕ} {p : (Fin n → ℕ) → ℝ}
    (hp : HasSum p 1) (hE : Summable (fun k => (∑ j, (k j : ℝ)) * p k))
    {r : ℝ} (hr : 0 < r) :
    (∑' k, p k * (-Real.log (OAI.QuantumTrace.thermalWeight n r k))) =
      n * Real.log (r + 1) + (∑' k, (∑ j, (k j : ℝ)) * p k) * Real.log ((r + 1) / r) := by
  have he (k : Fin n → ℕ) : p k * (-Real.log (OAI.QuantumTrace.thermalWeight n r k)) =
      p k * (n * Real.log (r + 1)) + ((∑ j, (k j : ℝ)) * p k) * Real.log ((r + 1) / r) := by
    rw [log_thermalWeight_aux n hr k]; ring
  simp only [he]
  rw [(hp.summable.mul_right _).tsum_add (hE.mul_right _), tsum_mul_right,
    tsum_mul_right, hp.tsum_eq, one_mul]

-- 1D mean: ∑' m, m * (r+1)⁻¹ * q^m = r, q=r/(r+1)
theorem tsum_one_mode_mean_aux {r : ℝ} (hr : 0 < r) :
    (∑' m : ℕ, (m : ℝ) * ((r + 1)⁻¹ * (r / (r + 1)) ^ m)) = r := by
  have hq : ‖r / (r + 1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < r / (r + 1))]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have h := tsum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hq
  -- ∑' m, m * q^m = q/(1-q)^2 ; multiply by (r+1)⁻¹
  have h2 : (∑' m : ℕ, (m : ℝ) * ((r + 1)⁻¹ * (r / (r + 1)) ^ m))
      = (r + 1)⁻¹ * (∑' m : ℕ, (m : ℝ) * (r / (r + 1)) ^ m) := by
    have hc : (∑' m : ℕ, (m : ℝ) * ((r + 1)⁻¹ * (r / (r + 1)) ^ m))
        = ∑' m : ℕ, (r + 1)⁻¹ * ((m : ℝ) * (r / (r + 1)) ^ m) := by
      apply tsum_congr; intro m; ring
    rw [hc, tsum_mul_left]
  rw [h2, h]
  have hr1 : (r : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (1 : ℝ) - r / (r + 1) = 1 / (r + 1) := by field_simp; ring
  rw [h3]
  field_simp

set_option maxHeartbeats 800000 in
theorem tsum_thermal_mean_aux (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑' k : Fin n → ℕ, (∑ j, (k j : ℝ)) * OAI.QuantumTrace.thermalWeight n r k) = (n : ℝ) * r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq : ‖r / (r + 1)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < r / (r + 1))]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    set w : ℕ → ℝ := fun m => (r + 1)⁻¹ * (r / (r + 1)) ^ m with hwdef
    have hw_nonneg : ∀ m, 0 ≤ w m := fun m => by positivity
    have hw_summ : Summable w := (summable_geometric_of_norm_lt_one hq).mul_left _
    have hlt : r / (r + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hw_tsum : (∑' m, w m) = 1 := by
      have hgeo : HasSum (fun m : ℕ => (r / (r + 1)) ^ m) ((1 - r / (r + 1))⁻¹) :=
        hasSum_geometric_of_lt_one (by positivity) hlt
      have hmul := hgeo.mul_left (r + 1)⁻¹
      have hval : (r + 1)⁻¹ * (1 - r / (r + 1))⁻¹ = 1 := by
        have hr1 : (r:ℝ) + 1 ≠ 0 := by linarith
        have h3 : (1 : ℝ) - r / (r + 1) = 1 / (r + 1) := by field_simp; ring
        rw [h3]; field_simp
      rw [hval] at hmul
      exact hmul.tsum_eq
    have hmw_summ : Summable (fun m : ℕ => (m : ℝ) * w m) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq
      simp only [pow_one] at h
      have h2 := h.mul_left (r + 1)⁻¹
      refine h2.congr (fun m => ?_)
      simp only [hwdef]
      ring
    have hmw_tsum : (∑' m : ℕ, (m : ℝ) * w m) = r := tsum_one_mode_mean_aux hr
    have hmean_summ_n : Summable (fun k : Fin n → ℕ => (∑ j, (k j : ℝ)) * OAI.QuantumTrace.thermalWeight n r k) := by
      simpa only [FiniteEnergy, thermalState, diagonalState_diagonal, totalNumber, Nat.cast_sum] using
        thermalState_finiteEnergy n r hr
    have hw_n_summ : Summable (OAI.QuantumTrace.thermalWeight n r) := (OAI.QuantumTrace.hasSum_thermalWeight n hr).summable
    -- summability over pairs
    have hprod1 : Summable (fun p : ℕ × (Fin n → ℕ) => ((p.1 : ℝ) * w p.1) * OAI.QuantumTrace.thermalWeight n r p.2) :=
      hmw_summ.mul_of_nonneg hw_n_summ (fun m => mul_nonneg (Nat.cast_nonneg _) (hw_nonneg m))
        (fun k => (OAI.QuantumTrace.thermalWeight_pos n hr k).le)
    have hprod2 : Summable (fun p : ℕ × (Fin n → ℕ) => w p.1 * ((∑ j, (p.2 j : ℝ)) * OAI.QuantumTrace.thermalWeight n r p.2)) :=
      hw_summ.mul_of_nonneg hmean_summ_n hw_nonneg
        (fun k => mul_nonneg (Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)) (OAI.QuantumTrace.thermalWeight_pos n hr k).le)
    have hpair_summ : Summable (fun p : ℕ × (Fin n → ℕ) =>
        (∑ j, (((Fin.cons p.1 p.2 : Fin (n+1) → ℕ) j : ℕ) : ℝ)) * OAI.QuantumTrace.thermalWeight (n+1) r (Fin.cons p.1 p.2 : Fin (n+1) → ℕ)) := by
      have heq : ∀ p : ℕ × (Fin n → ℕ),
          (∑ j, (((Fin.cons p.1 p.2 : Fin (n+1) → ℕ) j : ℕ) : ℝ)) * OAI.QuantumTrace.thermalWeight (n+1) r (Fin.cons p.1 p.2 : Fin (n+1) → ℕ)
          = ((p.1 : ℝ) * w p.1) * OAI.QuantumTrace.thermalWeight n r p.2
            + w p.1 * ((∑ j, (p.2 j : ℝ)) * OAI.QuantumTrace.thermalWeight n r p.2) := by
        intro p
        have hsum : (∑ j, (((Fin.cons p.1 p.2 : Fin (n+1) → ℕ) j : ℕ) : ℝ)) = (p.1 : ℝ) + ∑ j, (p.2 j : ℝ) := by
          rw [Fin.sum_univ_succ]; simp
        have hwgt : OAI.QuantumTrace.thermalWeight (n+1) r (Fin.cons p.1 p.2 : Fin (n+1) → ℕ)
            = w p.1 * OAI.QuantumTrace.thermalWeight n r p.2 := by
          simp [OAI.QuantumTrace.thermalWeight, hwdef, Fin.prod_univ_succ]
        rw [hsum, hwgt]; ring
      simp_rw [heq]
      exact hprod1.add hprod2
    -- tsum over Fin (n+1) -> Nat equals tsum over pairs via consEquiv
    have htsum_pair : (∑' k : Fin (n+1) → ℕ, (∑ j, (k j : ℝ)) * OAI.QuantumTrace.thermalWeight (n+1) r k)
        = ∑' p : ℕ × (Fin n → ℕ), (∑ j, (((Fin.cons p.1 p.2 : Fin (n+1) → ℕ) j : ℕ) : ℝ)) * OAI.QuantumTrace.thermalWeight (n+1) r (Fin.cons p.1 p.2 : Fin (n+1) → ℕ) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq]
      apply tsum_congr
      intro p
      obtain ⟨a, b⟩ := p
      simp [Fin.consEquiv]
    rw [htsum_pair]
    have heq2 : ∀ p : ℕ × (Fin n → ℕ),
        (∑ j, (((Fin.cons p.1 p.2 : Fin (n+1) → ℕ) j : ℕ) : ℝ)) * OAI.QuantumTrace.thermalWeight (n+1) r (Fin.cons p.1 p.2 : Fin (n+1) → ℕ)
        = ((p.1 : ℝ) * w p.1) * OAI.QuantumTrace.thermalWeight n r p.2
          + w p.1 * ((∑ j, (p.2 j : ℝ)) * OAI.QuantumTrace.thermalWeight n r p.2) := by
      intro p
      have hsum : (∑ j, (((Fin.cons p.1 p.2 : Fin (n+1) → ℕ) j : ℕ) : ℝ)) = (p.1 : ℝ) + ∑ j, (p.2 j : ℝ) := by
        rw [Fin.sum_univ_succ]; simp
      have hwgt : OAI.QuantumTrace.thermalWeight (n+1) r (Fin.cons p.1 p.2 : Fin (n+1) → ℕ)
          = w p.1 * OAI.QuantumTrace.thermalWeight n r p.2 := by
        simp [OAI.QuantumTrace.thermalWeight, hwdef, Fin.prod_univ_succ]
      rw [hsum, hwgt]; ring
    rw [tsum_congr heq2]
    rw [hprod1.tsum_add hprod2, hprod1.tsum_prod, hprod2.tsum_prod]
    simp only [tsum_mul_left, tsum_mul_right]
    rw [hmw_tsum, hw_tsum, ih, (OAI.QuantumTrace.hasSum_thermalWeight n hr).tsum_eq]
    push_cast
    ring

theorem solution (n : ℕ) (N : ℝ) (ρ : State n)
    (hN : 0 ≤ N) (hρ : GuhaEPnI.MinOutput.IsThermal N ρ) :
    FiniteEnergy ρ ∧ entropy ρ = (n : ℝ) * g N := by
  by_cases hN0 : N = 0
  · subst hN0
    constructor
    · -- FiniteEnergy: diagonal is delta_0
      unfold FiniteEnergy
      have hdiag : ∀ k, (entry ρ.op k k).re = if k = 0 then 1 else 0 := by
        intro k
        have h := hρ k k
        simp only [if_true] at h
        by_cases hk : k = 0
        · subst hk
          have hp0 : (∏ j, (0:ℝ) ^ ((0 : NumberIndex n) j) / ((0:ℝ) + 1) ^ ((0 : NumberIndex n) j + 1)) = 1 := by simp
          rw [h, hp0]; simp
        · have hp0 : (∏ j, (0:ℝ) ^ (k j) / ((0:ℝ) + 1) ^ (k j + 1)) = 0 := by
            obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
              by_contra hc; push_neg at hc; apply hk; funext j; exact hc j
            have hz : (0:ℝ) ^ (k j) = 0 := by simp [hj]
            simp only [zero_add, one_pow, div_one]
            exact Finset.prod_eq_zero (Finset.mem_univ j) hz
          rw [h, hp0]; simp [hk]
      simp_rw [hdiag]
      have hsfin : Summable (fun k : NumberIndex n => (totalNumber k : ℝ) * (if k = 0 then (1:ℝ) else 0)) := by
        have hsupp : {k : NumberIndex n | (totalNumber k : ℝ) * (if k = 0 then (1:ℝ) else 0) ≠ 0}.Finite := by
          apply Set.Finite.subset (Set.finite_singleton 0)
          intro k hk
          simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hk ⊢
          by_contra hne
          apply hk
          simp [hne]
        exact summable_of_hasFiniteSupport hsupp
      exact hsfin
    · -- entropy = 0 via pure (vacuum ket)
      have hpure : GuhaEPnI.MinOutput.IsPure ρ := by
        refine ⟨numberKet 0, ?_, ?_⟩
        · simp [numberKet]
        · intro k l
          have h := hρ k l
          by_cases hk : k = 0
          · subst hk
            by_cases hl : l = 0
            · subst hl
              simp at h ⊢
              rw [h]; simp [numberKet]
            · have hkl : (0 : NumberIndex n) ≠ l := Ne.symm hl
              simp [hkl] at h
              rw [h]; simp [numberKet, lp.single_apply, hl]
          · have hkl : k ≠ l ∨ True := Or.inr trivial
            simp only [numberKet, lp.single_apply]
            by_cases hkl2 : k = l
            · subst hkl2
              simp only [hk, if_false] at h ⊢
              rw [h]
              have hp0 : (∏ j, (0:ℝ) ^ (k j) / ((0:ℝ) + 1) ^ (k j + 1)) = 0 := by
                obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
                  by_contra hc; push_neg at hc; apply hk; funext j; exact hc j
                have hz : (0:ℝ) ^ (k j) = 0 := by simp [hj]
                simp only [zero_add, one_pow, div_one]
                exact Finset.prod_eq_zero (Finset.mem_univ j) hz
              have hket : numberKet (0 : NumberIndex n) k = 0 := by
                simp [numberKet, lp.single_apply, hk]
              rw [hp0]
              simp only [Complex.ofReal_zero, if_true]
              have h2 : (Pi.single (0 : NumberIndex n) (1 : ℂ) : NumberIndex n → ℂ) k = 0 := hket
              rw [h2]
              simp
            · simp [hkl2] at h
              rw [h]; simp [hk]
      rw [pure_entropy_aux n ρ hpure]
      simp [g]
  · have hr : 0 < N := lt_of_le_of_ne hN (Ne.symm hN0)
    -- ρ = thermalState as operators via entries
    have hop : ρ.op = (thermalState n N hr).op := by
      apply OAI.EntropyPhotonNumber.entry_ext
      intro k l
      rw [hρ k l]
      -- thermalState entries
      have hdiag := diagonalState_entry_aux (OAI.QuantumTrace.thermalWeight n N)
        (fun k => (OAI.QuantumTrace.thermalWeight_pos n hr k).le)
        (OAI.QuantumTrace.hasSum_thermalWeight n hr) k l
      unfold thermalState
      rw [hdiag]
      by_cases hkl : k = l
      · subst hkl; simp [thermalWeight_eq_aux hr]
      · simp [hkl]
    have hFE : FiniteEnergy ρ = FiniteEnergy (thermalState n N hr) := by
      unfold FiniteEnergy; rw [hop]
    have hent : entropy ρ = entropy (thermalState n N hr) := by
      unfold entropy; rw [hop]
    constructor
    · rw [hFE]; exact thermalState_finiteEnergy n N hr
    · rw [hent]
      have hE : Summable (fun k : NumberIndex n => (∑ j, (k j : ℝ)) * OAI.QuantumTrace.thermalWeight n N k) := by
        simpa only [FiniteEnergy, thermalState, diagonalState_diagonal, totalNumber, Nat.cast_sum] using
          thermalState_finiteEnergy n N hr
      have hs := tsum_thermal_crossEntropy_aux (OAI.QuantumTrace.hasSum_thermalWeight n hr) hE hr
      rw [tsum_thermal_mean_aux n hr] at hs
      unfold thermalState
      rw [diagonalState_entropy_aux]
      have hh : (∑' k : NumberIndex n, Real.negMulLog (OAI.QuantumTrace.thermalWeight n N k))
          = ∑' k : NumberIndex n, OAI.QuantumTrace.thermalWeight n N k * (-Real.log (OAI.QuantumTrace.thermalWeight n N k)) := by
        apply tsum_congr; intro k; simp only [Real.negMulLog_def]; ring
      rw [hh, hs]
      unfold g
      rw [Real.log_div (by linarith : N+1≠0) hr.ne']
      ring
