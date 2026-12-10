-- Prove2me | solution 1 for GuhaEPnI.MinOutput.pure_entropy
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T11:10:09.537492+00:00
-- url     : https://prove2.me/submissions/8d1570b2-a3bd-4762-989c-23b441646e12

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_5c.hex_9e.Def_EntropyPhotonNumber
import Definitions.hex_20.hex_84.Def_GuhaEPnI_MinOutput_States
import Definitions.hex_e7.hex_b6.Def_OAI_Analysis_QuantumTrace_Basic
import Definitions.hex_44.hex_8d.Def_OAI_InformationTheory_PhotonNumber_SpectralLog
import Definitions.hex_15.hex_29.Def_OAI_InformationTheory_PhotonNumber_BeamTrace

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

theorem solution (n : ℕ) (ρ : State n) (hρ : GuhaEPnI.MinOutput.IsPure ρ) :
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
