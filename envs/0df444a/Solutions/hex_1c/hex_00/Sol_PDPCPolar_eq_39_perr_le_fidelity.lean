-- Prove2me | solution 1 for PDPCPolar.eq_39_perr_le_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:58:21.828482+00:00
-- url     : https://prove2.me/submissions/94c1e366-e3dc-41ba-9789-614f91a06eca

import Mathlib
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_dc.hex_19.Def_PDPCPolar_CQ
import Theorems.hex_ce.hex_52.Thm_QAlgorithms_Papers_BarnumKnill02_pgm_success_ge_one_sub_sum_bures

open Matrix
open scoped ComplexOrder

open PDPCPolar

namespace E39Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma msqrt_sa (A : Matrix ι ι ℂ) : IsSelfAdjoint (msqrt A) := cfc_predicate _ _

lemma msqrt_ct (A : Matrix ι ι ℂ) : (msqrt A)ᴴ = msqrt A := (msqrt_sa A).star_eq

lemma spec_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma msqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : msqrt A * msqrt A = A := by
  unfold msqrt
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  have hsa : IsSelfAdjoint A := hA.isHermitian
  conv_rhs => rw [← cfc_id' ℝ A hsa]
  apply cfc_congr
  intro x hx
  exact Real.mul_self_sqrt (spec_nonneg hA x hx)

lemma trace_mul_psd_nonneg {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  have h1 : P * Q = msqrt P * (msqrt P * Q) := by rw [← mul_assoc, msqrt_mul_self hP]
  rw [h1, Matrix.trace_mul_comm]
  have hpsd : (msqrt P * Q * msqrt P).PosSemidef := by
    have := hQ.mul_mul_conjTranspose_same (msqrt P)
    rwa [msqrt_ct] at this
  have := hpsd.trace_nonneg
  have h2 := (Complex.le_def.mp this).1
  simpa using h2

lemma rootFid_eq (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    rootFid A B = QAlgorithms.rootFidelity B A := by
  unfold rootFid trNorm QAlgorithms.rootFidelity
  rw [Matrix.conjTranspose_mul, msqrt_ct, msqrt_ct]
  have : msqrt B * msqrt A * (msqrt A * msqrt B) = msqrt B * A * msqrt B := by
    rw [mul_assoc (msqrt B), ← mul_assoc (msqrt A), msqrt_mul_self hA, ← mul_assoc]
  rw [this]
  rfl

lemma cfc_sqrt_smul (c : ℝ) (hc : 0 ≤ c) (A : Matrix ι ι ℂ) (hA : IsSelfAdjoint A) :
    cfc Real.sqrt (c • A) = Real.sqrt c • cfc Real.sqrt A := by
  rw [← cfc_comp_const_mul c Real.sqrt A]
  rw [← cfc_const_mul (Real.sqrt c) Real.sqrt A]
  congr 1
  funext x
  exact Real.sqrt_mul hc x

lemma rootFidelity_smul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (σ1 σ2 : Matrix ι ι ℂ)
    (h1 : σ1.PosSemidef) (h2 : σ2.PosSemidef) :
    QAlgorithms.rootFidelity (a • σ1) (b • σ2) = Real.sqrt (a * b) * QAlgorithms.rootFidelity σ1 σ2 := by
  unfold QAlgorithms.rootFidelity
  rw [cfc_sqrt_smul a ha σ1 h1.isHermitian]
  have hM : (Real.sqrt a • cfc Real.sqrt σ1) * (b • σ2) * (Real.sqrt a • cfc Real.sqrt σ1) =
      (a * b) • (cfc Real.sqrt σ1 * σ2 * cfc Real.sqrt σ1) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    have := Real.mul_self_sqrt ha
    nlinarith [this]
  rw [hM]
  have hsa : IsSelfAdjoint (cfc Real.sqrt σ1 * σ2 * cfc Real.sqrt σ1) := by
    have h := IsSelfAdjoint.conjugate (show IsSelfAdjoint σ2 from h2.isHermitian) (cfc Real.sqrt σ1)
    have hs : star (cfc Real.sqrt σ1) = cfc Real.sqrt σ1 := (msqrt_sa σ1).star_eq
    rwa [hs] at h
  rw [cfc_sqrt_smul (a * b) (mul_nonneg ha hb) _ hsa, Matrix.trace_smul]
  simp

lemma sum_offdiag_swap {α : Type*} [Fintype α] [DecidableEq α] (g : α → α → ℝ) :
    ∑ u, ∑ u' ∈ Finset.univ.erase u, g u' u = ∑ u, ∑ u' ∈ Finset.univ.erase u, g u u' := by
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

end E39Aux

open E39Aux in
/-- arXiv:2610.03674v1, Eq. (39), p. 10 (stated for every CQ channel). -/
theorem solution (d : ℕ) [Fact d.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    (π : ZMod d → ℝ) (hπ : IsProbVec π) (ρ : ZMod d → Matrix Y Y ℂ)
    (hρ : ∀ u, ZeroCapacityChannels.IsDensity (ρ u)) :
    perr (cqBranches π ρ) ≤ ((d : ℝ) - 1) * pairFid (cqBranches π ρ) := by
  classical
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (Fact.out : d.Prime).one_lt
  set ω := cqBranches π ρ with hω
  have hωu : ∀ u, ω u = (π u) • ρ u := by
    intro u; simp only [hω, cqBranches, Complex.coe_smul]
  have hpsd : ∀ u, (ρ u).PosSemidef := fun u => (hρ u).1
  have hωpsd : ∀ u, (ω u).PosSemidef := by
    intro u; rw [hωu]; exact (hpsd u).smul (hπ.1 u)
  -- the right-hand side
  have hRHS : ((d : ℝ) - 1) * pairFid ω = ∑ u, ∑ u' ∈ Finset.univ.erase u,
      Real.sqrt (π u * π u') * QAlgorithms.rootFidelity (ρ u) (ρ u') := by
    unfold pairFid
    rw [← mul_assoc, mul_one_div_cancel (by linarith), one_mul]
    have h1 : ∀ u u', rootFid (ω u) (ω u') =
        Real.sqrt (π u' * π u) * QAlgorithms.rootFidelity (ρ u') (ρ u) := by
      intro u u'
      rw [rootFid_eq _ _ (hωpsd u), hωu, hωu,
        rootFidelity_smul _ _ (hπ.1 u') (hπ.1 u) _ _ (hpsd u') (hpsd u)]
    simp only [h1]
    exact sum_offdiag_swap (fun u u' => Real.sqrt (π u * π u') * QAlgorithms.rootFidelity (ρ u) (ρ u'))
  -- Barnum–Knill
  have hρ' : ∀ u, QAlgorithms.IsDensityMatrix (ρ u) := fun u => hρ u
  have hBK := (QAlgorithms.Papers.BarnumKnill02.pgm_success_ge_one_sub_sum_bures π hπ.1 hπ.2 ρ hρ').2
  -- perr ≤ 1 - optimal success
  have hperr : perr ω ≤ 1 - QAlgorithms.mixedOptSuccess π ρ := by
    have hf : ∀ M : ZMod d → Matrix Y Y ℂ, ∑ u, (((1 - M u) * ω u).trace).re =
        1 - ∑ u, π u * QAlgorithms.effectProb (M u) (ρ u) := by
      intro M
      have h : ∀ u, (((1 - M u) * ω u).trace).re =
          π u - π u * QAlgorithms.effectProb (M u) (ρ u) := by
        intro u
        rw [hωu, Matrix.mul_smul, Matrix.trace_smul, sub_mul, one_mul, Matrix.trace_sub,
          (hρ u).2]
        simp [QAlgorithms.effectProb]
        ring
      simp only [h, Finset.sum_sub_distrib, hπ.2]
    have hpovm : IsPOVM (fun u : ZMod d => if u = 0 then (1 : Matrix Y Y ℂ) else 0) := by
      refine ⟨fun u => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact Matrix.PosSemidef.one
        · exact Matrix.PosSemidef.zero
      · simp
    have : Nonempty {M : ZMod d → Matrix Y Y ℂ // QAlgorithms.IsPOVM M} := ⟨⟨_, hpovm⟩⟩
    have hbdd : BddBelow (Set.range fun M : {M : ZMod d → Matrix Y Y ℂ // IsPOVM M} =>
        ∑ u, (((1 - M.1 u) * ω u).trace).re) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨M, rfl⟩
      apply Finset.sum_nonneg
      intro u _
      apply trace_mul_psd_nonneg _ (hωpsd u)
      have h1 : (1 : Matrix Y Y ℂ) - M.1 u = ∑ v ∈ Finset.univ.erase u, M.1 v := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), M.2.2]
      rw [h1]
      exact Matrix.posSemidef_sum _ (fun v _ => M.2.1 v)
    apply le_of_forall_pos_lt_add
    intro ε hε
    unfold QAlgorithms.mixedOptSuccess
    obtain ⟨M, hM⟩ := exists_lt_of_lt_ciSup (show (⨆ M : {M : ZMod d → Matrix Y Y ℂ //
        QAlgorithms.IsPOVM M}, ∑ j, π j * QAlgorithms.effectProb (M.1 j) (ρ j)) - ε <
        ⨆ M : {M : ZMod d → Matrix Y Y ℂ // QAlgorithms.IsPOVM M},
          ∑ j, π j * QAlgorithms.effectProb (M.1 j) (ρ j) by linarith)
    have hle := ciInf_le hbdd ⟨M.1, M.2⟩
    have hval := hf M.1
    unfold perr
    simp only at hle
    linarith
  rw [hRHS]
  linarith
