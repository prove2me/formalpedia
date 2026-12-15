-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P64.sourceIdentityConcatenation
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:16:59.137948+00:00
-- url     : https://prove2.me/submissions/234f5b7e-c68b-489d-bf6c-2f66278ff066

import Definitions.hex_97.hex_86.Def_QAlgorithms_Papers_Independent_Intakethird100_P64

noncomputable section

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P20
  (Copies redistributionMarginal subsystemEntropy forwardApply)

open QAlgorithms.Papers.Independent.Dependency50.P48 (densityPower)

open QAlgorithms.Papers.Independent.Intakethird100.P64

open scoped Matrix ComplexConjugate ComplexOrder

open Polynomial

attribute [local instance] Classical.propDecidable Classical.decEq

theorem p64_cfc_tr {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
    (a : Matrix K K ℂ) (b : Matrix F F ℂ) (ha : a.IsHermitian) (hb : b.IsHermitian)
    (h : ∀ k : ℕ, (a ^ k).trace = (b ^ k).trace) (f : ℝ → ℝ) :
    (cfc f a).trace = (cfc f b).trace := by
  classical
  set s : Finset ℝ := (Matrix.finite_real_spectrum (A := a)).toFinset ∪
    (Matrix.finite_real_spectrum (A := b)).toFinset
  set p : ℝ[X] := Lagrange.interpolate s id f
  have hp : ∀ x ∈ s, p.eval x = f x := by
    intro x hx
    exact Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have e1 : cfc f a = cfc (fun x => p.eval x) a := by
    apply cfc_congr
    intro x hx
    exact (hp x (by simp [s, hx])).symm
  have e2 : cfc f b = cfc (fun x => p.eval x) b := by
    apply cfc_congr
    intro x hx
    exact (hp x (by simp [s, hx])).symm
  rw [e1, e2, cfc_polynomial p a ha.isSelfAdjoint, cfc_polynomial p b hb.isSelfAdjoint,
    Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [Matrix.trace_sum, Matrix.trace_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

theorem p64_trace_reindex {K F : Type*} [Fintype K] [Fintype F] (e : K ≃ F) (M : Matrix K K ℂ) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun k => M k k)

theorem p64_traceNorm_reindex {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
    (e : K ≃ F) (M : Matrix K K ℂ) :
    traceNorm (Matrix.reindex e e M) = traceNorm M := by
  unfold traceNorm
  have hrm : (Matrix.reindex e e M)ᴴ * Matrix.reindex e e M = Matrix.reindex e e (Mᴴ * M) := by
    rw [Matrix.conjTranspose_reindex]
    exact (map_mul (Matrix.reindexAlgEquiv ℂ ℂ e) _ _).symm
  rw [hrm, p64_cfc_tr (Matrix.reindex e e (Mᴴ * M)) (Mᴴ * M)]
  · exact (Matrix.isHermitian_conjTranspose_mul_self M).submatrix _
  · exact Matrix.isHermitian_conjTranspose_mul_self M
  · intro k
    rw [← p64_trace_reindex e ((Mᴴ * M) ^ k)]
    congr 1
    exact (map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) _ k).symm

theorem p64_traceLeft_source {R S : Type} [Fintype R] [Fintype S]
    (phi : EuclideanSpace ℂ (R × S)) (n : ℕ) :
    traceLeft (sourceDensity phi n) = densityPower (traceLeft (pureDensity phi)) n := by
  ext b b'
  simp only [traceLeft, sourceDensity, pureDensity, densityPower, Matrix.of_apply, map_prod]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.prod_mul_distrib]

theorem p64_pure_psd {X : Type*} [Fintype X] (v : EuclideanSpace ℂ X) :
    (pureDensity v).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star (fun x => v x)
  convert this using 1
  ext a b
  simp [pureDensity, Matrix.vecMulVec_apply]

theorem p64_traceLeft_trace {α β : Type*} [Fintype α] [Fintype β] (M : Matrix (α × β) (α × β) ℂ) :
    (traceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, traceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem p64_sourceDensity_dm {R S : Type} [Fintype R] [Fintype S]
    (phi : EuclideanSpace ℂ (R × S)) (hphi : IsState phi) (n : ℕ) :
    IsDensityMatrix (sourceDensity phi n) := by
  refine ⟨p64_pure_psd _, ?_⟩
  rw [← p64_traceLeft_trace (α := Copies R n), p64_traceLeft_source]
  have h1 : (traceLeft (pureDensity phi)).trace = 1 := by
    rw [p64_traceLeft_trace]
    have hn : ∑ p, ‖phi p‖ ^ 2 = 1 := by
      have := hphi
      unfold IsState at this
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      exact this
    simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, RCLike.mul_conj]
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hn
    simpa using hc
  simp only [Matrix.trace, Matrix.diag, densityPower] at h1 ⊢
  have key := Finset.prod_univ_sum (fun (_ : Fin n) => (Finset.univ : Finset S))
    (fun _ s => traceLeft (pureDensity phi) s s)
  simp only [Fintype.piFinset_univ, h1, Finset.prod_const_one] at key
  exact key.symm

theorem p64_id_channel {X : Type*} [Fintype X] [DecidableEq X] :
    IsChannel (fun ρ : Matrix X X ℂ => ρ) := by
  refine ⟨1, fun _ => 1, ?_, ?_⟩
  · simp [IsKrausFamily]
  · intro ρ; simp [krausApply]

theorem solution {R S : Type} [Fintype R] [Fintype S]
    [Nonempty R] [Nonempty S] (phi : EuclideanSpace ℂ (R × S))
    (hphi : IsState phi) : SourceRoutingAchievable phi := by
  intro eps heps delta hdelta
  refine ⟨0, fun n _ _ => ?_⟩
  refine ⟨⟨fun ρ => ρ, fun ρ => ρ, p64_id_channel, p64_id_channel⟩, ?_, ?_⟩
  · have : (0 : ℝ) ≤ (n : ℝ) * delta := by positivity
    nlinarith
  intro eta heta
  have hidT : ∀ {T : Type} (X : Matrix (T × Copies S n) (T × Copies S n) ℂ),
      idTensorSuperop (fun ρ : Matrix (Copies S n) (Copies S n) ℂ => ρ) X = X := by
    intro T X; ext p q; rfl
  have hz : traceNorm (0 : Matrix (Copies S n) (Copies S n) ℂ) ≤ eta := by
    simpa [traceNorm, cfc_zero] using heta.le
  refine ⟨?_, ?_⟩
  · simp only [hidT, p64_traceLeft_source, sub_self]
    exact hz
  intro F _ htest
  set e := Fintype.equivFin (Copies R n)
  set d := Fintype.card (Copies R n)
  have hd : 0 < d := Fintype.card_pos
  let eP : Copies R n × Copies S n ≃ Fin d × Copies S n := e.prodCongr (Equiv.refl _)
  let σ := Matrix.reindex eP eP (sourceDensity phi n)
  have hσ : IsDensityMatrix σ := by
    obtain ⟨h1, h2⟩ := p64_sourceDensity_dm phi hphi n
    refine ⟨?_, ?_⟩
    · exact h1.submatrix _
    · rw [p64_trace_reindex]; exact h2
  have htl : traceLeft σ = traceLeft (sourceDensity phi n) := by
    ext b b'
    simp only [traceLeft, Matrix.of_apply, σ, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun a => sourceDensity phi n (a, b) (a, b'))
  have hT := htest d hd σ hσ (by rw [htl, p64_traceLeft_source, sub_self]; exact hz)
  have hre : idTensorSuperop F σ - σ =
      Matrix.reindex eP eP (idTensorSuperop F (sourceDensity phi n) - sourceDensity phi n) := by
    ext p q
    rfl
  rw [hre, p64_traceNorm_reindex] at hT
  exact hT
