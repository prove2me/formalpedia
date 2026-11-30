-- Prove2me | solution 1 for LevelTowerAlt.exists_local_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:37.602615+00:00
-- url     : https://prove2.me/submissions/ce04fab3-83fa-4f06-a080-6b3cd43712df

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RatProductFormulaStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_ff.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelicStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealMulSpanMapStatement
import Definitions.hex_9b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogIdealEqLogAbsNormStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_02.hex_ef.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCoordLattice
import Theorems.hex_8d.hex_9a.Thm_LevelTowerAlt_exists_max_det
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9f.hex_f7.Thm_GlobalTheory_T_log_ideal_mul_span_map
import Theorems.hex_41.hex_7a.Thm_PositivityTheory_Xgf_log_ideal_mul_span_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GroundTheory.Heights₂.Heights
variable {L : Type} [Field L] [NumberField L]
namespace LevelTowerAlt
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (𝓞 L) M] [Module.IsTorsionFree (𝓞 L) M]
    (F : Submodule (𝓞 L) M) {n : ℕ} (x : Fin n → M) (hx : ∀ i, x i ∈ F) (hli : LinearIndependent (𝓞 L) x)
    (c : 𝓞 L) (hc : c ≠ 0) (hF : ∀ z ∈ F, c • z ∈ Submodule.span (𝓞 L) (Set.range x))
    (E : Submodule (𝓞 L) (Fin n → 𝓞 L)) (hE : ∀ w, w ∈ E ↔ ∃ z ∈ F, c • z = ∑ k, w k • x k) (hD : detIdeal E ≠ ⊥)
    (p : Nat.Primes) (j : L →+* ℂ_[p]) :
    ∃ (y : Fin n → M) (s : 𝓞 L) (T : Matrix (Fin n) (Fin n) (𝓞 L)), (∀ k, y k ∈ F) ∧ LinearIndependent (𝓞 L) y ∧
      (∀ z ∈ F, ∃ u : 𝓞 L, ‖j (u : L)‖ = 1 ∧ u • z ∈ Submodule.span (𝓞 L) (Set.range y)) ∧ ‖j (s : L)‖ = 1 ∧
      (∀ i, s • x i = ∑ k, T i k • y k) ∧ T.det ≠ 0 ∧
      logIdeal (j.comp (algebraMap (𝓞 L) L)) (Ideal.span {c ^ n}) - logIdeal (j.comp (algebraMap (𝓞 L) L)) (detIdeal E) =
        Real.log ‖j ((T.det : 𝓞 L) : L)‖ := by
  obtain ⟨v, u, hvE, hdet, hlog, hu, hspan⟩ := exists_max_det E hD p j
  have hz : ∀ i, ∃ z ∈ F, c • z = ∑ k, v i k • x k := fun i => (hE (v i)).1 (hvE i)
  choose y hyF hy using hz
  have hinj : Function.Injective (fun z : M => c • z) := smul_right_injective M hc
  have key : ∀ z ∈ F, ∃ t : Fin n → 𝓞 L, u • z = ∑ k, t k • y k := by
    intro z hz
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 L)).1 (hF z hz)
    have hwE : w ∈ E := (hE w).2 ⟨z, hz, hw.symm⟩
    obtain ⟨t, ht⟩ := hspan w hwE
    refine ⟨t, hinj ?_⟩
    have e1 : c • (u • z) = ∑ l, (u • w) l • x l := by
      rw [smul_comm, ← hw, Finset.smul_sum]
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    have e2 : ∑ l, (u • w) l • x l = ∑ k, t k • (c • y k) := by
      rw [ht]
      simp only [hy, Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_smul]
      exact Finset.sum_comm
    show c • (u • z) = c • ∑ k, t k • y k
    rw [e1, e2, Finset.smul_sum]
    simp only [smul_comm (t _) c]
  choose T0 hT using fun i => key (x i) (hx i)
  set T : Matrix (Fin n) (Fin n) (𝓞 L) := Matrix.of T0 with hTdef
  have hTV : T * Matrix.of v = (u * c) • (1 : Matrix (Fin n) (Fin n) (𝓞 L)) := by
    refine Matrix.ext fun i l => ?_
    have h0 := (Fintype.linearIndependent_iff.1 hli)
      (fun l => (T * Matrix.of v) i l - ((u * c) • (1 : Matrix (Fin n) (Fin n) (𝓞 L))) i l) ?_ l
    · exact sub_eq_zero.1 h0
    · simp only [sub_smul, Finset.sum_sub_distrib, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.sum_smul, smul_smul]
      rw [sub_eq_zero, Finset.sum_comm]
      calc ∑ k, ∑ l, (T i k * v k l) • x l = ∑ k, T0 i k • (c • y k) := by
            simp only [hy, Finset.smul_sum, smul_smul, hTdef, Matrix.of_apply]
        _ = c • (u • x i) := by
            rw [hT i, Finset.smul_sum]
            simp only [smul_comm c]
        _ = (u * c) • x i := by rw [smul_smul, mul_comm]
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hdetT : T.det * (Matrix.of v).det = (u * c) ^ n := by
    rw [← Matrix.det_mul, hTV, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hTne : T.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdetT
    exact pow_ne_zero n (mul_ne_zero hu0 hc) hdetT.symm
  have hji : Function.Injective (j.comp (algebraMap (𝓞 L) L)) :=
    j.injective.comp (IsFractionRing.injective (𝓞 L) L)
  have hc' : logIdeal (j.comp (algebraMap (𝓞 L) L)) (Ideal.span {c ^ n}) = Real.log ‖j ((c : L))‖ * n := by
    rw [(GlobalTheory.T.log_ideal_mul_span_map L p _ hji).2.1]
    simp [map_pow, norm_pow, Real.log_pow, mul_comm]
  have hnorm : ‖j (T.det : L)‖ * ‖j ((Matrix.of v).det : L)‖ = ‖j (c : L)‖ ^ n := by
    have := congrArg (fun a : 𝓞 L => ‖j (a : L)‖) hdetT
    simpa [map_pow, map_mul, norm_pow, norm_mul, hu] using this
  have hpos1 : ‖j (T.det : L)‖ ≠ 0 := by
    simpa using hTne
  have hpos2 : ‖j ((Matrix.of v).det : L)‖ ≠ 0 := by
    simpa using hdet
  refine ⟨y, u, T, hyF, ?_, fun z hz => ?_, hu, fun i => by simpa [hTdef] using hT i, hTne, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : Matrix.vecMul g (Matrix.of v) = 0 := by
      rw [Fintype.linearIndependent_iff] at hli
      funext l
      refine hli (Matrix.vecMul g (Matrix.of v)) ?_ l
      have := congrArg (fun z => c • z) hg
      simp only [Finset.smul_sum, smul_comm c (g _), hy, smul_zero, Finset.smul_sum, smul_smul] at this
      rw [Finset.sum_comm] at this
      simpa [Matrix.vecMul, dotProduct, Finset.sum_smul] using this
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet h1)
  · obtain ⟨t, ht⟩ := key z hz
    refine ⟨u, hu, ?_⟩
    rw [ht]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [hc', hlog]
    have := congrArg Real.log hnorm
    rw [Real.log_mul hpos1 hpos2, Real.log_pow] at this
    linarith
end LevelTowerAlt
