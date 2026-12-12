-- Prove2me | solution 1 for GaussProcSparsify.Optimal.Supplement.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T05:00:48.815888+00:00
-- url     : https://prove2.me/submissions/31db8da0-9b54-4fdd-88d3-b0acda430788

import Definitions.hex_9e.hex_17.Def_GaussProcSparsify_Optimal_Supplement_Entropy

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal NNReal Topology Matrix InnerProductSpace

noncomputable section

namespace GaussProcSparsify.Optimal.Supplement

private theorem compression_log_det {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (hM : M * M.transpose = 1) (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) :
    0 < (M * diagonal a * M.transpose).det ∧
      (∑ j, (∑ i, M i j ^ 2) * Real.log (a j)) ≤
        Real.log (M * diagonal a * M.transpose).det := by
  classical
  let B := M * diagonal a * M.transpose
  have hpd : B.PosDef := by
    have hd : (diagonal a).PosDef := posDef_diagonal_iff.mpr (by simpa using ha)
    have hinj : Function.Injective (M.transpose.mulVec) :=
      (show Function.LeftInverse M.mulVec M.transpose.mulVec from fun x => by
        rw [mulVec_mulVec, hM, one_mulVec]).injective
    simpa only [B, conjTranspose_eq_transpose_of_trivial] using
      hd.mul_mul_conjTranspose_same (B := M) (by simpa only [mulVec_transpose] using (show Function.Injective (fun x => M.transpose *ᵥ x) from hinj))
  refine ⟨hpd.det_pos, ?_⟩
  let U : Matrix (Fin d) (Fin d) ℝ := hpd.isHermitian.eigenvectorUnitary
  have hU₁ : U.transpose * U = 1 := by
    simpa only [U, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, Unitary.coe_star] using
      Unitary.coe_star_mul_self hpd.isHermitian.eigenvectorUnitary
  have hU₂ : U * U.transpose = 1 := by
    simpa only [U, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, Unitary.coe_star] using
      Unitary.coe_mul_star_self hpd.isHermitian.eigenvectorUnitary
  let A := U.transpose * M
  have hA : A * A.transpose = 1 := by
    dsimp only [A]
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc M, hM,
      one_mul, hU₁]
  have hdiag : A * diagonal a * A.transpose = diagonal hpd.isHermitian.eigenvalues := by
    have he := hpd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] at he
    simpa only [A, B, U, transpose_mul, transpose_transpose, Matrix.mul_assoc] using he
  have hdiag_apply (i : Fin d) (b : Fin n → ℝ) :
      (A * diagonal b * A.transpose) i i = ∑ j, A i j ^ 2 * b j := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, transpose_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum (i : Fin d) : ∑ j, A i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, transpose_apply, sq] using congr_fun (congr_fun hA i) i
  have heig (i : Fin d) : ∑ j, A i j ^ 2 * a j = hpd.isHermitian.eigenvalues i := by
    rw [← hdiag_apply, hdiag, diagonal_apply_eq]
  have hlog (i : Fin d) :
      ∑ j, A i j ^ 2 * Real.log (a j) ≤ Real.log (hpd.isHermitian.eigenvalues i) := by
    rw [← heig]
    exact strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun _ _ => sq_nonneg _) (hsum i) (fun j _ => ha j)
  have hcols (j : Fin n) : ∑ i, A i j ^ 2 = ∑ i, M i j ^ 2 := by
    have hm : A.transpose * A = M.transpose * M := by
      dsimp only [A]
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc U, hU₂]
      simp
    simpa [Matrix.mul_apply, transpose_apply, sq] using congr_fun (congr_fun hm j) j
  change _ ≤ Real.log B.det
  rw [hpd.isHermitian.det_eq_prod_eigenvalues]
  change _ ≤ Real.log (∏ i, hpd.isHermitian.eigenvalues i)
  rw [Real.log_prod (fun i _ => (hpd.eigenvalues_pos i).ne')]
  calc
    _ = ∑ i, ∑ j, A i j ^ 2 * Real.log (a j) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hcols]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hlog i

private abbrev γ : Measure ℝ := gaussianReal 0 1
private abbrev φ : ℝ → ℝ := gaussianPDFReal 0 1

private theorem cdf_density {μ : Measure ℝ} [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    Integrable f ∧ (∀ x, cdf μ x = ∫ y in Iic x, f y) := by
  have hi : (∫⁻ x, ENNReal.ofReal (f x)) = 1 := by
    have he := withDensity_apply (μ := (volume : Measure ℝ)) (fun x => ENNReal.ofReal (f x)) MeasurableSet.univ
    rw [Measure.restrict_univ, ← hμ, measure_univ] at he
    exact he.symm
  have hin := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ hn)).mp (by rw [hi]; exact ENNReal.one_ne_top)
  refine ⟨hin, fun x => ?_⟩
  have hx := ofReal_cdf μ x
  conv at hx =>
    rhs
    rw [hμ, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hin.restrict (ae_of_all _ hn)]
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) (integral_nonneg hn)).mp hx

private theorem exists_gaussian_transport {μ : Measure ℝ} [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ γ.map T = μ ∧
      ∀ᵐ x ∂γ, DifferentiableAt ℝ T x ∧ 0 < deriv T x ∧
        f (T x) * deriv T x = φ x := by
  obtain ⟨hfi, hF⟩ := cdf_density f hf hn hμ
  have hFshift (x : ℝ) : cdf μ x = cdf μ 0 + ∫ y in 0..x, f y := by
    rw [hF x, hF 0, ← intervalIntegral.integral_Iic_sub_Iic hfi.restrict hfi.restrict]
    ring
  have hF_eq : (cdf μ : ℝ → ℝ) = fun x => cdf μ 0 + ∫ y in 0..x, f y := funext hFshift
  have hFc : Continuous (cdf μ) := by
    rw [hF_eq]
    exact continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hfi.intervalIntegrable) 0)
  have hFD : ∀ᵐ x ∂μ, HasDerivAt (cdf μ) (f x) x := by
    apply (show μ ≪ volume by rw [hμ]; exact withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hfi.locallyIntegrable] with x hx
    rw [hF_eq]
    exact (hx 0).const_add (cdf μ 0)
  have hφc : Continuous φ := by unfold φ gaussianPDFReal; fun_prop
  have hφp (x : ℝ) : 0 < φ x := gaussianPDFReal_pos 0 1 x one_ne_zero
  obtain ⟨hφi, hG⟩ := cdf_density φ hφc.measurable (fun x => (hφp x).le)
    (gaussianReal_of_var_ne_zero _ one_ne_zero)
  have hGdiff (x : ℝ) : HasDerivAt (cdf γ) (φ x) x := by
    have heq (y : ℝ) : cdf γ y = cdf γ 0 + ∫ z in 0..y, φ z := by
      rw [hG y, hG 0, ← intervalIntegral.integral_Iic_sub_Iic hφi.restrict hφi.restrict]
      ring
    rw [funext heq]
    exact (intervalIntegral.integral_hasDerivAt_right hφi.intervalIntegrable
      hφc.stronglyMeasurable.stronglyMeasurableAtFilter hφc.continuousAt).const_add _
  have hGstrict : StrictMono (cdf γ) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hGdiff x).deriv]
    exact hφp x
  have hGmem (x : ℝ) : cdf γ x ∈ Ioo (0:ℝ) 1 :=
    ⟨(cdf_nonneg γ (x-1)).trans_lt (hGstrict (by linarith : x-1<x)),
      (hGstrict (by linarith : x<x+1)).trans_le (cdf_le_one γ (x+1))⟩
  let S (t : ℝ) := {y | t ≤ cdf μ y}
  let Q (t : ℝ) := sInf (S t)
  have hSex {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : (S t).Nonempty ∧ BddBelow (S t) := by
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const ht.1).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt ht.2).exists
    refine ⟨⟨b, hb.le⟩, ⟨a, fun y hy => ?_⟩⟩
    by_contra! hay
    exact (not_le_of_gt ha) (hy.trans (monotone_cdf μ hay.le))
  have hQle {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (y : ℝ) : Q t ≤ y ↔ t ≤ cdf μ y := by
    have hclosed : IsClosed (S t) := isClosed_le continuous_const hFc
    have hQin : Q t ∈ S t := hclosed.csInf_mem (hSex ht).1 (hSex ht).2
    exact ⟨fun hy => (show t ≤ cdf μ (Q t) from hQin).trans (monotone_cdf μ hy),
      fun hy => csInf_le (hSex ht).2 hy⟩
  have hQval {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : cdf μ (Q t) = t := by
    refine le_antisymm ?_ ((hQle ht _).mp le_rfl)
    by_contra! hh
    have hh' : ∀ᶠ y in 𝓝 (Q t), t < cdf μ y := hFc.continuousAt.eventually_const_lt hh
    have hc : Q t ∈ closure (Iio (Q t)) := by rw [closure_Iio]; exact mem_Iic.mpr le_rfl
    obtain ⟨y, hy, hyt⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hh').exists
    exact (not_le_of_gt hy) ((hQle ht y).mpr hyt.le)
  let T (x : ℝ) := Q (cdf γ x)
  have hcomp (x : ℝ) : cdf μ (T x) = cdf γ x := hQval (hGmem x)
  have hT : StrictMono T := by
    intro x y hxy
    by_contra! h
    have he := monotone_cdf μ h
    rw [hcomp, hcomp] at he
    exact (not_le_of_gt (hGstrict hxy)) he
  have hTmap : γ.map T = μ := by
    refine Measure.ext_of_Iic _ _ fun y => ?_
    rw [Measure.map_apply hT.monotone.measurable measurableSet_Iic]
    suffices heq : T ⁻¹' Iic y = {x | cdf γ x ≤ cdf μ y} by
      rw [heq]
      have hu : ∀ t ∈ Ioo (0 : ℝ) 1, γ {x | cdf γ x ≤ t} = ENNReal.ofReal t := by
        intro t ht
        obtain ⟨lo, hlo⟩ := ((tendsto_cdf_atBot γ).eventually_lt_const ht.1).exists
        obtain ⟨hi, hhi⟩ := ((tendsto_cdf_atTop γ).eventually_const_lt ht.2).exists
        obtain ⟨z, hz⟩ := intermediate_value_univ lo hi
          (continuous_iff_continuousAt.mpr fun z => (hGdiff z).continuousAt) ⟨hlo.le, hhi.le⟩
        change cdf γ z = t at hz
        have he : {x | cdf γ x ≤ t} = Iic z := by
          ext x
          change (cdf γ x ≤ t) ↔ x ≤ z
          rw [← hz, hGstrict.le_iff_le]
        rw [he, ← ofReal_cdf γ z, hz]
      rw [← ofReal_cdf μ y]
      rcases (cdf_nonneg μ y).eq_or_lt with h0 | h0
      · have he : {x | cdf γ x ≤ cdf μ y} = ∅ := by
          rw [← h0]
          exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => (not_le_of_gt (hGmem x).1) hx
        rw [he, ← h0]
        simp
      rcases (cdf_le_one μ y).eq_or_lt with h1 | h1
      · have he : {x | cdf γ x ≤ cdf μ y} = univ := by
          rw [h1]
          exact Set.eq_univ_iff_forall.mpr fun x => cdf_le_one γ x
        rw [he, h1]
        simp
      · exact hu _ ⟨h0, h1⟩
    ext x
    exact hQle (hGmem x) y
  refine ⟨T, hT, hTmap, ?_⟩
  have hac : γ ≪ volume := by
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hcompdiff : ∀ᵐ x ∂γ, HasDerivAt (cdf μ) (f (T x)) (T x) :=
    ae_of_ae_map hT.monotone.measurable.aemeasurable (by rw [hTmap]; exact hFD)
  filter_upwards [hac.ae_le hT.monotone.ae_differentiableAt, hcompdiff] with x hx hx'
  have hd := hx'.comp x hx.hasDerivAt
  have hd' : HasDerivAt (cdf γ) (f (T x) * deriv T x) x := by
    rw [← funext hcomp]
    exact hd
  have he := hd'.unique (hGdiff x)
  exact ⟨hx, pos_of_mul_pos_right (he.symm ▸ hφp x) (hn _), he⟩

private theorem stdGaussian_prod {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] :
    ((stdGaussian E).prod (stdGaussian F)).map (WithLp.toLp 2) = stdGaussian (WithLp 2 (E × F)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  simp_rw [← Complex.ofReal_pow, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  push_cast
  congr 1
  ring

private abbrev matrixCLM {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) : Vec n →L[ℝ] Vec d :=
  M.toEuclideanLin.toContinuousLinearMap

private theorem matrixCLM_adjoint {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) :
    (matrixCLM M).adjoint = matrixCLM M.transpose := by
  rw [matrixCLM, ← LinearMap.adjoint_toContinuousLinearMap,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]

private theorem matrixCLM_comp {n d k : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) :
    (matrixCLM M).comp (matrixCLM N) = matrixCLM (M * N) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, matrixCLM, LinearMap.coe_toContinuousLinearMap',
    toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec]

private theorem matrixCLM_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (matrixCLM B).det = B.det := by
  simp only [matrixCLM, LinearMap.det_toContinuousLinearMap]
  exact LinearMap.det_toLin (PiLp.basisFun 2 ℝ (Fin n)) B

private theorem matrixCLM_rightInv {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (hM : M * M.transpose = 1) (u : Vec d) : matrixCLM M (matrixCLM M.transpose u) = u := by
  change ((matrixCLM M).comp (matrixCLM M.transpose)) u = _
  rw [matrixCLM_comp, hM]
  simp [matrixCLM]

private def liftFiber {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (uv : Vec d × (matrixCLM M).ker) : Vec n := matrixCLM M.transpose uv.1 + uv.2

private theorem liftFiber_map {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (hM : M * M.transpose = 1) :
    ((stdGaussian (Vec d)).prod (stdGaussian (matrixCLM M).ker)).map (liftFiber M) =
      stdGaussian (Vec n) := by
  let A := matrixCLM M
  let B := matrixCLM M.transpose
  let K := A.ker
  have hAB (u : Vec d) : A (B u) = u := matrixCLM_rightInv M hM u
  have hker (v : K) : A v = 0 := v.property
  have hAdj : A.adjoint = B := matrixCLM_adjoint M
  let L : WithLp 2 (Vec d × K) →ₗ[ℝ] Vec n :=
    B.toLinearMap.coprod K.subtype ∘ₗ (WithLp.linearEquiv 2 ℝ (Vec d × K)).toLinearMap
  have hL (uv : WithLp 2 (Vec d × K)) : L uv = B (WithLp.ofLp uv).1 + (WithLp.ofLp uv).2 := rfl
  have hLi : Function.Injective L := by
    intro uv uv' huv
    have hf : (WithLp.ofLp uv).1 = (WithLp.ofLp uv').1 := by
      simpa only [hL, map_add, hAB, hker, add_zero] using congrArg A huv
    have hs : (WithLp.ofLp uv).2 = (WithLp.ofLp uv').2 := by
      rw [hL, hL, hf] at huv
      exact Subtype.ext (add_left_cancel huv)
    exact WithLp.ofLp_injective _ <| Prod.ext hf hs
  have hLs : Function.Surjective L := by
    intro x
    let v : K := ⟨x - B (A x), by change A (x - B (A x)) = 0; rw [map_sub, hAB, sub_self]⟩
    exact ⟨WithLp.toLp 2 (A x, v), by rw [hL]; change B (A x) + (x - B (A x)) = x; abel⟩
  have hLn (uv : WithLp 2 (Vec d × K)) : ‖L uv‖ = ‖uv‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hL, WithLp.prod_norm_sq_eq_of_L2,
      show ‖B uv.ofLp.1 + (uv.ofLp.2 : Vec n)‖ ^ 2 =
        ‖B uv.ofLp.1‖ ^ 2 + ‖(uv.ofLp.2 : Vec n)‖ ^ 2 from by
          simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
            (B uv.ofLp.1) (uv.ofLp.2 : Vec n) (by
              rw [← hAdj, A.adjoint_inner_left, hker, inner_zero_right])]
    have hB (u : Vec d) : ‖B u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hAdj,
        A.adjoint_inner_left, hAdj, hAB]
    rw [hB]
    rfl
  let e : WithLp 2 (Vec d × K) ≃ₗᵢ[ℝ] Vec n :=
    { LinearEquiv.ofBijective L ⟨hLi, hLs⟩ with norm_map' := hLn }
  have he : liftFiber M = e ∘ WithLp.toLp 2 := rfl
  rw [he, ← Measure.map_map e.continuous.measurable (by fun_prop), stdGaussian_prod, stdGaussian_map]

private theorem φ_pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos 0 1 x one_ne_zero
private theorem φ_meas : Measurable φ := by unfold φ gaussianPDFReal; fun_prop

private def gaussianDensity {d : ℕ} (x : Vec d) : ℝ := ∏ i, φ (x i)

private theorem gaussianDensity_pos {d : ℕ} (x : Vec d) : 0 < gaussianDensity x :=
  Finset.prod_pos fun _ _ => φ_pos _

private theorem gaussianDensity_meas (d : ℕ) : Measurable (gaussianDensity (d := d)) :=
  Finset.measurable_prod _ fun i _ => φ_meas.comp (by fun_prop)

private theorem gaussianDensity_eq (d : ℕ) :
    stdGaussian (Vec d) = volume.withDensity (ENNReal.ofReal ∘ gaussianDensity) := by
  rw [← map_pi_eq_stdGaussian]
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hm : MeasurePreserving e := PiLp.volume_preserving_toLp _
  have hπ : Measure.pi (fun _ : Fin d => γ) =
      volume.withDensity (fun x : Fin d → ℝ => ENNReal.ofReal (∏ i, φ (x i))) := by
    refine Measure.pi_eq (fun s hs => ?_)
    let F (i : Fin d) := (s i).indicator φ
    have hFi (i : Fin d) : Integrable (F i) := (integrable_gaussianPDFReal _ _).indicator (hs i)
    have hFn (i : Fin d) (x : ℝ) : 0 ≤ F i x := indicator_nonneg (fun _ _ => (φ_pos _).le) _
    have hp (x : Fin d → ℝ) : (univ.pi s).indicator (fun z : Fin d → ℝ => ∏ i, φ (z i)) x =
        ∏ i, F i (x i) := by
      classical
      by_cases hx : x ∈ univ.pi s
      · rw [indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (mem_univ_pi.mp hx i) _).symm
      · rw [indicator_of_notMem hx]
        obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa only [mem_univ_pi, not_forall] using hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    have hget (i : Fin d) : γ (s i) = ENNReal.ofReal (∫ x, F i x) := by
      change gaussianReal 0 1 (s i) = _
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs i), gaussianPDF_def,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal _ _).restrict
          (ae_of_all _ (fun x => (φ_pos x).le)), integral_indicator (hs i)]
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have he : (univ.pi s).indicator (fun x : Fin d → ℝ => ENNReal.ofReal (∏ i, φ (x i))) =
        fun x => ENNReal.ofReal (∏ i, F i (x i)) := by
      ext x
      rw [← hp]
      by_cases hx : x ∈ univ.pi s <;> simp [hx]
    rw [he]
    change (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (∏ i, F i (x i)) ∂Measure.pi (fun _ => volume)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hFi)
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hFn i (x i)),
      (integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℝ)) F), ENNReal.ofReal_prod_of_nonneg]
    · simp_rw [hget]
    · exact fun i _ => integral_nonneg (hFn i)
  rw [hπ]
  ext s hs
  change (Measure.map e _) s = _
  rw [Measure.map_apply hm.measurable hs, withDensity_apply _ (hm.measurable hs), withDensity_apply _ hs]
  rw [← (hm.restrict_preimage_emb e.measurableEmbedding s).lintegral_comp_emb e.measurableEmbedding]
  rfl

private theorem integral_log_φ : Integrable (fun x => Real.log (φ x)) γ := by
  have h (x : ℝ) : Real.log (φ x) = Real.log (Real.sqrt (2 * Real.pi))⁻¹ - x ^ 2 / 2 := by
    simp only [φ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  simp_rw [h]
  exact (integrable_const _).sub ((memLp_id_gaussianReal 2).integrable_sq.div_const 2)

private theorem entropy_parts {E : Type*} [MeasureSpace E] (f : E → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {μ : Measure E}
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    PsdPermanent.entropyPos f = ∫⁻ x, ENNReal.ofReal (-Real.log (f x)) ∂μ ∧
    PsdPermanent.entropyNeg f = ∫⁻ x, ENNReal.ofReal (Real.log (f x)) ∂μ := by
  have hm : Measurable (fun x => ENNReal.ofReal (-Real.log (f x))) := by fun_prop
  rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal
    hm, lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal
    (hf.log.ennreal_ofReal)]
  constructor <;> apply lintegral_congr <;> intro x
  · simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hn x), mul_neg]
  · simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hn x)]

private theorem integrable_of_parts {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {l : E → ℝ} (hl : Measurable l)
    (hp : (∫⁻ x, ENNReal.ofReal (l x) ∂μ) ≠ ⊤)
    (hn : (∫⁻ x, ENNReal.ofReal (-l x) ∂μ) ≠ ⊤) : Integrable l μ := by
  refine ⟨hl.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (b := ∫⁻ x, ENNReal.ofReal (l x) + ENNReal.ofReal (-l x) ∂μ)
    (lintegral_mono fun x => ?_) (lt_top_iff_ne_top.mpr ?_)
  · rw [Real.norm_eq_abs, abs_eq_max_neg, ENNReal.ofReal_max]
    exact max_le (self_le_add_right ..) (self_le_add_left ..)
  · rw [lintegral_add_left hl.ennreal_ofReal]
    exact ENNReal.add_ne_top.mpr ⟨hp, hn⟩

private theorem finite_entropy_log {E : Type*} [MeasureSpace E] (f : E → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {μ : Measure E}
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) {h : ℝ}
    (hh : PsdPermanent.entropy f = h) :
    Integrable (fun x => Real.log (f x)) μ ∧ ∫ x, Real.log (f x) ∂μ = -h := by
  obtain ⟨hp, hn'⟩ := entropy_parts f hf hn hμ
  have hneg : PsdPermanent.entropyNeg f ≠ ⊤ := by
    intro ht
    simp [PsdPermanent.entropy, ht, EReal.sub_top] at hh
  have hpos : PsdPermanent.entropyPos f ≠ ⊤ := by
    intro ht
    simp [PsdPermanent.entropy, ht, EReal.top_sub, hneg] at hh
  have hi := integrable_of_parts hf.log (hn' ▸ hneg) (hp ▸ hpos)
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, ← hp, ← hn']
  rw [PsdPermanent.entropy, ← EReal.coe_ennreal_toReal hpos, ← EReal.coe_ennreal_toReal hneg,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hh
  linarith

private theorem entropy_bound_of_log_le {E Ω : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} (Y : Ω → E) (hY : Measurable Y) (f : E → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hμ : P.map Y = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (G : Ω → ℝ) (hG : Integrable G P)
    (hle : ∀ᵐ x ∂P, Real.log (f (Y x)) ≤ G x) {h : ℝ} (hi : (∫ x, G x ∂P) ≤ -h) :
    PsdPermanent.EntropyWellDefined f ∧ (h : EReal) ≤ PsdPermanent.entropy f := by
  obtain ⟨hp, hn'⟩ := entropy_parts f hf hn hμ
  have hp' : PsdPermanent.entropyPos f = ∫⁻ x, ENNReal.ofReal (-Real.log (f (Y x))) ∂P := by
    have hm : Measurable (fun x => ENNReal.ofReal (-Real.log (f x))) := by fun_prop
    rw [hp, lintegral_map hm hY]
  have hn'' : PsdPermanent.entropyNeg f = ∫⁻ x, ENNReal.ofReal (Real.log (f (Y x))) ∂P := by
    rw [hn', lintegral_map (hf.log.ennreal_ofReal) hY]
  have hneg : PsdPermanent.entropyNeg f ≠ ⊤ := by
    rw [hn'']
    have hB : Integrable (fun x => max (G x) 0) P := hG.sup (integrable_zero Ω ℝ P)
    refine ne_top_of_le_ne_top hB.hasFiniteIntegral.lt_top.ne ?_
    apply lintegral_mono_ae
    filter_upwards [hle] with x hx
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (hx.trans (le_max_left _ _))
  refine ⟨fun hbad => hneg hbad.2, ?_⟩
  by_cases hpos : PsdPermanent.entropyPos f = ⊤
  · simp [PsdPermanent.entropy, hpos, EReal.top_sub, hneg]
  have hLm : Measurable (fun x => Real.log (f (Y x))) := by fun_prop
  have hL := integrable_of_parts hLm (hn'' ▸ hneg) (hp' ▸ hpos)
  have hb := (integral_mono_ae hL hG hle).trans hi
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hL, ← hp', ← hn''] at hb
  rw [PsdPermanent.entropy, ← EReal.coe_ennreal_toReal hpos, ← EReal.coe_ennreal_toReal hneg,
    ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

private abbrev Fiber {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) := Vec d × (matrixCLM M).ker
private abbrev fiberLaw {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) : Measure (Fiber M) :=
  (stdGaussian (Vec d)).prod (stdGaussian (matrixCLM M).ker)

private def coordMap {n : ℕ} (T : ℝ → ℝ) (z : Vec n) : Vec n :=
  WithLp.toLp 2 (fun i => T (z i))

private def projected {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (T : ℝ → ℝ)
    (uv : Fiber M) : Vec d := matrixCLM M (coordMap T (liftFiber M uv))

private theorem measurable_coordMap {n : ℕ} {T : ℝ → ℝ} (hT : Measurable T) :
    Measurable (coordMap (n := n) T) := by
  exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp <| measurable_pi_iff.mpr
    fun i => hT.comp (by fun_prop)

private theorem measurable_liftFiber {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) :
    Measurable (liftFiber M) := by
  unfold liftFiber
  fun_prop

private theorem measurable_projected {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    {T : ℝ → ℝ} (hT : Measurable T) : Measurable (projected M T) :=
  (matrixCLM M).continuous.measurable.comp <|
    (measurable_coordMap hT).comp (measurable_liftFiber M)

private theorem hasFDerivAt_coordMap {n : ℕ} (T : ℝ → ℝ) (z : Vec n)
    (hz : ∀ i, DifferentiableAt ℝ T (z i)) :
    HasFDerivAt (coordMap T) (matrixCLM (diagonal (fun i => deriv T (z i)))) z := by
  let L : (Fin n → ℝ) →L[ℝ] Vec n := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let F : Vec n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      (deriv T (z i)) • (PiLp.proj 2 (fun _ : Fin n => ℝ) i)
  have hF : HasFDerivAt (fun x : Vec n => fun i => T (x i)) F z := by
    apply hasFDerivAt_pi.mpr
    intro i
    let Lᵢ : Vec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    have hd : HasDerivAt T (deriv T (z i)) (Lᵢ z) := (hz i).hasDerivAt
    have hi := hd.comp_hasFDerivAt z Lᵢ.hasFDerivAt
    exact hi
  have hL : L.comp F = matrixCLM (diagonal (fun i => deriv T (z i))) := by
    ext x i
    change deriv T (z i) * x i = (diagonal (fun i => deriv T (z i)) *ᵥ WithLp.ofLp x) i
    rw [mulVec_diagonal]
  rw [← hL]
  exact L.hasFDerivAt.comp z hF

private theorem injective_projected_fiber {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (hM : M * M.transpose = 1) {T : ℝ → ℝ} (hT : StrictMono T) (v : (matrixCLM M).ker) :
    Function.Injective (fun u => projected M T (u,v)) := by
  intro u u' he
  change projected M T (u,v) = projected M T (u',v) at he
  let A := matrixCLM M
  let B := matrixCLM M.transpose
  let z := liftFiber M (u,v)
  let z' := liftFiber M (u',v)
  have hz : z - z' = B (u - u') := by
    change (B u + (v : Vec n)) - (B u' + (v : Vec n)) = B (u - u')
    rw [map_sub]
    abel
  have hzero : ⟪z - z', coordMap T z - coordMap T z'⟫_ℝ = 0 := by
    have hadj : A.adjoint = B := matrixCLM_adjoint M
    rw [hz, ← hadj, ContinuousLinearMap.adjoint_inner_left, map_sub]
    change ⟪u - u', projected M T (u,v) - projected M T (u',v)⟫_ℝ = 0
    rw [he, sub_self, inner_zero_right]
  have hsum : (∑ i, (z i - z' i) * (T (z i) - T (z' i))) = 0 := by
    rw [PiLp.inner_apply] at hzero
    change (∑ i, (T (z i) - T (z' i)) * (z i - z' i)) = 0 at hzero
    rw [← hzero]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hp {x y : ℝ} : 0 ≤ (x - y) * (T x - T y) := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hT.monotone h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hT.monotone h))
  have heq : z = z' := by
    apply PiLp.ext
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hp)).mp hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exact hT.injective (sub_eq_zero.mp h)
  have hB : B u = B u' := by
    change B u + (v : Vec n) = B u' + (v : Vec n) at heq
    exact add_right_cancel heq
  exact (show Function.LeftInverse A B from matrixCLM_rightInv M hM).injective hB

private def goodFiber {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (T : ℝ → ℝ) : Set (Fiber M) :=
  {uv | ∀ i, DifferentiableAt ℝ T (liftFiber M uv i) ∧ 0 < deriv T (liftFiber M uv i)}

private def jacobian {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (T : ℝ → ℝ) (uv : Fiber M) : ℝ :=
  (M * diagonal (fun i => deriv T (liftFiber M uv i)) * M.transpose).det

private def jacobianWeight {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (T : ℝ → ℝ) (uv : Fiber M) : ℝ :=
  (goodFiber M T).indicator (fun w => |jacobian M T w| / gaussianDensity w.1) uv

private theorem measurable_goodFiber {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (T : ℝ → ℝ) :
    MeasurableSet (goodFiber M T) := by
  have hm (i : Fin n) : Measurable (fun uv : Fiber M => liftFiber M uv i) :=
    (show Measurable (fun z : Vec n => z i) by fun_prop).comp (measurable_liftFiber M)
  have hs (i : Fin n) : MeasurableSet {uv : Fiber M |
      DifferentiableAt ℝ T (liftFiber M uv i) ∧ 0 < deriv T (liftFiber M uv i)} :=
    ((measurableSet_of_differentiableAt ℝ T).preimage (hm i)).inter <|
      measurableSet_lt measurable_const ((measurable_deriv T).comp (hm i))
  have he : goodFiber M T = ⋂ i : Fin n, {uv : Fiber M |
      DifferentiableAt ℝ T (liftFiber M uv i) ∧ 0 < deriv T (liftFiber M uv i)} := by
    ext uv
    simp [goodFiber]
  rw [he]
  exact MeasurableSet.iInter hs

private theorem measurable_jacobianWeight {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (T : ℝ → ℝ) :
    Measurable (jacobianWeight M T) := by
  apply Measurable.indicator _ (measurable_goodFiber M T)
  have h := measurable_liftFiber M
  have hd := measurable_deriv T
  have hφ := gaussianDensity_meas d
  have hentry (i k : Fin d) : Measurable (fun w : Fiber M =>
      (M * diagonal (fun j => deriv T (liftFiber M w j)) * M.transpose) i k) := by
    have he (w : Fiber M) :
        (M * diagonal (fun j => deriv T (liftFiber M w j)) * M.transpose) i k =
          ∑ j, (M i j * deriv T (liftFiber M w j)) * M k j := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp_rw [he]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul (hd.comp ((show Measurable (fun z : Vec n => z j) by fun_prop).comp h))).mul
        measurable_const
  have hj : Measurable (jacobian M T) := by
    unfold jacobian
    simp_rw [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ => measurable_const.mul <|
      Finset.measurable_prod _ fun i _ => hentry (σ i) i
  exact hj.abs.div (hφ.comp measurable_fst)

private theorem jacobianWeight_nonneg {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (T : ℝ → ℝ)
    (uv : Fiber M) : 0 ≤ jacobianWeight M T uv :=
  indicator_nonneg (fun w _ => div_nonneg (abs_nonneg _) (gaussianDensity_pos w.1).le) uv

private theorem hasFDerivAt_projected_fiber {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (T : ℝ → ℝ)
    (uv : Fiber M) (h : uv ∈ goodFiber M T) :
    HasFDerivAt (fun u => projected M T (u, uv.2))
      (matrixCLM (M * diagonal (fun i => deriv T (liftFiber M uv i)) * M.transpose)) uv.1 := by
  have hb : HasFDerivAt (fun u => liftFiber M (u,uv.2)) (matrixCLM M.transpose) uv.1 :=
    (matrixCLM M.transpose).hasFDerivAt.add_const (uv.2 : Vec n)
  have ht := hasFDerivAt_coordMap T (liftFiber M uv) (fun i => (h i).1)
  have ha := (matrixCLM M).hasFDerivAt.comp uv.1 (ht.comp uv.1 hb)
  simpa only [Function.comp_def, ← ContinuousLinearMap.comp_assoc, matrixCLM_comp, projected, Matrix.mul_assoc] using ha

private theorem weighted_lintegral_le {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (hM : M * M.transpose = 1) {T : ℝ → ℝ} (hT : StrictMono T)
    (g : Vec d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ uv, ENNReal.ofReal (jacobianWeight M T uv) * g (projected M T uv) ∂fiberLaw M)
      ≤ ∫⁻ y, g y := by
  have hYm := measurable_projected M hT.monotone.measurable
  have hWm := measurable_jacobianWeight M T
  have hm : Measurable (fun uv => ENNReal.ofReal (jacobianWeight M T uv) * g (projected M T uv)) :=
    hWm.ennreal_ofReal.mul (hg.comp hYm)
  rw [lintegral_prod_symm' _ hm]
  calc
    _ ≤ ∫⁻ _ : (matrixCLM M).ker, (∫⁻ y, g y) ∂stdGaussian (matrixCLM M).ker := by
      apply lintegral_mono
      intro v
      let s : Set (Vec d) := (fun u => (u,v)) ⁻¹' goodFiber M T
      have hs : MeasurableSet s := (measurable_goodFiber M T).preimage (by fun_prop)
      have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
        (fun u hu => (hasFDerivAt_projected_fiber M T (u,v) hu).hasFDerivWithinAt)
        (injective_projected_fiber M hM hT v).injOn g
      have hEq : (∫⁻ u : Vec d, ENNReal.ofReal (jacobianWeight M T (u,v)) * g (projected M T (u,v))
          ∂stdGaussian (Vec d)) = ∫⁻ u in s, ENNReal.ofReal |jacobian M T (u,v)| * g (projected M T (u,v)) := by
        have hdens : stdGaussian (Vec d) = volume.withDensity
            (fun u : Vec d => ENNReal.ofReal (gaussianDensity u)) := gaussianDensity_eq d
        have hmeas : Measurable (fun u : Vec d => ENNReal.ofReal (jacobianWeight M T (u,v)) *
            g (projected M T (u,v))) := hm.comp (by fun_prop)
        rw [hdens, lintegral_withDensity_eq_lintegral_mul _
          (gaussianDensity_meas d).ennreal_ofReal hmeas, ← lintegral_indicator hs]
        · apply lintegral_congr
          intro u
          classical
          by_cases hu : u ∈ s
          · rw [indicator_of_mem hu]
            have hu' : (u,v) ∈ goodFiber M T := hu
            simp only [Pi.mul_apply]
            unfold jacobianWeight
            rw [indicator_of_mem hu']
            change ENNReal.ofReal (gaussianDensity u) *
              (ENNReal.ofReal (|jacobian M T (u,v)| / gaussianDensity u) * _) = _
            rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianDensity_pos u).le]
            congr 2
            field_simp [(gaussianDensity_pos u).ne']
          · rw [indicator_of_notMem hu]
            have hu' : (u,v) ∉ goodFiber M T := hu
            simp only [Pi.mul_apply]
            unfold jacobianWeight
            rw [indicator_of_notMem hu']
            simp
      change (∫⁻ u : Vec d, ENNReal.ofReal (jacobianWeight M T (u,v)) * g (projected M T (u,v)) ∂stdGaussian (Vec d)) ≤ _
      rw [hEq]
      simp only [matrixCLM_det] at hcv
      change (∫⁻ u in s, ENNReal.ofReal |jacobian M T (u,v)| * g (projected M T (u,v))) ≤ ∫⁻ y, g y
      rw [← show (∫⁻ u in (fun u => projected M T (u,v)) '' s, g u) =
        (∫⁻ u in s, ENNReal.ofReal |jacobian M T (u,v)| * g (projected M T (u,v))) from hcv]
      exact setLIntegral_le_lintegral _ _
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

private theorem coord_measurePreserving {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun z : Vec n => z i) (stdGaussian (Vec n)) γ := by
  have hm : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → Vec n)
      (Measure.pi (fun _ : Fin n => γ)) (stdGaussian (Vec n)) :=
    ⟨(MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable, map_pi_eq_stdGaussian⟩
  have hmi := measurePreserving_eval (μ := fun _ : Fin n => γ) i
  refine ⟨by fun_prop, ?_⟩
  rw [← hm.map_eq, Measure.map_map (by fun_prop) hm.measurable]
  exact hmi.map_eq

private theorem projected_map {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (hM : M * M.transpose = 1)
    (T : ℝ → ℝ) (hT : Measurable T) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hm : γ.map T = μ) :
    (fiberLaw M).map (projected M T) = iidLinearImage μ M := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let V := fun x : Fin n → ℝ => fun i => T (x i)
  let J := fun x : Fin n → ℝ => WithLp.toLp 2 (M.mulVec x)
  have hV : MeasurePreserving V (Measure.pi (fun _ : Fin n => γ)) (Measure.pi (fun _ : Fin n => μ)) :=
    measurePreserving_pi _ _ (fun _ => ⟨hT, hm⟩)
  have hJ : Measurable J := (matrixCLM M).continuous.measurable.comp e.measurable
  have he : projected M T = ((J ∘ V) ∘ e.symm) ∘ liftFiber M := rfl
  have hG : stdGaussian (Vec n) = (Measure.pi (fun _ : Fin n => γ)).map e :=
    map_pi_eq_stdGaussian.symm
  rw [he, ← Measure.map_map ((hJ.comp hV.measurable).comp e.symm.measurable) (measurable_liftFiber M),
    liftFiber_map M hM, ← Measure.map_map (hJ.comp hV.measurable) e.symm.measurable, hG,
    Measure.map_map e.symm.measurable e.measurable]
  have hid : (e.symm : Vec n → (Fin n → ℝ)) ∘ e = id := funext e.symm_apply_apply
  rw [hid, Measure.map_id, ← Measure.map_map hJ hV.measurable, hV.map_eq]
  rfl

private theorem real_density {E : Type*} [MeasureSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] [SigmaFinite (volume : Measure E)] (hμ : μ ≪ volume) :
    ∃ f : E → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let f := fun x => (μ.rnDeriv volume x).toReal
  refine ⟨f, (μ.measurable_rnDeriv _).ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hμ]
  apply withDensity_congr_ae
  filter_upwards [μ.rnDeriv_lt_top volume] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

private theorem coordinate_log_expectation {n d : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (hM : M * M.transpose = 1) (T : ℝ → ℝ) (hT : Measurable T) (μ : Measure ℝ) (hm : γ.map T = μ)
    (f : ℝ → ℝ) (hf : Measurable f) (hfi : Integrable (fun x => Real.log (f x)) μ)
    (h : ℝ) (hfh : (∫ x, Real.log (f x) ∂μ) = -h) :
    let L : Fiber M → ℝ := fun uv => Real.log (gaussianDensity uv.1) -
      ∑ j, (∑ i, M i j ^ 2) * (Real.log (φ (liftFiber M uv j)) - Real.log (f (T (liftFiber M uv j))))
    Integrable L (fiberLaw M) ∧ (∫ uv, L uv ∂fiberLaw M) = -(d : ℝ) * h := by
  dsimp only
  let P := fiberLaw M
  let c := ∫ x, Real.log (φ x) ∂γ
  let k (j : Fin n) := ∑ i, M i j ^ 2
  have hk : ∑ j, k j = (d : ℝ) := by
    unfold k
    rw [Finset.sum_comm]
    have hr (i : Fin d) : ∑ j, M i j ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congr_fun (congr_fun hM i) i
    simp [hr]
  have hmp (i : Fin d) : MeasurePreserving (fun uv : Fiber M => uv.1 i) P γ :=
    (coord_measurePreserving i).comp (measurePreserving_fst (μ := stdGaussian (Vec d)))
  have hmq (j : Fin n) : MeasurePreserving (fun uv : Fiber M => liftFiber M uv j) P γ :=
    (coord_measurePreserving j).comp ⟨measurable_liftFiber M, liftFiber_map M hM⟩
  have hmt : MeasurePreserving T γ μ := ⟨hT, hm⟩
  have hlog (u : Vec d) : Real.log (gaussianDensity u) = ∑ i, Real.log (φ (u i)) := by
    exact Real.log_prod fun i _ => (φ_pos (u i)).ne'
  simp_rw [hlog]
  have hp (i : Fin d) : Integrable (fun uv : Fiber M => Real.log (φ (uv.1 i))) P :=
    (hmp i).integrable_comp_of_integrable integral_log_φ
  have hq (j : Fin n) : Integrable (fun uv : Fiber M =>
      k j * (Real.log (φ (liftFiber M uv j)) - Real.log (f (T (liftFiber M uv j))))) P :=
    (((hmq j).integrable_comp_of_integrable integral_log_φ).sub
      ((hmt.comp (hmq j)).integrable_comp_of_integrable hfi)).const_mul _
  refine ⟨(integrable_finsetSum _ fun i _ => hp i).sub
    (integrable_finsetSum _ fun j _ => hq j), ?_⟩
  rw [integral_sub (integrable_finsetSum _ fun i _ => hp i) (integrable_finsetSum _ fun j _ => hq j),
    integral_finsetSum _ (fun i _ => hp i), integral_finsetSum _ (fun j _ => hq j)]
  have he₁ (i : Fin d) : (∫ uv : Fiber M, Real.log (φ (uv.1 i)) ∂P) = c :=
    by
      dsimp only [c]
      rw [← (hmp i).map_eq, integral_map (hmp i).measurable.aemeasurable φ_meas.log.aestronglyMeasurable]
  have he₂ (j : Fin n) : (∫ uv : Fiber M,
      k j * (Real.log (φ (liftFiber M uv j)) - Real.log (f (T (liftFiber M uv j)))) ∂P) =
        k j * (c + h) := by
    rw [integral_const_mul]
    have hsub := integral_sub ((hmq j).integrable_comp_of_integrable integral_log_φ)
      ((hmt.comp (hmq j)).integrable_comp_of_integrable hfi)
    simp only [Function.comp_apply] at hsub
    rw [hsub]
    have heφ : (∫ uv : Fiber M, Real.log (φ (liftFiber M uv j)) ∂P) = c := by
      dsimp only [c]
      rw [← (hmq j).map_eq, integral_map (hmq j).measurable.aemeasurable φ_meas.log.aestronglyMeasurable]
    have hef : (∫ uv : Fiber M, Real.log (f (T (liftFiber M uv j))) ∂P) = -h := by
      rw [← hfh, ← (hmt.comp (hmq j)).map_eq,
        integral_map (hmt.comp (hmq j)).measurable.aemeasurable hf.log.aestronglyMeasurable]
      rfl
    rw [heφ, hef, sub_neg_eq_add]
  change (∑ i : Fin d, ∫ uv : Fiber M, Real.log (φ (uv.1 i)) ∂P) -
    (∑ j, ∫ uv : Fiber M,
      k j * (Real.log (φ (liftFiber M uv j)) - Real.log (f (T (liftFiber M uv j)))) ∂P) = _
  simp_rw [he₁, he₂]
  rw [← Finset.sum_mul, hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end GaussProcSparsify.Optimal.Supplement

open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Supplement

/-- The projected entropy is well-defined in the extended reals. -/
theorem solution (n d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ) (hh : HasDifferentialEntropy μ (h : EReal))
    (M : Matrix (Fin d) (Fin n) ℝ) (hM : M * M.transpose = 1) :
    ∃ H : EReal, HasDifferentialEntropy (iidLinearImage μ M) H ∧
      ((d : ℝ) * h : ℝ) ≤ H := by
  obtain ⟨f, hf, hfn, hμ, _, hfh⟩ := hh
  obtain ⟨T, hT, hTmap, hTd⟩ := exists_gaussian_transport f hf hfn hμ
  obtain ⟨hfi, hfh'⟩ := finite_entropy_log f hf hfn hμ hfh
  let P := fiberLaw M
  let Y := projected M T
  let W := jacobianWeight M T
  have hYm : Measurable Y := measurable_projected M hT.monotone.measurable
  have hWm : Measurable W := measurable_jacobianWeight M T
  have hWn : ∀ uv, 0 ≤ W uv := jacobianWeight_nonneg M T
  have hLaw : P.map Y = iidLinearImage μ M := projected_map M hM T hT.monotone.measurable μ hTmap
  have hcoords (j : Fin n) : MeasurePreserving (fun uv : Fiber M => liftFiber M uv j) P γ :=
    (coord_measurePreserving j).comp ⟨measurable_liftFiber M, liftFiber_map M hM⟩
  have hTransport : ∀ᵐ uv ∂P, ∀ j, DifferentiableAt ℝ T (liftFiber M uv j) ∧
      0 < deriv T (liftFiber M uv j) ∧ f (T (liftFiber M uv j)) * deriv T (liftFiber M uv j) =
        φ (liftFiber M uv j) := ae_all_iff.mpr fun j =>
      ae_of_ae_map (hcoords j).measurable.aemeasurable (by rw [(hcoords j).map_eq]; exact hTd)
  have hWpos : ∀ᵐ uv ∂P, 0 < W uv := by
    filter_upwards [hTransport] with uv htr
    have hg : uv ∈ goodFiber M T := fun j => ⟨(htr j).1, (htr j).2.1⟩
    have hJ := (compression_log_det M hM _ (fun j => (htr j).2.1)).1
    change 0 < jacobianWeight M T uv
    rw [jacobianWeight, indicator_of_mem hg]
    exact div_pos (abs_pos.mpr hJ.ne') (gaussianDensity_pos _)
  have hdom : (P.withDensity (fun uv => ENNReal.ofReal (W uv))).map Y ≤ volume := by
    apply Measure.le_iff.mpr
    intro s hs
    have hbound := weighted_lintegral_le M hM hT (s.indicator 1) (measurable_const.indicator hs)
    rw [lintegral_indicator_one hs] at hbound
    rw [Measure.map_apply hYm hs, withDensity_apply _ (hYm hs), ← lintegral_indicator (hYm hs)]
    refine le_trans ?_ hbound
    apply le_of_eq
    apply lintegral_congr
    intro uv
    classical
    by_cases huv : Y uv ∈ s <;> simp [huv, Y, W] at *
  have hwac : P ≪ P.withDensity (fun uv => ENNReal.ofReal (W uv)) := by
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro s hs
    change ∀ᵐ uv ∂P.withDensity (fun uv => ENNReal.ofReal (W uv)), uv ∈ s at hs
    rw [ae_withDensity_iff hWm.ennreal_ofReal] at hs
    filter_upwards [hs, hWpos] with uv hm hp using hm (ENNReal.ofReal_pos.mpr hp).ne'
  have hac : P.map Y ≪ volume := (hwac.map hYm).trans hdom.absolutelyContinuous
  have : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hYm.aemeasurable
  obtain ⟨q, hq, hqn, hqLaw⟩ := real_density hac
  have hqPos : ∀ᵐ uv ∂P, 0 < q (Y uv) := by
    have hqae : ∀ᵐ y ∂P.map Y, 0 < q y := by
      rw [hqLaw, ae_withDensity_iff hq.ennreal_ofReal]
      exact ae_of_all _ fun y hy => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hy)
    exact ae_of_ae_map hYm.aemeasurable hqae
  let R : Fiber M → ℝ := fun uv => q (Y uv) * W uv
  have hRn (uv : Fiber M) : 0 ≤ R uv := mul_nonneg (hqn _) (hWn _)
  have hRm : Measurable R := (hq.comp hYm).mul hWm
  have hRbound : (∫⁻ uv, ENNReal.ofReal (R uv) ∂P) ≤ 1 := by
    have hbound := weighted_lintegral_le M hM hT (fun y => ENNReal.ofReal (q y)) hq.ennreal_ofReal
    have hmass := congrArg (fun m : Measure (Vec d) => m univ) hqLaw.symm
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at hmass
    have he (uv : Fiber M) : ENNReal.ofReal (R uv) =
        ENNReal.ofReal (W uv) * ENNReal.ofReal (q (Y uv)) := by
      change ENNReal.ofReal (q (Y uv) * W uv) = _
      rw [mul_comm, ENNReal.ofReal_mul (hWn uv)]
    simp_rw [he]
    exact hbound.trans_eq hmass
  have hRi : Integrable R P :=
    (lintegral_ofReal_ne_top_iff_integrable hRm.aestronglyMeasurable (ae_of_all _ hRn)).mp
      (ne_top_of_le_ne_top ENNReal.one_ne_top hRbound)
  have hRe : (∫ uv, R uv ∂P) ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hRi (ae_of_all _ hRn), ENNReal.ofReal_one]
    exact hRbound
  let L : Fiber M → ℝ := fun uv => Real.log (gaussianDensity uv.1) -
    ∑ j, (∑ i, M i j ^ 2) * (Real.log (φ (liftFiber M uv j)) - Real.log (f (T (liftFiber M uv j))))
  have ⟨hLi, hLe⟩ : Integrable L P ∧ (∫ uv, L uv ∂P) = -(d : ℝ) * h :=
    coordinate_log_expectation M hM T hT.monotone.measurable μ hTmap f hf hfi h hfh'
  let G : Fiber M → ℝ := fun uv => R uv - 1 + L uv
  have hGi : Integrable G P := (hRi.sub (integrable_const 1)).add hLi
  have hGe : (∫ uv, G uv ∂P) ≤ -((d : ℝ) * h) := by
    have hLs : (∫ uv, L uv ∂P) = -(d : ℝ) * h := hLe
    have hL' : Integrable L P := hLi
    change (∫ uv, (R uv - 1) + L uv ∂P) ≤ _
    have hsub : Integrable (fun uv => R uv - 1) P := hRi.sub (integrable_const (1 : ℝ))
    have hadd := integral_add hsub hL'
    have he := integral_sub hRi (integrable_const (1 : ℝ))
    change (∫ uv, (R uv - 1) + L uv ∂P) = (∫ uv, R uv - 1 ∂P) + (∫ uv, L uv ∂P) at hadd
    change (∫ uv, R uv - 1 ∂P) = (∫ uv, R uv ∂P) - (∫ _ : Fiber M, (1 : ℝ) ∂P) at he
    rw [hadd, he, hLs]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have hlog : ∀ᵐ uv ∂P, Real.log (q (Y uv)) ≤ G uv := by
    filter_upwards [hTransport, hqPos] with uv htr hqp
    have hg : uv ∈ goodFiber M T := fun j => ⟨(htr j).1, (htr j).2.1⟩
    have ⟨hJp, hJle⟩ := compression_log_det M hM _ (fun j => (htr j).2.1)
    change 0 < jacobian M T uv at hJp
    have hW : W uv = jacobian M T uv / gaussianDensity uv.1 := by
      change jacobianWeight M T uv = _
      rw [jacobianWeight, indicator_of_mem hg, abs_of_pos hJp]
    have hJlog : (∑ j, (∑ i, M i j ^ 2) *
        (Real.log (φ (liftFiber M uv j)) - Real.log (f (T (liftFiber M uv j))))) ≤
        Real.log (jacobian M T uv) := by
      have he (j : Fin n) : Real.log (deriv T (liftFiber M uv j)) =
          Real.log (φ (liftFiber M uv j)) - Real.log (f (T (liftFiber M uv j))) := by
        have hp := (htr j).2.1
        have hfpos := pos_of_mul_pos_left ((htr j).2.2.symm ▸ φ_pos _) hp.le
        have hh := congrArg Real.log (htr j).2.2
        rw [Real.log_mul hfpos.ne' hp.ne'] at hh
        linarith
      simpa only [jacobian, he] using hJle
    have hRp : 0 < R uv := mul_pos hqp (hW.symm ▸ div_pos hJp (gaussianDensity_pos _))
    have hI := Real.log_le_sub_one_of_pos hRp
    change Real.log (q (Y uv) * W uv) ≤ R uv - 1 at hI
    rw [hW, Real.log_mul hqp.ne' (div_pos hJp (gaussianDensity_pos _)).ne',
      Real.log_div hJp.ne' (gaussianDensity_pos _).ne'] at hI
    dsimp only [G, L]
    linarith
  obtain ⟨hw, hb⟩ := entropy_bound_of_log_le Y hYm q hq hqn hqLaw G hGi hlog hGe
  exact ⟨PsdPermanent.entropy q, ⟨q, hq, hqn, hLaw.symm ▸ hqLaw, hw, rfl⟩, hb⟩

