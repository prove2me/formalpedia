-- Prove2me | solution 1 for PurifMetrology.lemma_S5
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:16:03.373168+00:00
-- url     : https://prove2.me/submissions/6f73d77b-55e9-45ff-85d8-9b469a722340

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace ZhouTrace
open Matrix
variable {m d r : ℕ}

/-- Summing over the environment contracts the two columns of the unitary. -/
theorem traceColumns (U : Matrix.unitaryGroup (Fin r) ℂ) (X Y : Fin r → ℂ) :
    (∑ c, (∑ j, X j * U.val c j) * star (∑ k, Y k * U.val c k)) =
    ∑ j, X j * star (Y j) := by
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [Finset.sum_comm]
  trans ∑ k, (X k * star (Y j)) * ((1 : Matrix (Fin r) (Fin r) ℂ) j k)
  · rw [← Matrix.UnitaryGroup.star_mul_self U]
    refine Fintype.sum_congr _ _ fun k => ?_
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun c => ?_
    ring
  · simp [Matrix.one_apply]

open PurifMetrology
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- The marginal of the purification is independent of the environmental unitary. -/
theorem partialTrace (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin d) :
    (∑ c, purU hrd lam e θ U (a,c) * star (purU hrd lam e θ U (b,c))) = ρ θ a b := by
  let X (x : Fin d) (j : Fin r) :=
    (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * e (Fin.castLE hrd j) θ x
  refine (traceColumns U (X a) (X b)).trans ?_
  rw [hS.decomp θ hθ, Matrix.sum_apply]
  apply Fintype.sum_of_injective (Fin.castLE hrd) (Fin.castLE_injective hrd)
  · intro i hi
    have hz : r ≤ i.val := by
      by_contra! h
      exact hi ⟨⟨i.val,h⟩,rfl⟩
    simp [hS.zero θ hθ i hz]
  · intro j
    have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
    have hs : (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) ^ 2 = lam (Fin.castLE hrd j) θ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← hs]
    ring

/-- The trace condition normalizes the purified vector. -/
theorem norm (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    star (purU hrd lam e θ U) ⬝ᵥ purU hrd lam e θ U = 1 := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Eq.trans ?_ (hS.trace_one θ hθ)
  refine Fintype.sum_congr _ _ fun a => ?_
  refine Eq.trans ?_ (partialTrace hrd hS hθ U a a)
  refine Fintype.sum_congr _ _ fun c => ?_
  exact mul_comm _ _

end ZhouTrace

namespace ZhouQfi
open Matrix PurifMetrology

/-- In the spectral basis the differentiated projector equation forces every
nonzero entry of the first derivative to have eigenvalue sum exactly one. -/
theorem qfim_eq {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (h : (A x).IsHermitian) (i j : ι)
    (hi : pderiv A x i * A x + A x * pderiv A x i = pderiv A x i) :
    qfim A x i j = 2 * (pderiv A x i * pderiv A x j).trace.re := by
  let T := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star h.eigenvectorUnitary)
  have he (M : Matrix n n ℂ) (k l : n) :
      star (WithLp.ofLp (h.eigenvectorBasis k)) ⬝ᵥ (M *ᵥ WithLp.ofLp (h.eigenvectorBasis l)) =
        T M k l := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc]
    rfl
  have ht (M : Matrix n n ℂ) : (T M).trace = M.trace := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle, h.eigenvectorUnitary.2.2,
      Matrix.one_mul]
  have hd : T (A x) = diagonal (RCLike.ofReal ∘ h.eigenvalues) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  have ha := congrArg (fun M => T M) hi
  simp only [map_add, map_mul, hd] at ha
  rw [qfim, dif_pos h, of_apply, ← ht (pderiv A x i * pderiv A x j), map_mul]
  simp only [he, trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply congrArg (fun t : ℝ => 2 * t)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hz : T (pderiv A x i) k l = 0
  · simp [hz]
  have hb := congrArg (fun M => M k l) ha
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal] at hb
  have hs : h.eigenvalues k + h.eigenvalues l = 1 := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hz
    rw [Complex.ofReal_add, Complex.ofReal_one, one_mul, add_mul, add_comm,
      mul_comm (h.eigenvalues l : ℂ)]
    exact hb
  simp [hs]

open Filter Topology

theorem idem_deriv_line {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι) (i : ι)
    (h : ∀ᶠ y in 𝓝 x, A y * A y = A y)
    (hd : ∀ a b, LineDifferentiableAt ℝ (fun y => A y a b) x (EuclideanSpace.single i 1)) :
    pderiv A x i * A x + A x * pderiv A x i = pderiv A x i := by
  let v := EuclideanSpace.single i (1 : ℝ)
  have h₁ (a b) : HasDerivAt (fun t : ℝ => A (x + t • v) a b) (pderiv A x i a b) 0 :=
    (hd a b).hasLineDerivAt
  ext a b : 1
  have h₂ : HasLineDerivAt ℝ (fun y => (A y * A y) a b)
      ((pderiv A x i * A x + A x * pderiv A x i) a b) x v := by
    simp only [HasLineDerivAt, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro c _
    simpa only [zero_smul, add_zero] using (h₁ a c).fun_mul (h₁ c b)
  have he : (fun y => A y a b) =ᶠ[𝓝 x] (fun y => (A y * A y) a b) := by
    filter_upwards [h] with y hy
    exact congrArg (fun M => M a b) hy.symm
  exact (h₂.congr_of_eventuallyEq he).lineDeriv.symm

theorem idem_deriv {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι) (i : ι)
    (h : ∀ᶠ y in 𝓝 x, A y * A y = A y)
    (hd : ∀ a b, DifferentiableAt ℝ (fun y => A y a b) x) :
    pderiv A x i * A x + A x * pderiv A x i = pderiv A x i :=
  idem_deriv_line A x i h fun a b => (hd a b).lineDifferentiableAt

end ZhouQfi

namespace ZhouSmooth
open Matrix PurifMetrology NormedSpace Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

variable {m d r : ℕ}
abbrev Param (r : ℕ) := EuclideanSpace ℝ (Fin (r ^ 2 - 1))
abbrev Sys (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Both (m r : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin (r ^ 2 - 1))
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Gen (r : ℕ) := Fin (r ^ 2 - 1) → Mat r

variable {S : Set (Sys m)}
    {ρ : Sys m → Mat d}
    {lam : Fin d → Sys m → ℝ}
    {e : Fin d → Sys m → (Fin d → ℂ)}
    {θ : Sys m}
    {H : Gen r}

lemma unitaryExp (hH : IsTracelessHermitianBasis H) (φ : Param r) :
    expChart H φ ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  let X := -Complex.I • ∑ i, (φ i : ℂ) • H i
  have hX : star X = -X := by
    have hb (i) := (hH.1 i).eq
    rw [Matrix.star_eq_conjTranspose]
    simp [X, Matrix.conjTranspose_sum, hb]
  change exp X ∈ unitary (Mat r)
  rw [Unitary.mem_iff, star_exp, hX, ← Matrix.exp_add_of_commute _ _
    (Commute.refl X).neg_left, ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right]
  simp

lemma hermitian (hrd : r ≤ d) (lam : Fin d → Sys m → ℝ)
    (e : Fin d → Sys m → (Fin d → ℂ))
    (H : Gen r) (U : Matrix.unitaryGroup (Fin r) ℂ) (θ : Sys m) :
    (purCFamily hrd lam e H U (joinParam θ 0)).IsHermitian := by
  simp only [purCFamily, proj, IsHermitian, conjTranspose_vecMulVec, star_star]

lemma idem (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hH : IsTracelessHermitianBasis H)
    (U : Matrix.unitaryGroup (Fin r) ℂ) {x : Both m r} (hx : thetaPart x ∈ S) :
    purCFamily hrd lam e H U x * purCFamily hrd lam e H U x =
      purCFamily hrd lam e H U x := by
  let V : Matrix.unitaryGroup (Fin r) ℂ := ⟨expChart H (phiPart x), unitaryExp hH _⟩
  have hn := ZhouTrace.norm hrd hS hx (V * U)
  change star (purC hrd lam e H U (thetaPart x) (phiPart x)) ⬝ᵥ
    purC hrd lam e H U (thetaPart x) (phiPart x) = 1 at hn
  simp only [purCFamily, proj, Matrix.vecMulVec_mul_vecMulVec, hn, one_smul]

lemma ctTheta : ContDiff ℝ 1 (thetaPart : Both m r → Sys m) := by
  apply (contDiff_piLp 2).mpr
  intro j
  exact (EuclideanSpace.proj (Sum.inl j) : Both m r →L[ℝ] ℝ).contDiff

lemma ctPhi : ContDiff ℝ 1 (phiPart : Both m r → Param r) := by
  apply (contDiff_piLp 2).mpr
  intro j
  exact (EuclideanSpace.proj (Sum.inr j) : Both m r →L[ℝ] ℝ).contDiff

lemma ctJoin : ContDiff ℝ 1 (fun θ : Sys m => (joinParam θ (0 : Param r))) := by
  apply (contDiff_piLp 2).mpr
  rintro (j|j)
  · exact (EuclideanSpace.proj j : Sys m →L[ℝ] ℝ).contDiff
  · exact contDiff_const

lemma ctChart (H : Gen r) : ContDiff ℝ 1 (expChart H) := by
  have expC : ContDiff ℝ 1 (exp : Mat r → Mat r) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  unfold expChart
  apply expC.comp
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro i _
  exact (Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj i : Param r →L[ℝ] ℝ).contDiff).smul contDiff_const

set_option maxHeartbeats 800000 in
lemma ctPur (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (z : Both m r × Mat r) (hz : thetaPart z.1 ∈ S) (a : Fin d × Fin r) :
    ContDiffAt ℝ 1 (fun p : Both m r × Mat r =>
      purC hrd lam e H p.2 (thetaPart p.1) (phiPart p.1) a) z := by
  have cθ : ContDiff ℝ 1 (fun p : Both m r × Mat r => thetaPart p.1) :=
    ctTheta.comp contDiff_fst
  have cφ : ContDiff ℝ 1 (fun p : Both m r × Mat r => phiPart p.1) :=
    ctPhi.comp contDiff_fst
  have cM : ContDiff ℝ 1 (fun p : Both m r × Mat r => expChart H (phiPart p.1) * p.2) :=
    ((ctChart H).comp cφ).mul contDiff_snd
  unfold purC purU
  apply ContDiffAt.sum
  intro j _
  let k := Fin.castLE hrd j
  have cl : ContDiffAt ℝ 1 (lam k) (thetaPart z.1) :=
    ((hS.smooth_lam k).contDiffAt (hSo.mem_nhds hz)).of_le (by norm_num)
  have ce : ContDiffAt ℝ 1 (fun θ => e k θ a.1) (thetaPart z.1) :=
    ((hS.smooth_e k a.1).contDiffAt (hSo.mem_nhds hz)).of_le (by norm_num)
  have csq := (cl.sqrt (hS.pos _ hz k j.isLt).ne').comp z cθ.contDiffAt
  have cM' := (Matrix.entryLinearMap ℝ ℂ a.2 j).toContinuousLinearMap.contDiff.comp cM
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z csq).mul
    (ce.comp z cθ.contDiffAt)).mul cM'.contDiffAt

lemma ctFamily (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (z : Both m r × Mat r) (hz : thetaPart z.1 ∈ S) (a b : Fin d × Fin r) :
    ContDiffAt ℝ 1 (fun p : Both m r × Mat r =>
      purCFamily hrd lam e H p.2 p.1 a b) z := by
  exact (ctPur hrd hS hSo H z hz a).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp z (ctPur hrd hS hSo H z hz b))


lemma fixedLine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E × F → ℂ) (x : E) (U : F)
    (h : ContDiffAt ℝ 1 g (x,U)) (v : E) :
    lineDeriv ℝ (fun y => g (y,U)) x v = fderiv ℝ g (x,U) (v,0) := by
  apply HasLineDerivAt.lineDeriv
  have hd := (h.differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt (v,0)
  simpa [HasLineDerivAt, Prod.mk_add_mk] using hd

set_option maxHeartbeats 800000 in
lemma cont (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    ContinuousOn (fun p : Sys m × Matrix.unitaryGroup (Fin r) ℂ =>
      pderiv (purCFamily hrd lam e H p.2) (joinParam p.1 0) i) (S ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro a b
  let f : Both m r × Mat r → ℂ := fun p => purCFamily hrd lam e H p.2 p.1 a b
  let T := ↥(S ×ˢ (Set.univ : Set (Matrix.unitaryGroup (Fin r) ℂ)))
  let j : T → Both m r × Mat r := fun p => (joinParam p.val.1 0, p.val.2.val)
  have cj : Continuous j :=
    (ctJoin.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hf (p : T) : ContDiffAt ℝ 1 f (j p) :=
    ctFamily hrd hS hSo H (j p) p.property.1 a b
  let v : Both m r := EuclideanSpace.single i 1
  change Continuous (fun p : T => lineDeriv ℝ (fun y => f (y,(j p).2)) (j p).1 v)
  have heq (p : T) : lineDeriv ℝ (fun y => f (y,(j p).2)) (j p).1 v =
      fderiv ℝ f (j p) (v,0) := fixedLine f _ _ (hf p) v
  simp_rw [heq]
  rw [continuous_iff_continuousAt]
  intro p
  exact ((hf p).continuousAt_fderiv one_ne_zero |>.comp cj.continuousAt).clm_apply
    continuousAt_const

/-- Every parameter derivative of the purification is tangent to the projector locus. -/
lemma deriv (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (hH : IsTracelessHermitianBasis H) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hθ : θ ∈ S) (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    let A := purCFamily hrd lam e H U
    let x := joinParam θ (0 : Param r)
    pderiv A x i * A x + A x * pderiv A x i = pderiv A x i := by
  let x := joinParam θ (0 : Param r)
  apply ZhouQfi.idem_deriv
  · have hx : thetaPart x ∈ S := hθ
    have he : ∀ᶠ y in 𝓝 x, thetaPart y ∈ S := ctTheta.continuous.continuousAt
      (hSo.mem_nhds hx)
    filter_upwards [he] with y hy using idem hrd hS hH U hy
  intro a b
  have hf := ctFamily hrd hS hSo H (x,U.val) hθ a b
  have hj : DifferentiableAt ℝ (fun y => (y,U.val)) x :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  exact (hf.differentiableAt one_ne_zero).comp x hj

end
end ZhouSmooth

namespace ZhouCompact
open Matrix
open scoped Matrix.Norms.L2Operator

theorem unitaryCompact (r : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin r) ℂ) := by
  let M := Matrix (Fin r) (Fin r) ℂ
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : M) (‖(1 : M)‖ + 1)).of_isClosed_subset
    isClosed_unitary ?_
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : star U * U = 1 := hU.1
  have e : ‖star U * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
  rw [h] at e
  change ‖U‖ ≤ ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ + 1
  nlinarith [sq_nonneg (‖U‖ - 1)]

end ZhouCompact

namespace ZhouUpper
open Matrix PurifMetrology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {m d r : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ}

/-- The pure-state formula makes continuity independent of any choice of eigenbasis. -/
lemma contQ (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (hH : IsTracelessHermitianBasis H) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × Matrix.unitaryGroup (Fin r) ℂ =>
      qfim (purCFamily hrd lam e H p.2) (joinParam p.1 0)) (S ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  have hd k := continuousOn_iff_continuous_domRestrict.mp (ZhouSmooth.cont hrd hS hSo H k)
  have C := Complex.continuous_re.comp ((hd i).mul (hd j)).matrix_trace
  refine (continuous_const (y := (2 : ℝ)) |>.mul C).congr ?_
  intro p
  exact (ZhouQfi.qfim_eq (ZhouSmooth.hermitian hrd lam e H p.val.2 p.val.1) i j
    (ZhouSmooth.deriv hrd hS hSo hH p.val.2 p.property.1 i)).symm

lemma hermQ (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (hH : IsTracelessHermitianBasis H) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hθ : θ ∈ S) :
    (qfim (purCFamily hrd lam e H U) (joinParam θ 0)).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have hh := ZhouSmooth.hermitian hrd lam e H U θ
  have hd := ZhouSmooth.deriv hrd hS hSo hH U hθ
  rw [star_trivial, ZhouQfi.qfim_eq hh i j (hd i), ZhouQfi.qfim_eq hh j i (hd j),
    Matrix.trace_mul_comm]

lemma upper {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (ha : A.IsHermitian) {L : ℝ} (hL : ‖A‖ ≤ L) :
    (L • (1 : Matrix n n ℝ) - A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (Matrix.isHermitian_one.smul (show IsSelfAdjoint L from star_trivial _)).sub ha
  intro x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg, dotProduct_comm (star x),
    dotProduct_comm (star x)]
  let v := (EuclideanSpace.equiv n ℝ).symm x
  let w := (EuclideanSpace.equiv n ℝ).symm (A *ᵥ x)
  have hn : ‖w‖ ≤ ‖A‖ * ‖v‖ := Matrix.l2_opNorm_mulVec A v
  have hi : ⟪v, w⟫ ≤ L * ⟪v, v⟫ := by
    calc
      _ ≤ ‖⟪v, w⟫‖ := le_abs_self _
      _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
      _ ≤ ‖v‖ * (L * ‖v‖) := mul_le_mul_of_nonneg_left (hn.trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by rw [real_inner_self_eq_norm_sq]; ring
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hi
  exact hi

theorem s5 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∃ L : ℝ, 0 < L ∧ ∀ Uc : Matrix.unitaryGroup (Fin r) ℂ, ∀ θ ∈ closure Θ,
      (L • (1 : Matrix (Fin m ⊕ Fin (r ^ 2 - 1)) (Fin m ⊕ Fin (r ^ 2 - 1)) ℝ) -
        qfim (purCFamily hrd lam e H Uc) (joinParam θ 0)).PosSemidef := by
  have := ZhouCompact.unitaryCompact r
  have hk := hA.isBounded.isCompact_closure.prod
    (isCompact_univ (X := Matrix.unitaryGroup (Fin r) ℂ))
  have hc := contQ hrd hA.regular.spectral hA.isOpen_ext hH
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono hA.closure_subset (Set.Subset.refl _)))
  refine ⟨max L 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro U θ hθ
  exact upper (hermQ hrd hA.regular.spectral hA.isOpen_ext hH U (hA.closure_subset hθ))
    ((hL (θ,U) ⟨hθ,Set.mem_univ _⟩).trans (le_max_left _ _))

end ZhouUpper

open PurifMetrology Matrix

theorem solution {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∃ L : ℝ, 0 < L ∧ ∀ Uc : Matrix.unitaryGroup (Fin r) ℂ, ∀ θ ∈ closure Θ,
      (L • (1 : Matrix (Fin m ⊕ Fin (r ^ 2 - 1)) (Fin m ⊕ Fin (r ^ 2 - 1)) ℝ) -
        qfim (purCFamily hrd lam e H Uc) (joinParam θ 0)).PosSemidef := by
  exact ZhouUpper.s5 hrd Θ Θd ρ lam e hA H hH
