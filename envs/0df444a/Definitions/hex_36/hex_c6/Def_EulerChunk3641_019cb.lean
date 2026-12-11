-- Prove2me | Definitions.hex_36.hex_c6.Def_EulerChunk3641_019cb
-- name    : EulerChunk3641_019cb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:40:09.067513+00:00
-- url     : https://prove2.me/theorems/36c68d99-61ff-5149-baa1-eef3e5584f12
-- title:
--   EulerChunk3641_019cb
-- statement:
--   EulerChunk3641_019cb is the next chunk after EulerChunk3641_019ca in the Euler chunk development. Its sole first import is Definitions.Def_EulerChunk3641_019ca, now published on the server (PUBLISHED run515 1st poll, job dbd2a751-fc4f-4dc8-9634-da96ae0ea9c4, theorem_id f401c626-e076-5d69-a0c5-3e371bb47cdd, server sha c9a28a2d == posted). The header is complete with sole L1 to 019ca per staging metadata (109 imports stripped, genuine EXIT0). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments; gate515 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019cb (6.9s) WALL 8.20s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (wave2/euler-chunk/sandbox; sandbox byte-identical, sha asserted; sandbox-clear 5s, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/euler/019cb-successor/metadata.json (69542203).

import Definitions.hex_f4.hex_01.Def_EulerChunk3641_019ca

section EulerChunkUnit

/-! Exact Jacobian composition for the child displacement. -/

noncomputable section

namespace EulerChildParticleTime

variable {K E : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem displacement_jacobian (P D : SmoothTimeField K E E) (t : K) (x : E) :
    ContinuousLinearMap.id ℝ E + fderiv ℝ ((displacement P D).field t : E → E) x =
      (ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) (x+D.field t x)).comp
        (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) x) := by
  have hi := (hasFDerivAt_id x).add ((D.smooth t).differentiable (by simp) x).hasFDerivAt
  have ho := (hasFDerivAt_id (x+D.field t x)).add
    ((P.smooth t).differentiable (by simp) (x+D.field t x)).hasFDerivAt
  have hc := ho.comp x hi
  have hh := (hasFDerivAt_id x).add
    (((displacement P D).smooth t).differentiable (by simp) x).hasFDerivAt
  apply hh.unique
  apply hc.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y => map_composition P D t y)

theorem displacement_det_one [FiniteDimensional ℝ E]
    (P D : SmoothTimeField K E E) (t : K)
    (hP : ∀ y, (ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) y).det=1)
    (hD : ∀ y, (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) y).det=1)
    (x : E) :
    (ContinuousLinearMap.id ℝ E + fderiv ℝ ((displacement P D).field t : E → E) x).det=1 := by
  rw [displacement_jacobian]
  change LinearMap.det
    ((ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) (x+D.field t x)).toLinearMap.comp
      (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) x).toLinearMap)=1
  rw [LinearMap.det_comp]
  change (ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) (x+D.field t x)).det *
    (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) x).det=1
  rw [hP,hD,mul_one]

end EulerChildParticleTime
end
end EulerChunkUnit

section EulerChunkUnit

/-! Initial identity and determinant one for the actual child coefficient
map. These invariants pass directly to the next parent coefficient data. -/

noncomputable section

namespace EulerPhysicalGraphFlowBounds.Data

open Set EulerLiftedGradientSpace EulerSmoothBanachFlow EulerGraphInvariantFlow

variable {P T : ℝ} [Fact (0 < P)] (G : EulerPhysicalGraphFlowBounds.Data P T)
  (k : ℝ) (m : Vector3) (ell : ℝ)

theorem physicalDisplacementCoefficient_zero (x : Vector3) :
    (G.physicalDisplacementCoefficient k m ell).field ⟨0,le_rfl,G.time_nonneg⟩ x=0 := by
  rw [physicalDisplacementCoefficient,physicalCoefficient_apply,G.coverDisplacementCoefficient_apply]
  simp only [(flowData T G.time_nonneg G.A).forward_zero,sub_self,Prod.fst_zero,smul_zero]

theorem physicalDisplacementCoefficient_det_one
    (hgraph : ∀ t z, graphConstraint k m (G.A.field t z)=0) (hell : 0 < ell)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    (ContinuousLinearMap.id ℝ Vector3 +
      fderiv ℝ ((G.physicalDisplacementCoefficient k m ell).field t : Vector3 → Vector3) x).det=1 := by
  let C := G.physicalDisplacementCoefficient k m ell
  have he : (fun y => y+C.field t y) =
      (flowData T G.time_nonneg (physicalCoefficient k m T G.A ell)).forward t := by
    funext y
    change y+(G.physicalDisplacementCoefficient k m ell).field t y=_
    rw [G.physicalDisplacementCoefficient_eq k m ell hell,
      G.displacementField_eq k m hgraph ell hell,displacement_eq]
    abel
  have hj : fderiv ℝ (fun y => y+C.field t y) x =
      ContinuousLinearMap.id ℝ Vector3 + fderiv ℝ (C.field t : Vector3 → Vector3) x :=
    ((hasFDerivAt_id x).add ((C.smooth t).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [he] at hj
  change (ContinuousLinearMap.id ℝ Vector3 + fderiv ℝ (C.field t : Vector3 → Vector3) x).det=1
  rw [← hj]
  exact forward_det_one T G.time_nonneg (physicalCoefficient k m T G.A ell)
    (physicalCoefficient_trace_zero k m T G.A hgraph G.divergence ell hell.ne') t x

theorem childDisplacementCoefficient_zero
    (PD : SmoothTimeField (Icc (0 : ℝ) T) Vector3 Vector3)
    (hPD : ∀ x, PD.field ⟨0,le_rfl,G.time_nonneg⟩ x=0) (x : Vector3) :
    (EulerChildParticleTime.displacement PD (G.physicalDisplacementCoefficient k m ell)).field
      ⟨0,le_rfl,G.time_nonneg⟩ x=0 := by
  rw [EulerChildParticleTime.displacement_apply,G.physicalDisplacementCoefficient_zero,
    add_zero,hPD]

theorem childDisplacementCoefficient_det_one
    (hgraph : ∀ t z, graphConstraint k m (G.A.field t z)=0) (hell : 0 < ell)
    (PD : SmoothTimeField (Icc (0 : ℝ) T) Vector3 Vector3)
    (hPD : ∀ t x, (ContinuousLinearMap.id ℝ Vector3 +
      fderiv ℝ (PD.field t : Vector3 → Vector3) x).det=1)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    (ContinuousLinearMap.id ℝ Vector3 +
      fderiv ℝ
        ((EulerChildParticleTime.displacement PD (G.physicalDisplacementCoefficient k m ell)).field t :
          Vector3 → Vector3) x).det=1 :=
  EulerChildParticleTime.displacement_det_one PD (G.physicalDisplacementCoefficient k m ell) t
    (hPD t) (G.physicalDisplacementCoefficient_det_one k m ell hgraph hell t) x

end EulerPhysicalGraphFlowBounds.Data
end
end EulerChunkUnit

section EulerChunkUnit

/-! The frame evolution is derived by differentiating the actual parent
flow. Symmetry of the genuine second derivative supplies the mixed-derivative
identity; no independent strain evolution is assumed. -/

noncomputable section

namespace EulerPacketPhysicalTransform

open Set Filter InnerProductSpace ContinuousLinearMap EulerLagrangian
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem flow_time_derivative_eq (X u : ℝ × E → E) (q : ℝ × E)
    (hX : DifferentiableAt ℝ X q)
    (hflow : HasDerivAt (fun s => X (s,q.2)) (u (q.1,X q)) q.1) :
    fderiv ℝ X q (1,0) = u (q.1,X q) := by
  have h := hX.hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  exact h.unique hflow

omit [CompleteSpace E] in
theorem parent_frame_time (X u : ℝ × E → E) (F : ℝ × E → E →L[ℝ] E)
    (q : ℝ × E) (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Du : (ℝ × E) →L[ℝ] E)
    (hX : ContDiffAt ℝ 2 X q) (hF : HasFDerivAt F DF q)
    (hu : HasFDerivAt u Du (q.1,X q))
    (hframe : F =ᶠ[𝓝 q] fun r => (fderiv ℝ X r).comp (inr ℝ ℝ E))
    (hflow : (fun r => fderiv ℝ X r (1,0)) =ᶠ[𝓝 q] fun r => u (r.1,X r))
    (v : E) : DF (1,0) v = Du (0,F q v) := by
  have hDX : DifferentiableAt ℝ (fderiv ℝ X) q :=
    (hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hFv := hF.clm_apply (hasFDerivAt_const v q)
  have hDXv := hDX.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ),v) q)
  have hv : (fun r => F r v) =ᶠ[𝓝 q] fun r => fderiv ℝ X r (0,v) := by
    filter_upwards [hframe] with r hr
    rw [hr]
    rfl
  have he := hv.fderiv_eq (𝕜 := ℝ)
  rw [hFv.fderiv,hDXv.fderiv] at he
  have hfirst : DF (1,0) v = fderiv ℝ (fderiv ℝ X) q (1,0) (0,v) := by
    have h := congrArg (fun L : (ℝ × E) →L[ℝ] E => L (1,0)) he
    simpa only [add_apply,comp_apply,zero_apply,map_zero,zero_add,flip_apply] using h
  have hDXt := hDX.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ),(0 : E)) q)
  have hUX := hu.comp q ((hasFDerivAt_fst).prodMk (hX.differentiableAt two_ne_zero).hasFDerivAt)
  change HasFDerivAt (fun r => u (r.1,X r)) _ q at hUX
  have het := hflow.fderiv_eq (𝕜 := ℝ)
  rw [hDXt.fderiv,hUX.fderiv] at het
  have hsecond : fderiv ℝ (fderiv ℝ X) q (0,v) (1,0) = Du (0,F q v) := by
    have h := congrArg (fun L : (ℝ × E) →L[ℝ] E => L (0,v)) het
    have hfq := congrArg (fun L : E →L[ℝ] E => L v) hframe.eq_of_nhds
    simp only [comp_apply,inr_apply] at hfq
    simpa only [add_apply,comp_apply,zero_apply,map_zero,zero_add,flip_apply,prod_apply,
      coe_fst',← hfq] using h
  exact hfirst.trans (((hX.isSymmSndFDerivAt (by simp)).eq (1,0) (0,v)).trans hsecond)

/-- The usual flow ODE and Jacobian identity suffice to supply the frame
evolution used by the physical Euler transformation. The identities need
only hold in a neighborhood of the current interior spacetime point. -/
theorem physical_euler_momentum_of_flow
    (κ k : ℝ) (hκ : k*κ=1) (m : E)
    (F : ℝ × E → E →L[ℝ] E) (z : ℝ × (E × ℝ) → E)
    (u : ℝ × E → E) (p Q : ℝ × E → ℝ) (X Y : ℝ × E → E)
    (t : ℝ) (x : E) (A : E ≃L[ℝ] E)
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (Du : (ℝ × E) →L[ℝ] E) (P : E)
    (hleft : ∀ s y, Y (s,X (s,y)) = y)
    (hY : DifferentiableAt ℝ (inverseCoordinates Y) (t,X (t,x)))
    (hX : ContDiffAt ℝ 2 X (t,x))
    (hframe : F =ᶠ[𝓝 (t,x)] fun r => (fderiv ℝ X r).comp (inr ℝ ℝ E))
    (hflow : (fun r => fderiv ℝ X r (1,0)) =ᶠ[𝓝 (t,x)] fun r => u (r.1,X r))
    (hF : HasFDerivAt F DF (t,x)) (hz : HasFDerivAt z Dz (spaceTimeGraph k m (t,x)))
    (hA : F (t,x) = A.toContinuousLinearMap)
    (hu : HasFDerivAt u Du (t,X (t,x)))
    (hp : DifferentiableAt ℝ (fun y => p (t,y)) (X (t,x)))
    (hQ : DifferentiableAt ℝ (fun y => Q (t,y)) x)
    (hQgradient : gradient (fun y => Q (t,y)) x = κ • P)
    (hparent : momentumResidual u p (t,X (t,x)) = 0)
    (hlift : Dz (1,(0,0)) +
      (2 : ℝ) • A.symm (DF (1,0) (z (spaceTimeGraph k m (t,x)))) +
      Dz (0,(κ • z (spaceTimeGraph k m (t,x)),⟪m,z (spaceTimeGraph k m (t,x))⟫_ℝ)) +
      κ • A.symm (DF (0,z (spaceTimeGraph k m (t,x))) (z (spaceTimeGraph k m (t,x)))) +
      A.symm (A.symm.toContinuousLinearMap.adjoint P) = 0) :
    momentumResidual (fun q => u q+physicalVelocity κ k m F z Y q)
      (fun q => p q+physicalPressure Q Y q) (t,X (t,x)) = 0 := by
  have hXt : HasDerivAt (fun s => X (s,x)) (u (t,X (t,x))) t := by
    have h := (hX.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    rw [hflow.eq_of_nhds] at h
    exact h
  have hXs : HasFDerivAt (fun y => X (t,y)) A.toContinuousLinearMap x := by
    have h := (hX.differentiableAt two_ne_zero).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    change HasFDerivAt (fun y => X (t,y)) ((fderiv ℝ X (t,x)).comp (inr ℝ ℝ E)) x at h
    rw [← hframe.eq_of_nhds,hA] at h
    exact h
  have hstrain (v : E) : Du (0,v) = DF (1,0) (A.symm v) := by
    have h := parent_frame_time X u F (t,x) DF Du hX hF hu hframe hflow (A.symm v)
    simpa only [hA,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h.symm
  exact physical_euler_momentum κ k hκ m F z u p Q X Y t x A DF Dz Du P
    hleft hY hXt hXs hF hz hA hu hp hQ hstrain hQgradient hparent hlift

end EulerPacketPhysicalTransform
end
end EulerChunkUnit

section EulerChunkUnit

/-! Divergence under the actual determinant-one pushforward. Jacobi's
formula controls the derivative of the Jacobian, and symmetry of the
second derivative supplies the Piola cancellation. -/

noncomputable section

namespace EulerPacketVolumeDivergence

open Set Filter ContinuousLinearMap EulerSmoothLimit EulerPacketPiola
open scoped Topology ContDiff

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance

theorem coordinateTrace_eq_matrix (A : Space →L[ℝ] Space) :
    coordinateTrace A = (operatorMatrix A).trace := by
  simp only [coordinateTrace,operatorMatrix,Matrix.trace,Matrix.diag,
    sum_apply,comp_apply,apply_apply]
  rfl

theorem operatorMatrix_det (A : Space →L[ℝ] Space) :
    (operatorMatrix A).det = A.det := by
  change (operatorMatrix A).det = LinearMap.det A.toLinearMap
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

theorem coordinateTrace_comp_comm (A B : Space →L[ℝ] Space) :
    coordinateTrace (A.comp B) = coordinateTrace (B.comp A) := by
  rw [coordinateTrace_eq_matrix,coordinateTrace_eq_matrix,
    operatorMatrix_comp,operatorMatrix_comp]
  exact Matrix.trace_mul_comm _ _

theorem coordinateTrace_conjugate (A : Space ≃L[ℝ] Space) (B : Space →L[ℝ] Space) :
    coordinateTrace ((A.toContinuousLinearMap.comp B).comp A.symm.toContinuousLinearMap) =
      coordinateTrace B := by
  rw [coordinateTrace_comp_comm]
  congr 1
  ext v
  simp

/-- A constant unit determinant forces the true logarithmic derivative
of the frame to have zero trace in every direction. -/
theorem determinant_derivative_trace_zero (F : Space → Space →L[ℝ] Space)
    (x v : Space) (A : Space ≃L[ℝ] Space)
    (hA : F x = A.toContinuousLinearMap) (hF : DifferentiableAt ℝ F x)
    (hdet : (fun y => (operatorMatrix (F y)).det) =ᶠ[𝓝 x] fun _ => (1 : ℝ)) :
    coordinateTrace ((fderiv ℝ F x v).comp A.symm.toContinuousLinearMap) = 0 := by
  let L : ℝ → Mat3 := fun s => operatorMatrix (F (x+s•v))
  let M : Mat3 := operatorMatrix ((fderiv ℝ F x v).comp A.symm.toContinuousLinearMap)
  have hline : HasDerivAt (fun s : ℝ => F (x+s•v)) (fderiv ℝ F x v) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F x) (x+(0 : ℝ)•v) := by
      simpa only [zero_smul,add_zero] using hF.hasFDerivAt
    have h := hF'.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v))
    simpa only [Function.comp_def,Pi.add_apply,Pi.smul_apply,id_eq,
      zero_smul,add_zero,one_smul,zero_add] using h
  have hmat : M*L 0 = operatorMatrix (fderiv ℝ F x v) := by
    dsimp only [M,L]
    rw [zero_smul,add_zero,← operatorMatrix_comp]
    congr 1
    ext u
    simp only [comp_apply,hA,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hentry (i j : Fin 3) :
      HasDerivAt (fun s => L s i j) ((M*L 0) i j) 0 := by
    rw [hmat]
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0
      ((ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single j 1)).hasFDerivAt.comp_hasDerivAt 0 hline)
  have hd := EulerDeformationVolume.determinant_hasDerivAt L (fun _ => M) 0 hentry
  have hlim : Tendsto (fun s : ℝ => x+s•v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ => x+s•v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using
      hc.tendsto (0 : ℝ)
  have he : (fun s => (L s).det) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := hdet.comp_tendsto hlim
  have hzero := hd.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq he)
  have hval : (L 0).det = 1 := he.eq_of_nhds
  rw [hval,mul_one] at hzero
  rw [coordinateTrace_eq_matrix]
  exact hzero

/-- The divergence of a genuine volume-preserving pushforward equals the
label-space divergence. Only local C² regularity and local determinant one
are needed at the point. -/
theorem divergence_of_pullback (X v w : Space → Space) (x : Space)
    (A : Space ≃L[ℝ] Space) (hX : ContDiffAt ℝ 2 X x)
    (hA : fderiv ℝ X x = A.toContinuousLinearMap)
    (hdet : (fun y => (operatorMatrix (fderiv ℝ X y)).det) =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w (X x))
    (hpull : (w ∘ X) =ᶠ[𝓝 x] fun y => fderiv ℝ X y (v y)) :
    divergence w (X x) = divergence v x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hs : (fderiv ℝ (fderiv ℝ X) x).flip (v x) = fderiv ℝ (fderiv ℝ X) x (v x) := by
    apply ContinuousLinearMap.ext
    intro a
    exact (hX.isSymmSndFDerivAt (by simp)).eq a (v x)
  have hXA : HasFDerivAt X A.toContinuousLinearMap x := by
    rw [← hA]
    exact (hX.differentiableAt two_ne_zero).hasFDerivAt
  have hd := EulerLagrangian.derivative_pullback_inverse w X A x hXA hw
  rw [hpull.fderiv_eq (𝕜 := ℝ),(hD.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv,
    hA,hs] at hd
  have hz := determinant_derivative_trace_zero (fderiv ℝ X) x (v x) A hA hD hdet
  rw [divergence_eq_trace,← coordinateTrace_eq_linearTrace,hd,add_comp,map_add,
    coordinateTrace_conjugate,hz,add_zero,coordinateTrace_eq_linearTrace]
  rfl

theorem divergence_pushforward (X Y v : Space → Space) (x : Space)
    (A : Space ≃L[ℝ] Space) (hX : ContDiffAt ℝ 2 X x)
    (hA : fderiv ℝ X x = A.toContinuousLinearMap)
    (hdet : (fun y => (operatorMatrix (fderiv ℝ X y)).det) =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (hleft : ∀ y, Y (X y) = y)
    (hY : DifferentiableAt ℝ Y (X x)) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y => fderiv ℝ X (Y y) (v (Y y))) (X x) = divergence v x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hw : DifferentiableAt ℝ (fun y => fderiv ℝ X (Y y) (v (Y y))) (X x) := by
    have hg : DifferentiableAt ℝ (fun y => fderiv ℝ X y (v y)) (Y (X x)) := by
      rw [hleft]
      exact hD.clm_apply hv
    exact hg.comp (X x) hY
  apply divergence_of_pullback X v _ x A hX hA hdet hv hw
  exact Filter.Eventually.of_forall (fun y => by simp only [Function.comp_apply,hleft])

end EulerPacketVolumeDivergence
end
end EulerChunkUnit

section EulerChunkUnit

/-! The classical label Sobolev norm also bounds the actual L² tensor
jets, so a parent satisfying (21) supplies every outer L² input needed
by the volume-preserving composition estimate. -/

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory Filter Finset EulerSmoothLimit EulerMeanSmoothRepresentative
  EulerMeanClassicalWordBounds EulerParameterWordGevrey EulerPacketParentLabelBounds
  EulerGevreyProductLp
open scoped ContDiff

theorem norm_jetLp_le_wordSum (A : SmoothL2Field Space) (n : ℕ) :
    ‖A.jetLp n‖ ≤ wordSum direction (fun a : Space => translation a A.toLp) n 0 := by
  have he : representative A.toLp A.translation_contDiff = A.field :=
    representative_unique A.toLp A.translation_contDiff A.field A.smooth.continuous A.toLp_ae
  have ha (w : Fin n → Fin 3) :
      (ordinaryWord direction A.toLp w : Space → Space) =ᵐ[volume] wordDerivative direction A.field w := by
    simpa only [he] using ordinaryWord_ae direction A.toLp A.translation_contDiff w
  have hm (w : Fin n → Fin 3) : MemLp (wordDerivative direction A.field w) 2 volume :=
    (Lp.memLp (ordinaryWord direction A.toLp w)).ae_eq (ha w)
  let H : (Fin n → Fin 3) → Space → ℝ := fun w x => ‖wordDerivative direction A.field w x‖
  have hn (w : Fin n → Fin 3) : (eLpNorm (H w) 2 volume).toReal = ‖ordinaryWord direction A.toLp w‖ := by
    rw [show H w = fun x => ‖wordDerivative direction A.field w x‖ from rfl,eLpNorm_norm]
    rw [← eLpNorm_congr_ae (ha w),Lp.norm_def]
  have hb := (finite_domination volume (univ : Finset (Fin n → Fin 3)) (iteratedFDeriv ℝ n A.field)
    ((A.smooth.continuous_iteratedFDeriv (m := n) ENat.LEInfty.out).aestronglyMeasurable)
    H (fun w _ => (hm w).norm) (fun x => tensor_le_wordSum A.field n x)).2
  rw [norm_jetLp]
  simpa only [hn,wordSum,ordinaryWord,EulerMeanSolenoidal.translation,
    EulerLpTranslation.translation] using hb

theorem norm_jetLp_le_classicalBlock (A : SmoothL2Field Space) (q n : ℕ) :
    ‖A.jetLp n‖ ≤ classicalBlockSize direction q A.toLp A.translation_contDiff n := by
  apply (norm_jetLp_le_wordSum A n).trans
  refine le_trans ?_ (le_of_eq
    (classicalBlockSize_eq direction q A.toLp A.translation_contDiff n).symm)
  unfold wordSum block
  exact sum_le_sum (fun w _ => norm_le_baseSize direction q _ 0)

theorem hasJetBound_of_labelBound (A : SmoothL2Field Space) (K : ℝ)
    (h : HasLabelBound K A) : A.HasJetBound K K := by
  intro n
  exact (norm_jetLp_le_classicalBlock A 6 n).trans
    ((h n).trans_eq (by rw [pow_succ]; ring))

theorem sup_bound_of_labelBound (A : SmoothL2Field Space) (K : ℝ)
    (h : HasLabelBound K A) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n A.field x‖ ≤ (embeddingCost*K)*K^n*(n.factorial : ℝ)^2 := by
  have hb := field_tensor_gevrey A.toLp A.translation_contDiff A.field A.smooth.continuous A.toLp_ae
    6 (by norm_num) K K (source_block_bound A.toLp A.translation_contDiff K h) n x
  simpa only [EulerGevrey.majorant,Nat.add_zero,mul_assoc] using hb

end EulerLpTranslation.SmoothL2Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual three fields in the chain rule for X(t,Y(t,a)) have
Gevrey L² bounds. The parent is controlled by its physical-label H⁶
norm, and Y preserves volume. The new radius is linear in the inner
radius, with only polynomial dependence on the parent and amplitudes. -/

noncomputable section

namespace EulerChildParticleFieldBounds

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerPacketParentLabelBounds EulerGevrey
open scoped ContDiff

structure Data where
  parentDisplacement : SmoothL2Field Space
  parentVelocity : SmoothL2Field Space
  parentAcceleration : SmoothL2Field Space
  K : ℝ
  K_one : 1 ≤ K
  parentDisplacement_bound : HasLabelBound K parentDisplacement
  parentVelocity_bound : HasLabelBound K parentVelocity
  parentAcceleration_bound : HasLabelBound K parentAcceleration
  displacement : SmoothL2Field Space
  velocity : SmoothL2Field Space
  acceleration : SmoothL2Field Space
  amp : ℝ
  rad : ℝ
  amp_one : 1 ≤ amp
  rad_one : 1 ≤ rad
  displacement_bound : displacement.HasJetBound amp rad
  velocity_bound : velocity.HasJetBound amp rad
  acceleration_bound : acceleration.HasJetBound amp rad
  displacement_sup : HasSupBound displacement.field amp rad
  velocity_sup : HasSupBound velocity.field amp rad
  volume_preserving : MeasurePreserving (fun x => x+displacement.field x) volume volume

namespace Data

variable (G : Data)

def inner (x : Space) : Space := x+G.displacement.field x
def compositionRadius (s : ℝ) : ℝ := (1+G.rad)*((1+G.amp)*s+2)
def radius : ℝ := G.compositionRadius (16*G.K)+G.rad
def firstAmplitude : ℝ := (embeddingCost*G.K)*G.K
def secondAmplitude : ℝ := G.firstAmplitude*(4*G.K)
def amplitude : ℝ := G.K+G.amp+9*G.firstAmplitude*G.amp+9*G.secondAmplitude*G.amp^2

theorem K_nonneg : 0 ≤ G.K := le_trans zero_le_one G.K_one
theorem amp_nonneg : 0 ≤ G.amp := le_trans zero_le_one G.amp_one
theorem rad_nonneg : 0 ≤ G.rad := le_trans zero_le_one G.rad_one
theorem compositionRadius_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ G.compositionRadius s := by
  have := G.amp_nonneg
  have := G.rad_nonneg
  unfold compositionRadius
  positivity
theorem radius_nonneg : 0 ≤ G.radius :=
  add_nonneg (G.compositionRadius_nonneg _ (mul_nonneg (by norm_num) G.K_nonneg)) G.rad_nonneg
theorem rad_le_radius : G.rad ≤ G.radius :=
  le_add_of_nonneg_left (G.compositionRadius_nonneg _ (mul_nonneg (by norm_num) G.K_nonneg))
theorem firstAmplitude_nonneg : 0 ≤ G.firstAmplitude :=
  mul_nonneg (mul_nonneg embeddingCost_nonneg G.K_nonneg) G.K_nonneg
theorem secondAmplitude_nonneg : 0 ≤ G.secondAmplitude :=
  mul_nonneg G.firstAmplitude_nonneg (mul_nonneg (by norm_num) G.K_nonneg)
theorem amplitude_nonneg : 0 ≤ G.amplitude := by
  have := G.K_nonneg
  have := G.amp_nonneg
  have := G.firstAmplitude_nonneg
  have := G.secondAmplitude_nonneg
  unfold amplitude
  positivity

theorem compositionRadius_le_radius (s : ℝ) (hs : s ≤ 16*G.K) : G.compositionRadius s ≤ G.radius := by
  calc
    G.compositionRadius s ≤ G.compositionRadius (16*G.K) := by
      unfold compositionRadius
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hs (add_nonneg zero_le_one G.amp_nonneg)) (le_refl (2 : ℝ)))
        (add_nonneg zero_le_one G.rad_nonneg)
    _ ≤ G.radius := le_add_of_nonneg_right G.rad_nonneg

theorem inner_smooth : ContDiff ℝ ∞ G.inner := contDiff_id.add G.displacement.smooth
theorem inner_positive (n : ℕ) (hn : 0 < n) (x : Space) :
    ‖iteratedFDeriv ℝ n G.inner x‖ ≤ (1+G.amp)*(1+G.rad)^n*(n.factorial : ℝ)^2 :=
  positive_id_add_bound G.displacement.field G.displacement.smooth G.amp G.rad
    G.amp_nonneg G.rad_nonneg G.displacement_sup n hn x

def parentComposed (U : SmoothL2Field Space) (hU : HasLabelBound G.K U) : SmoothL2Field Space :=
  composeField G.inner G.inner_smooth G.volume_preserving (1+G.amp) (1+G.rad)
    (by linarith [G.amp_nonneg]) (by linarith [G.rad_nonneg]) G.inner_positive
    U G.K G.K G.K_nonneg G.K_nonneg (hasJetBound_of_labelBound U G.K hU)

theorem parentComposed_bound (U : SmoothL2Field Space) (hU : HasLabelBound G.K U) :
    (G.parentComposed U hU).HasJetBound G.K G.radius := by
  have h := composeField_bound G.inner G.inner_smooth G.volume_preserving (1+G.amp) (1+G.rad)
    (by linarith [G.amp_nonneg]) (by linarith [G.rad_nonneg]) G.inner_positive
    U G.K G.K G.K_nonneg G.K_nonneg (hasJetBound_of_labelBound U G.K hU)
  exact h.mono G.K_nonneg (G.compositionRadius_nonneg G.K G.K_nonneg) le_rfl
    (G.compositionRadius_le_radius G.K (by nlinarith [G.K_nonneg]))

def firstCoefficient (U : SmoothL2Field Space) (x : Space) : Space →L[ℝ] Space :=
  fderiv ℝ U.field (G.inner x)
def secondCoefficient (U : SmoothL2Field Space) (x : Space) : Space →L[ℝ] Space →L[ℝ] Space :=
  fderiv ℝ (fderiv ℝ U.field) (G.inner x)

theorem firstCoefficient_smooth (U : SmoothL2Field Space) : ContDiff ℝ ∞ (G.firstCoefficient U) :=
  (U.smooth.fderiv_right (m := ∞) (by simp)).comp G.inner_smooth
theorem secondCoefficient_smooth (U : SmoothL2Field Space) : ContDiff ℝ ∞ (G.secondCoefficient U) :=
  ((U.smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp G.inner_smooth

theorem firstCoefficient_bound (U : SmoothL2Field Space) (hU : HasLabelBound G.K U) :
    HasSupBound (G.firstCoefficient U) G.firstAmplitude G.radius := by
  have hu : HasSupBound U.field (embeddingCost*G.K) G.K := sup_bound_of_labelBound U G.K hU
  have hd := hu.derivative (mul_nonneg embeddingCost_nonneg G.K_nonneg) G.K_nonneg
  have hc := hd.comp G.inner_smooth (U.smooth.fderiv_right (m := ∞) (by simp))
    G.firstAmplitude_nonneg (by linarith [G.amp_nonneg]) (by linarith [G.rad_nonneg])
    (mul_nonneg (by norm_num) G.K_nonneg) G.inner_positive
  exact hc.mono G.firstAmplitude_nonneg (G.compositionRadius_nonneg _ (by nlinarith [G.K_nonneg]))
    le_rfl (G.compositionRadius_le_radius (4*G.K) (by nlinarith [G.K_nonneg]))

theorem secondCoefficient_bound (U : SmoothL2Field Space) (hU : HasLabelBound G.K U) :
    HasSupBound (G.secondCoefficient U) G.secondAmplitude G.radius := by
  have hu : HasSupBound U.field (embeddingCost*G.K) G.K := sup_bound_of_labelBound U G.K hU
  have hd := (hu.derivative (mul_nonneg embeddingCost_nonneg G.K_nonneg) G.K_nonneg).derivative
    G.firstAmplitude_nonneg (mul_nonneg (by norm_num) G.K_nonneg)
  have hc := hd.comp G.inner_smooth
    ((U.smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))
    G.secondAmplitude_nonneg (by linarith [G.amp_nonneg]) (by linarith [G.rad_nonneg])
    (by nlinarith [G.K_nonneg]) G.inner_positive
  have he : (4 : ℝ)*(4*G.K)=16*G.K := by ring
  rw [he] at hc
  exact hc.mono G.secondAmplitude_nonneg (G.compositionRadius_nonneg _ (by nlinarith [G.K_nonneg]))
    le_rfl (G.compositionRadius_le_radius (16*G.K) le_rfl)

theorem velocity_bound_radius : G.velocity.HasJetBound G.amp G.radius :=
  G.velocity_bound.mono G.amp_nonneg G.rad_nonneg le_rfl G.rad_le_radius
theorem acceleration_bound_radius : G.acceleration.HasJetBound G.amp G.radius :=
  G.acceleration_bound.mono G.amp_nonneg G.rad_nonneg le_rfl G.rad_le_radius
theorem displacement_bound_radius : G.displacement.HasJetBound G.amp G.radius :=
  G.displacement_bound.mono G.amp_nonneg G.rad_nonneg le_rfl G.rad_le_radius
theorem velocity_sup_radius : HasSupBound G.velocity.field G.amp G.radius :=
  G.velocity_sup.mono G.amp_nonneg G.rad_nonneg le_rfl G.rad_le_radius

def firstTerm (U : SmoothL2Field Space) (hU : HasLabelBound G.K U) : SmoothL2Field Space :=
  productField (G.firstCoefficient U) (G.firstCoefficient_smooth U) G.velocity
    G.firstAmplitude G.amp G.radius G.firstAmplitude_nonneg G.amp_nonneg G.radius_nonneg
    (G.firstCoefficient_bound U hU) G.velocity_bound_radius

theorem firstTerm_bound (U : SmoothL2Field Space) (hU : HasLabelBound G.K U) :
    (G.firstTerm U hU).HasJetBound (3*G.firstAmplitude*G.amp) G.radius :=
  productField_bound (G.firstCoefficient U) (G.firstCoefficient_smooth U) G.velocity
    G.firstAmplitude G.amp G.radius G.firstAmplitude_nonneg G.amp_nonneg G.radius_nonneg
    (G.firstCoefficient_bound U hU) G.velocity_bound_radius

def quadraticCoefficient (x : Space) : Space →L[ℝ] Space :=
  G.secondCoefficient G.parentDisplacement x (G.velocity.field x)

theorem quadraticCoefficient_smooth : ContDiff ℝ ∞ G.quadraticCoefficient :=
  (G.secondCoefficient_smooth G.parentDisplacement).clm_apply G.velocity.smooth

theorem quadraticCoefficient_bound :
    HasSupBound G.quadraticCoefficient (3*G.secondAmplitude*G.amp) G.radius :=
  (G.secondCoefficient_bound G.parentDisplacement G.parentDisplacement_bound).apply G.velocity_sup_radius
    (G.secondCoefficient_smooth G.parentDisplacement) G.velocity.smooth G.secondAmplitude_nonneg
    G.amp_nonneg G.radius_nonneg

def quadraticTerm : SmoothL2Field Space :=
  productField G.quadraticCoefficient G.quadraticCoefficient_smooth G.velocity
    (3*G.secondAmplitude*G.amp) G.amp G.radius
    (mul_nonneg (mul_nonneg (by norm_num) G.secondAmplitude_nonneg) G.amp_nonneg) G.amp_nonneg G.radius_nonneg
    G.quadraticCoefficient_bound G.velocity_bound_radius

theorem quadraticTerm_bound :
    G.quadraticTerm.HasJetBound (9*G.secondAmplitude*G.amp^2) G.radius := by
  have h := productField_bound G.quadraticCoefficient G.quadraticCoefficient_smooth G.velocity
    (3*G.secondAmplitude*G.amp) G.amp G.radius
    (mul_nonneg (mul_nonneg (by norm_num) G.secondAmplitude_nonneg) G.amp_nonneg) G.amp_nonneg G.radius_nonneg
    G.quadraticCoefficient_bound G.velocity_bound_radius
  have he : 3*(3*G.secondAmplitude*G.amp)*G.amp = 9*G.secondAmplitude*G.amp^2 := by ring
  rw [he] at h
  exact h

def accelerationTerm : SmoothL2Field Space :=
  productField (G.firstCoefficient G.parentDisplacement) (G.firstCoefficient_smooth G.parentDisplacement)
    G.acceleration G.firstAmplitude G.amp G.radius G.firstAmplitude_nonneg G.amp_nonneg G.radius_nonneg
    (G.firstCoefficient_bound G.parentDisplacement G.parentDisplacement_bound) G.acceleration_bound_radius

theorem accelerationTerm_bound :
    G.accelerationTerm.HasJetBound (3*G.firstAmplitude*G.amp) G.radius :=
  productField_bound (G.firstCoefficient G.parentDisplacement) (G.firstCoefficient_smooth G.parentDisplacement)
    G.acceleration G.firstAmplitude G.amp G.radius G.firstAmplitude_nonneg G.amp_nonneg G.radius_nonneg
    (G.firstCoefficient_bound G.parentDisplacement G.parentDisplacement_bound) G.acceleration_bound_radius

def childDisplacement : SmoothL2Field Space :=
  addField (G.parentComposed G.parentDisplacement G.parentDisplacement_bound) G.displacement
def childVelocity : SmoothL2Field Space :=
  addField (addField (G.parentComposed G.parentVelocity G.parentVelocity_bound) G.velocity)
    (G.firstTerm G.parentDisplacement G.parentDisplacement_bound)
def childAcceleration : SmoothL2Field Space :=
  addField (addField (addField (addField (addField
    (G.parentComposed G.parentAcceleration G.parentAcceleration_bound)
    (G.firstTerm G.parentVelocity G.parentVelocity_bound))
    (G.firstTerm G.parentVelocity G.parentVelocity_bound)) G.quadraticTerm) G.acceleration) G.accelerationTerm

theorem childDisplacement_bound : G.childDisplacement.HasJetBound G.amplitude G.radius := by
  have h := (G.parentComposed_bound G.parentDisplacement G.parentDisplacement_bound).add G.displacement_bound_radius
  apply h.mono (add_nonneg G.K_nonneg G.amp_nonneg) G.radius_nonneg _ le_rfl
  have h₁ := mul_nonneg G.firstAmplitude_nonneg G.amp_nonneg
  have h₂ := mul_nonneg G.secondAmplitude_nonneg (sq_nonneg G.amp)
  unfold amplitude
  nlinarith

theorem childVelocity_bound : G.childVelocity.HasJetBound G.amplitude G.radius := by
  have h := ((G.parentComposed_bound G.parentVelocity G.parentVelocity_bound).add G.velocity_bound_radius).add
    (G.firstTerm_bound G.parentDisplacement G.parentDisplacement_bound)
  have h₁ := mul_nonneg G.firstAmplitude_nonneg G.amp_nonneg
  have h₂ := mul_nonneg G.secondAmplitude_nonneg (sq_nonneg G.amp)
  apply h.mono (by nlinarith [G.K_nonneg,G.amp_nonneg]) G.radius_nonneg _ le_rfl
  unfold amplitude
  nlinarith

theorem childAcceleration_bound : G.childAcceleration.HasJetBound G.amplitude G.radius := by
  have h := (((((G.parentComposed_bound G.parentAcceleration G.parentAcceleration_bound).add
    (G.firstTerm_bound G.parentVelocity G.parentVelocity_bound)).add
    (G.firstTerm_bound G.parentVelocity G.parentVelocity_bound)).add G.quadraticTerm_bound).add
    G.acceleration_bound_radius).add G.accelerationTerm_bound
  have he : G.K+3*G.firstAmplitude*G.amp+3*G.firstAmplitude*G.amp+
      9*G.secondAmplitude*G.amp^2+G.amp+3*G.firstAmplitude*G.amp = G.amplitude := by
    unfold amplitude
    ring
  rw [he] at h
  exact h

theorem childDisplacement_apply (x : Space) :
    G.childDisplacement.field x = G.parentDisplacement.field (G.inner x)+G.displacement.field x := rfl

theorem childVelocity_apply (x : Space) :
    G.childVelocity.field x = G.parentVelocity.field (G.inner x)+G.velocity.field x+
      fderiv ℝ G.parentDisplacement.field (G.inner x) (G.velocity.field x) := rfl

theorem childAcceleration_apply (x : Space) :
    G.childAcceleration.field x = G.parentAcceleration.field (G.inner x)+
      fderiv ℝ G.parentVelocity.field (G.inner x) (G.velocity.field x)+
      fderiv ℝ G.parentVelocity.field (G.inner x) (G.velocity.field x)+
      fderiv ℝ (fderiv ℝ G.parentDisplacement.field) (G.inner x) (G.velocity.field x) (G.velocity.field x)+
      G.acceleration.field x+fderiv ℝ G.parentDisplacement.field (G.inner x) (G.acceleration.field x) := rfl

theorem child_label_bounds (K : ℝ)
    (ha : EulerParameterWordGevrey.sobolevCoefficientAmplitude (Fin 3) 6 G.radius G.amplitude ≤ K)
    (hr : EulerParameterWordGevrey.sobolevCoefficientRadius (Fin 3) G.radius ≤ K) :
    HasLabelBound K G.childDisplacement ∧ HasLabelBound K G.childVelocity ∧ HasLabelBound K G.childAcceleration :=
  ⟨hasLabelBound_of_jet_bound _ _ _ K G.amplitude_nonneg G.radius_nonneg G.childDisplacement_bound ha hr,
   hasLabelBound_of_jet_bound _ _ _ K G.amplitude_nonneg G.radius_nonneg G.childVelocity_bound ha hr,
   hasLabelBound_of_jet_bound _ _ _ K G.amplitude_nonneg G.radius_nonneg G.childAcceleration_bound ha hr⟩

end Data
end EulerChildParticleFieldBounds
end
end EulerChunkUnit


